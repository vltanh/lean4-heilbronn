module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmpppmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmpppmpStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-1938775093) 45350000000)),
    .box (0, 4, 9) false ((mkRat (3196277347) 226750000000)),
    .box (1, 5, 8) true ((mkRat (40225253187) 500000000000)),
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
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(6, 7, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 5, .triangle (0, 1, 2), 5, true⟩,
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (302993) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (387929837) 500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (101769149) 125000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (839514031551) 1000000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000))),
    (.cap (1, 3, 4) true .box, ((mkRat (124226149) 226750000))),
    (.cap (1, 4, 7) false .box, ((mkRat (96157317857) 226750000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (8680937561) 12500000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (593678986531) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [47, 7, 10], ⟨areaIndex (3, 4, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [54, 38, 28], ⟨areaIndex (1, 4, 9), false, ((mkRat (59517) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 10, 5, 7, 47], ⟨areaIndex (0, 2, 5), true, ((mkRat (93997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 7⟩), [22, 1, 24, 0, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (8091) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [61, 7, 21, 6, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (67187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [31, 0, 61, 9, 47], ⟨areaIndex (1, 3, 7), true, ((mkRat (126121) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 21, 8, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (18867) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [62, 8, 34, 6, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (58281) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [31, 1, 24, 6, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (269817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [31, 28, 38, 63, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (116503) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [18, 10, 29, 1, 19, 6, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [24, 15, 38, 2, 28, 10, 59], ⟨areaIndex (0, 5, 7), true, ((mkRat (181649) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [31, 2, 11, 68, 9, 23, 47], ⟨areaIndex (1, 5, 7), true, ((mkRat (35809) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [66, 60, 6, 19, 1, 29, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (4039) 31250))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 38, 6, 28, 1, 67, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (279847) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [64, 8, 43], ⟨areaIndex (0, 1, 6), false, ((mkRat (162533) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 20, 64], ⟨areaIndex (1, 2, 3), true, ((mkRat (56067) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 67, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (302503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [43, 68, 7, 2, 11, 24, 75], ⟨areaIndex (4, 5, 7), true, ((mkRat (167533) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 68, 7, 2, 12, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 9, false⟩, [43, 68, 7, 2, 72, 28, 67], ⟨areaIndex (5, 7, 9), true, ((mkRat (29861) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [73, 27, 13, 2, 6, 66, 65], ⟨areaIndex (3, 4, 5), true, ((mkRat (108333) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 79, 10, 7, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (136337) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [80, 34, 13, 8, 0, 68], ⟨areaIndex (1, 3, 6), true, ((mkRat (14049) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [80, 34, 13, 8, 12, 33, 77], ⟨areaIndex (4, 6, 9), true, ((mkRat (121669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 76, 69, 10, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (157303) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 1, 4, true⟩, [51, 41, 17, 72, 1, 24, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (28401) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [54, 38, 28, 84, 44, 45], ⟨areaIndex (0, 1, 9), false, ((mkRat (162411) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [54, 38, 28, 84, 0, 6, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (98523) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 4, false⟩, [54, 38, 28, 84, 1, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (6501) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [54, 38, 28, 84, 63, 75], ⟨areaIndex (3, 7, 9), true, ((mkRat (60829) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [55, 38, 88, 33, 68, 23, 70], ⟨areaIndex (1, 5, 9), true, ((mkRat (13039) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [57, 41, 40, 78, 23, 24, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (15267) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (177207988507) 226750000000))⟩, ⟨.seed (.cost (1, 2, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1156) 625)⟩, [74, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (95813) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [85, 89, 15], ⟨areaIndex (0, 1, 5), false, ((mkRat (113083) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [77, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 20, 81], ⟨areaIndex (1, 2, 3), true, ((mkRat (37299) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 90, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (38517) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 88, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (153829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 68, 8, 83], ⟨areaIndex (1, 3, 6), true, ((mkRat (24353) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [96, 1, 95, 6, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (74487) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 10, 71, 7, 58], ⟨areaIndex (0, 2, 5), true, ((mkRat (25029) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 72, 38, 86, 87], ⟨areaIndex (3, 7, 9), true, ((mkRat (13813) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [94, 10, 29, 1, 19, 6, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (32909) 250000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [95, 15, 38, 2, 28, 10, 59], ⟨areaIndex (0, 5, 7), true, ((mkRat (193031) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [98, 99, 6, 19, 1, 29, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (26743) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 38, 6, 28, 1, 100, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (283519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [97, 8, 43], ⟨areaIndex (0, 1, 6), false, ((mkRat (157047) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 20, 97], ⟨areaIndex (1, 2, 3), true, ((mkRat (61553) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 100, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (32413) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [42, 19, 99, 2, 6, 98, 91], ⟨areaIndex (3, 4, 5), true, ((mkRat (65597) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [43, 101, 7, 2, 11, 95, 107], ⟨areaIndex (4, 5, 7), true, ((mkRat (360417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 9, false⟩, [43, 101, 7, 2, 104, 28, 100], ⟨areaIndex (5, 7, 9), true, ((mkRat (30569) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [105, 27, 13, 2, 93, 90, 82], ⟨areaIndex (4, 5, 9), true, ((mkRat (143217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [83, 34, 13, 8, 43, 92], ⟨areaIndex (0, 1, 6), false, ((mkRat (771249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [83, 34, 13, 8, 6, 108], ⟨areaIndex (3, 4, 6), true, ((mkRat (3253) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [83, 34, 13, 8, 11, 107, 109], ⟨areaIndex (4, 6, 7), true, ((mkRat (384161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [83, 34, 13, 8, 93, 33, 111], ⟨areaIndex (4, 6, 9), true, ((mkRat (65741) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 109, 102, 10, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (150777) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, false⟩, [87, 111, 15, 10, 44, 85], ⟨areaIndex (0, 1, 5), false, ((mkRat (426541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [57, 41, 40, 110, 23, 95, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (126701) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (177207988507) 226750000000))⟩, ⟨.seed (.cost (1, 2, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1156) 625)⟩, [106, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (210377) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 113, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (735701) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [111, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (329217) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 118, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (312701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [107, 0, 98, 9, 47], ⟨areaIndex (1, 3, 7), true, ((mkRat (310761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 101, 8, 116], ⟨areaIndex (1, 3, 6), true, ((mkRat (63657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [107, 1, 122, 6, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (303513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 10, 103, 7, 58], ⟨areaIndex (0, 2, 5), true, ((mkRat (6383) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [107, 28, 38, 123, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (69617) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 124, 10, 120], ⟨areaIndex (1, 3, 5), true, ((mkRat (33447) 250000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [122, 15, 38, 2, 28, 10, 59], ⟨areaIndex (0, 5, 7), true, ((mkRat (97407) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [125, 126, 6, 19, 1, 29, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (134883) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 114, 125, 16, 1, 35, 47], ⟨areaIndex (1, 6, 7), true, ((mkRat (306131) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 38, 6, 28, 1, 127, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (141853) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 121, 132], ⟨areaIndex (0, 4, 7), true, ((mkRat (705923) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 20, 124], ⟨areaIndex (1, 2, 3), true, ((mkRat (156657) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 127, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (162617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [42, 19, 126, 2, 6, 125, 119], ⟨areaIndex (3, 4, 5), true, ((mkRat (278263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 9, false⟩, [43, 128, 7, 2, 132, 28, 127], ⟨areaIndex (5, 7, 9), true, ((mkRat (122813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [112, 27, 13, 2, 133, 122, 114], ⟨areaIndex (4, 5, 7), true, ((mkRat (184367) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [112, 27, 13, 2, 121, 118, 115], ⟨areaIndex (4, 5, 9), true, ((mkRat (151697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [116, 34, 13, 8, 43, 117], ⟨areaIndex (0, 1, 6), false, ((mkRat (757371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [116, 34, 13, 8, 6, 136], ⟨areaIndex (3, 4, 6), true, ((mkRat (172137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [116, 34, 13, 8, 133, 135, 138], ⟨areaIndex (4, 6, 7), true, ((mkRat (97661) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [116, 34, 13, 8, 121, 33, 139], ⟨areaIndex (4, 6, 9), true, ((mkRat (34619) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 138, 129, 10, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (37159) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, false⟩, [87, 139, 15, 10, 44, 85], ⟨areaIndex (0, 1, 5), false, ((mkRat (103987) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [54, 38, 28, 118, 123, 135], ⟨areaIndex (3, 7, 9), true, ((mkRat (34869) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 7, false⟩, [54, 38, 28, 118, 131, 142], ⟨areaIndex (6, 7, 9), true, ((mkRat (76403) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [57, 41, 40, 137, 23, 122, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (15927) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (177207988507) 226750000000))⟩, ⟨.seed (.cost (1, 2, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1156) 625)⟩, [134, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (21417) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 141, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (363107) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [139, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (337697) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 148, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (39177) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 146, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (81369) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [153, 0, 125, 9, 47], ⟨areaIndex (1, 3, 7), true, ((mkRat (313269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 128, 8, 144], ⟨areaIndex (1, 3, 6), true, ((mkRat (32371) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [153, 1, 152, 6, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (60853) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 10, 130, 7, 58], ⟨areaIndex (0, 2, 5), true, ((mkRat (51327) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [153, 28, 38, 154, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (140079) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 155, 10, 150], ⟨areaIndex (1, 3, 5), true, ((mkRat (67907) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [152, 15, 38, 2, 28, 10, 59], ⟨areaIndex (0, 5, 7), true, ((mkRat (97547) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [156, 157, 6, 19, 1, 29, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (1689) 12500))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 142, 156, 16, 1, 35, 47], ⟨areaIndex (1, 6, 7), true, ((mkRat (15537) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 38, 6, 28, 1, 158, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (283849) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 151, 163], ⟨areaIndex (0, 4, 7), true, ((mkRat (357273) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 20, 155], ⟨areaIndex (1, 2, 3), true, ((mkRat (78871) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 158, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (326079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [42, 19, 157, 2, 6, 156, 149], ⟨areaIndex (3, 4, 5), true, ((mkRat (1759) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [140, 27, 13, 2, 164, 152, 142], ⟨areaIndex (4, 5, 7), true, ((mkRat (74431) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [140, 27, 13, 2, 151, 148, 143], ⟨areaIndex (4, 5, 9), true, ((mkRat (30919) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 7, 9, false⟩, [140, 27, 13, 2, 163, 28, 147], ⟨areaIndex (5, 7, 9), true, ((mkRat (61889) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [144, 34, 13, 8, 43, 145], ⟨areaIndex (0, 1, 6), false, ((mkRat (752219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [144, 34, 13, 8, 6, 167], ⟨areaIndex (3, 4, 6), true, ((mkRat (87557) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [144, 34, 13, 8, 164, 166, 168], ⟨areaIndex (4, 6, 7), true, ((mkRat (394051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [144, 34, 13, 8, 151, 33, 169], ⟨areaIndex (4, 6, 9), true, ((mkRat (14091) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 168, 160, 10, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (591021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, false⟩, [87, 169, 15, 10, 44, 85], ⟨areaIndex (0, 1, 5), false, ((mkRat (51541) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [54, 38, 28, 148, 154, 166], ⟨areaIndex (3, 7, 9), true, ((mkRat (35053) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 7, false⟩, [54, 38, 28, 148, 162, 173], ⟨areaIndex (6, 7, 9), true, ((mkRat (154563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [57, 41, 40, 170, 23, 152, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (15941) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (177207988507) 226750000000))⟩, ⟨.seed (.cost (1, 2, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1156) 625)⟩, [165, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (215653) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 172, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (723237) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [169, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (68119) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 179, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (39191) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 177, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (81553) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [184, 0, 156, 9, 47], ⟨areaIndex (1, 3, 7), true, ((mkRat (78499) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 159, 8, 175], ⟨areaIndex (1, 3, 6), true, ((mkRat (5223) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [184, 1, 183, 6, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (152217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 10, 161, 7, 58], ⟨areaIndex (0, 2, 5), true, ((mkRat (102761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [184, 28, 38, 185, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (351) 2500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 186, 10, 181], ⟨areaIndex (1, 3, 5), true, ((mkRat (136513) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [183, 15, 38, 2, 28, 10, 59], ⟨areaIndex (0, 5, 7), true, ((mkRat (195137) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [187, 188, 6, 19, 1, 29, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (13517) 100000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 173, 187, 16, 1, 35, 47], ⟨areaIndex (1, 6, 7), true, ((mkRat (313141) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 38, 6, 28, 1, 189, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (4436) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 182, 194], ⟨areaIndex (0, 4, 7), true, ((mkRat (717499) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 189, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (204) 625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [42, 19, 188, 2, 6, 187, 180], ⟨areaIndex (3, 4, 5), true, ((mkRat (282659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [171, 27, 13, 2, 195, 183, 173], ⟨areaIndex (4, 5, 7), true, ((mkRat (93357) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [171, 27, 13, 2, 182, 179, 174], ⟨areaIndex (4, 5, 9), true, ((mkRat (38881) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 7, 9, false⟩, [171, 27, 13, 2, 194, 28, 178], ⟨areaIndex (5, 7, 9), true, ((mkRat (124213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [175, 34, 13, 8, 43, 176], ⟨areaIndex (0, 1, 6), false, ((mkRat (750173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [175, 34, 13, 8, 6, 197], ⟨areaIndex (3, 4, 6), true, ((mkRat (3527) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [175, 34, 13, 8, 195, 196, 198], ⟨areaIndex (4, 6, 7), true, ((mkRat (395341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [175, 34, 13, 8, 182, 33, 199], ⟨areaIndex (4, 6, 9), true, ((mkRat (70899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 198, 191, 10, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (58971) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, false⟩, [87, 199, 15, 10, 44, 85], ⟨areaIndex (0, 1, 5), false, ((mkRat (12849) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [87, 199, 15, 10, 87], ⟨areaIndex (0, 4, 5), false, ((mkRat (67889) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [54, 38, 28, 179, 185, 196], ⟨areaIndex (3, 7, 9), true, ((mkRat (140441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 7, false⟩, [54, 38, 28, 179, 193, 203], ⟨areaIndex (6, 7, 9), true, ((mkRat (155373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [57, 41, 40, 200, 23, 183, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (25509) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 202, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (722001) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [199, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (85381) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 210, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (62709) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 208, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (326441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [214, 0, 187, 9, 47], ⟨areaIndex (1, 3, 7), true, ((mkRat (78551) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 190, 8, 205], ⟨areaIndex (1, 3, 6), true, ((mkRat (5239) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [214, 1, 213, 6, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (304471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 10, 192, 7, 58], ⟨areaIndex (0, 2, 5), true, ((mkRat (1606) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [214, 28, 38, 215, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (8781) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 216, 10, 211], ⟨areaIndex (1, 3, 5), true, ((mkRat (68399) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [213, 15, 38, 2, 28, 10, 59], ⟨areaIndex (0, 5, 7), true, ((mkRat (24393) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [217, 218, 6, 19, 1, 29, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (135181) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 38, 6, 28, 1, 219, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (3549) 12500))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 212, 223], ⟨areaIndex (0, 4, 7), true, ((mkRat (179611) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 219, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (10203) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [201, 27, 13, 2, 224, 213, 203], ⟨areaIndex (4, 5, 7), true, ((mkRat (373881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [201, 27, 13, 2, 212, 210, 204], ⟨areaIndex (4, 5, 9), true, ((mkRat (155839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 7, 9, false⟩, [201, 27, 13, 2, 223, 28, 209], ⟨areaIndex (5, 7, 9), true, ((mkRat (124401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [205, 34, 13, 8, 43, 206], ⟨areaIndex (0, 1, 6), false, ((mkRat (374717) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [205, 34, 13, 8, 47, 207], ⟨areaIndex (0, 4, 6), false, ((mkRat (90187) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [205, 34, 13, 8, 224, 225, 226], ⟨areaIndex (4, 6, 7), true, ((mkRat (19789) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [205, 34, 13, 8, 212, 33, 227], ⟨areaIndex (4, 6, 9), true, ((mkRat (142103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 226, 221, 10, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (147311) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, false⟩, [87, 227, 15, 10, 44, 85], ⟨areaIndex (0, 1, 5), false, ((mkRat (205387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [87, 227, 15, 10, 87], ⟨areaIndex (0, 4, 5), false, ((mkRat (271241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [54, 38, 28, 210, 215, 225], ⟨areaIndex (3, 7, 9), true, ((mkRat (35127) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [57, 41, 40, 228, 23, 213, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (31887) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [227, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (341839) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 237, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (78387) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 236, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (81627) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [240, 0, 217, 9, 47], ⟨areaIndex (1, 3, 7), true, ((mkRat (157131) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 220, 8, 233], ⟨areaIndex (1, 3, 6), true, ((mkRat (32781) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [240, 1, 239, 6, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (1903) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 10, 222, 7, 58], ⟨areaIndex (0, 2, 5), true, ((mkRat (102789) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [240, 28, 38, 241, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (140523) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 242, 10, 230], ⟨areaIndex (1, 3, 5), true, ((mkRat (136913) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [239, 15, 38, 2, 28, 10, 59], ⟨areaIndex (0, 5, 7), true, ((mkRat (39029) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [243, 244, 6, 19, 1, 29, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (135183) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 38, 6, 28, 1, 245, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (11357) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 39, 243, 17, 1, 37, 47], ⟨areaIndex (1, 8, 9), true, ((mkRat (102393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [248, 244, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (82743) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 238, 249], ⟨areaIndex (0, 4, 7), true, ((mkRat (179691) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [28, 250, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (288393) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 245, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (326523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [229, 27, 13, 2, 252, 239, 231], ⟨areaIndex (4, 5, 7), true, ((mkRat (374037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [229, 27, 13, 2, 238, 237, 232], ⟨areaIndex (4, 5, 9), true, ((mkRat (77973) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [233, 34, 13, 8, 43, 234], ⟨areaIndex (0, 1, 6), false, ((mkRat (374587) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [233, 34, 13, 8, 47, 235], ⟨areaIndex (0, 4, 6), false, ((mkRat (721233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [233, 34, 13, 8, 252, 254, 255], ⟨areaIndex (4, 6, 7), true, ((mkRat (395929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [233, 34, 13, 8, 238, 33, 256], ⟨areaIndex (4, 6, 9), true, ((mkRat (2222) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 255, 247, 10, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (589083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, false⟩, [87, 256, 15, 10, 44, 85], ⟨areaIndex (0, 1, 5), false, ((mkRat (410641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [87, 256, 15, 10, 87], ⟨areaIndex (0, 4, 5), false, ((mkRat (135567) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [54, 38, 28, 237, 241, 254], ⟨areaIndex (3, 7, 9), true, ((mkRat (140527) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [256, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (170973) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 264, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (326527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [266, 0, 243, 9, 47], ⟨areaIndex (1, 3, 7), true, ((mkRat (314277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 246, 8, 261], ⟨areaIndex (1, 3, 6), true, ((mkRat (65589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [266, 1, 239, 6, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (152241) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [266, 28, 38, 267, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (140531) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 268, 10, 258], ⟨areaIndex (1, 3, 5), true, ((mkRat (13697) 100000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 259, 269, 16, 1, 35, 47], ⟨areaIndex (1, 6, 7), true, ((mkRat (15723) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 38, 6, 28, 1, 270, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (141963) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 265, 273], ⟨areaIndex (0, 4, 7), true, ((mkRat (89859) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 270, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (326531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [257, 27, 13, 2, 274, 239, 259], ⟨areaIndex (4, 5, 7), true, ((mkRat (37409) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [257, 27, 13, 2, 265, 237, 260], ⟨areaIndex (4, 5, 9), true, ((mkRat (77991) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [261, 34, 13, 8, 43, 262], ⟨areaIndex (0, 1, 6), false, ((mkRat (187271) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [261, 34, 13, 8, 47, 263], ⟨areaIndex (0, 4, 6), false, ((mkRat (360571) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [261, 34, 13, 8, 274, 275, 276], ⟨areaIndex (4, 6, 7), true, ((mkRat (395979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [261, 34, 13, 8, 265, 33, 277], ⟨areaIndex (4, 6, 9), true, ((mkRat (35561) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 276, 247, 10, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (147257) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, false⟩, [87, 277, 15, 10, 44, 85], ⟨areaIndex (0, 1, 5), false, ((mkRat (102649) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [54, 38, 28, 237, 267, 275], ⟨areaIndex (3, 7, 9), true, ((mkRat (35133) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 7, false⟩, [54, 38, 28, 237, 272, 280], ⟨areaIndex (6, 7, 9), true, ((mkRat (77901) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [277, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (170991) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 284, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (81633) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [287, 0, 269, 9, 47], ⟨areaIndex (1, 3, 7), true, ((mkRat (314281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 271, 8, 282], ⟨areaIndex (1, 3, 6), true, ((mkRat (131199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [287, 28, 38, 288, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (140533) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 289, 10, 279], ⟨areaIndex (1, 3, 5), true, ((mkRat (13699) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [287, 2, 274, 291, 9, 23, 47], ⟨areaIndex (1, 5, 7), true, ((mkRat (156143) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 38, 6, 28, 1, 290, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (283927) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 286, 293], ⟨areaIndex (0, 4, 7), true, ((mkRat (718909) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 290, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (326533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [278, 27, 13, 2, 294, 239, 280], ⟨areaIndex (4, 5, 7), true, ((mkRat (93527) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [278, 27, 13, 2, 286, 237, 281], ⟨areaIndex (4, 5, 9), true, ((mkRat (77997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 7, 9, false⟩, [278, 27, 13, 2, 293, 28, 285], ⟨areaIndex (5, 7, 9), true, ((mkRat (249) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [282, 34, 13, 8, 43, 283], ⟨areaIndex (0, 1, 6), false, ((mkRat (374527) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [282, 34, 13, 8, 294, 295, 296], ⟨areaIndex (4, 6, 7), true, ((mkRat (79199) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [282, 34, 13, 8, 286, 33, 297], ⟨areaIndex (4, 6, 9), true, ((mkRat (142257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [55, 38, 290, 33, 291, 23, 292], ⟨areaIndex (1, 5, 9), true, ((mkRat (106919) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [302, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (292919) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [297, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (170997) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [41, 298, 40], ⟨areaIndex (5, 7, 8), true, ((mkRat (621) 2000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 300, 269, 16, 1, 35, 47], ⟨areaIndex (1, 6, 7), true, ((mkRat (157253) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 304, 293], ⟨areaIndex (0, 4, 7), true, ((mkRat (718921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [299, 27, 13, 2, 307, 239, 300], ⟨areaIndex (4, 5, 7), true, ((mkRat (187057) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [299, 27, 13, 2, 304, 237, 301], ⟨areaIndex (4, 5, 9), true, ((mkRat (155999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 308, 247, 10, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (147251) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 7, true⟩, [50, 308, 247, 10, 50], ⟨areaIndex (0, 5, 7), false, ((mkRat (49563) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, false⟩, [87, 309, 15, 10, 44, 85], ⟨areaIndex (0, 1, 5), false, ((mkRat (205287) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [87, 309, 15, 10, 87], ⟨areaIndex (0, 4, 5), false, ((mkRat (271081) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 251 (0, 2, 4) true, [((mkRat (-82743) 250000), []), (1, [1])]⟩,
    ⟨.endpoint 307 (0, 4, 7) false, [((mkRat (-718921) 1000000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 295 (3, 4, 7) false, [((mkRat (-1326533) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 253 (1, 7, 8) true, [((mkRat (-288393) 1000000), []), (-1, [0, 8]), (1, [0, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 239 (1, 4, 7) false, [((mkRat (-78387) 250000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 312 (0, 1, 5) false, [((mkRat (205287) 500000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 19 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 3 (0, 1, 6) false, [((mkRat (-279) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 290 (3, 7, 9) true, [((mkRat (-140533) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 33 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 303 (0, 1, 9) false, [((mkRat (-292919) 1000000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 8 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 313 (0, 4, 5) false, [((mkRat (271081) 1000000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 293 (0, 7, 9) true, [((mkRat (-283927) 1000000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 28 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 304 (0, 4, 9) false, [((mkRat (-170997) 500000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 306 (1, 6, 7) true, [((mkRat (-157253) 500000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 308 (4, 5, 7) true, [((mkRat (-187057) 500000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 8, 4, 1) [5] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.top .budgetP, [((mkRat (-279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8, 9])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 5, 0), true, ((mkRat (3049) 10000), (mkRat (1393) 2500), (mkRat (3049) 10000)), ⟨.record 36, (mkRat (93) 1000)⟩, ⟨.record 305, (mkRat (621) 2000)⟩, ⟨.record 14, (mkRat (93) 1000)⟩, ⟨.record 9, (mkRat (279) 1000)⟩, ⟨.record 56, (mkRat (8680937561) 12500000000)⟩, ⟨.record 7, (mkRat (279) 1000)⟩, ⟨.record 311, (mkRat (49563) 100000)⟩⟩, false, ⟨.record 310, (mkRat (147251) 250000)⟩⟩, [((mkRat (1361889) 1000000), [2, 4]), ((mkRat (-147251) 250000), [2, 8]), ((mkRat (-1361889) 1000000), [4, 9]), ((mkRat (-1361889) 1000000), [5]), ((mkRat (1361889) 1000000), [5, 8]), ((mkRat (147251) 250000), [9])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 36 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 32 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 29 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 35 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 39 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 38 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 10 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (82743) 250000))⟩,
    ⟨1, 8, true, ((mkRat (756177) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (226507) 500000))⟩,
    ⟨3, 9, false, ((mkRat (737951) 1000000))⟩,
    ⟨3, 11, true, ((mkRat (74327) 100000))⟩,
    ⟨4, 0, false, ((mkRat (421827) 500000))⟩,
    ⟨4, 9, false, ((mkRat (168811) 250000))⟩,
    ⟨5, 4, false, ((mkRat (295803) 500000))⟩,
    ⟨6, 1, true, ((mkRat (175451) 500000))⟩,
    ⟨6, 4, false, ((mkRat (136459) 250000))⟩,
    ⟨6, 5, false, ((mkRat (649431) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (20669) 62500))⟩,
    ⟨8, 12, false, ((mkRat (189659) 250000))⟩,
    ⟨9, 13, true, ((mkRat (436899) 1000000))⟩,
    ⟨10, 12, true, ((mkRat (173601) 500000))⟩,
    ⟨11, 7, true, ((mkRat (24751) 200000))⟩,
    ⟨12, 4, false, ((mkRat (266213) 500000))⟩,
    ⟨13, 13, true, ((mkRat (220607) 500000))⟩,
    ⟨14, 13, true, ((mkRat (57473) 100000))⟩,
    ⟨15, 12, true, ((mkRat (395443) 1000000))⟩,
    ⟨16, 7, false, ((mkRat (94691) 200000))⟩,
    ⟨17, 5, false, ((mkRat (316239) 500000))⟩,
    ⟨18, 1, false, ((mkRat (421827) 500000))⟩,
    ⟨19, 10, true, ((mkRat (408603) 1000000))⟩,
    ⟨20, 2, false, ((mkRat (367637) 1000000))⟩,
    ⟨21, 10, false, ((mkRat (420137) 500000))⟩,
    ⟨22, 4, false, ((mkRat (432491) 1000000))⟩,
    ⟨23, 2, true, ((mkRat (55117) 500000))⟩,
    ⟨1, 8, true, ((mkRat (761051) 1000000))⟩,
    ⟨24, 3, true, ((mkRat (55117) 500000))⟩,
    ⟨25, 10, false, ((mkRat (417701) 500000))⟩,
    ⟨2, 2, false, ((mkRat (308257) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (801977) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (477221) 1000000))⟩,
    ⟨26, 10, true, ((mkRat (423799) 1000000))⟩,
    ⟨3, 11, true, ((mkRat (160259) 200000))⟩,
    ⟨4, 0, false, ((mkRat (827353) 1000000))⟩,
    ⟨6, 1, true, ((mkRat (35791) 100000))⟩,
    ⟨6, 5, false, ((mkRat (119891) 200000))⟩,
    ⟨27, 5, true, ((mkRat (320293) 1000000))⟩,
    ⟨28, 6, false, ((mkRat (846141) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (16861) 50000))⟩,
    ⟨8, 12, false, ((mkRat (375637) 500000))⟩,
    ⟨29, 13, false, ((mkRat (435877) 500000))⟩,
    ⟨30, 13, false, ((mkRat (850477) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (130173) 1000000))⟩,
    ⟨31, 4, true, ((mkRat (128307) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (606889) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (408893) 1000000))⟩,
    ⟨16, 7, false, ((mkRat (461553) 1000000))⟩,
    ⟨18, 1, false, ((mkRat (827353) 1000000))⟩,
    ⟨32, 3, false, ((mkRat (390847) 1000000))⟩,
    ⟨19, 10, true, ((mkRat (87763) 200000))⟩,
    ⟨23, 2, true, ((mkRat (56203) 500000))⟩,
    ⟨24, 3, true, ((mkRat (56203) 500000))⟩,
    ⟨25, 10, false, ((mkRat (417383) 500000))⟩,
    ⟨2, 2, false, ((mkRat (307359) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (805047) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (480291) 1000000))⟩,
    ⟨3, 11, true, ((mkRat (160799) 200000))⟩,
    ⟨4, 0, false, ((mkRat (81873) 100000))⟩,
    ⟨4, 9, false, ((mkRat (674689) 1000000))⟩,
    ⟨6, 1, true, ((mkRat (397339) 1000000))⟩,
    ⟨6, 4, false, ((mkRat (390097) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (289677) 500000))⟩,
    ⟨27, 5, true, ((mkRat (325739) 1000000))⟩,
    ⟨28, 6, false, ((mkRat (42043) 50000))⟩,
    ⟨7, 6, true, ((mkRat (340771) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (187517) 250000))⟩,
    ⟨30, 13, false, ((mkRat (209423) 250000))⟩,
    ⟨11, 7, true, ((mkRat (16413) 125000))⟩,
    ⟨31, 4, true, ((mkRat (25923) 200000))⟩,
    ⟨14, 13, true, ((mkRat (610407) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (410607) 1000000))⟩,
    ⟨16, 7, false, ((mkRat (22757) 50000))⟩,
    ⟨18, 1, false, ((mkRat (81873) 100000))⟩,
    ⟨32, 3, false, ((mkRat (97339) 250000))⟩,
    ⟨19, 10, true, ((mkRat (221631) 500000))⟩,
    ⟨21, 10, false, ((mkRat (834603) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (81873) 100000)), ((mkRat (397339) 1000000), (mkRat (81873) 100000)), ((mkRat (56203) 500000), (mkRat (307359) 1000000)), ((mkRat (56203) 500000), (mkRat (97339) 250000)), ((mkRat (25923) 200000), (mkRat (390097) 1000000)), ((mkRat (325739) 1000000), (mkRat (289677) 500000)), ((mkRat (340771) 1000000), (mkRat (42043) 50000)), ((mkRat (16413) 125000), (mkRat (22757) 50000)), ((mkRat (805047) 1000000), 1), ((mkRat (480291) 1000000), (mkRat (674689) 1000000)), ((mkRat (221631) 500000), (mkRat (834603) 1000000)), ((mkRat (160799) 200000), 1), ((mkRat (410607) 1000000), (mkRat (187517) 250000)), ((mkRat (610407) 1000000), (mkRat (209423) 250000))]⟩⟩

def bittt_node_rmpppmmmmpppmpStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-94966712397) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-2044493877) 12500000000)),
    .box (0, 4, 9) false ((mkRat (-5277912103) 62500000000)),
    .box (1, 2, 9) true ((mkRat (-4140399483) 25000000000)),
    .box (1, 3, 9) true ((mkRat (-1649512197) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-8928178589) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-65075217177) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-14465071601) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-812722119) 100000000000)),
    .box (1, 6, 8) true ((mkRat (-28672133493) 200000000000)),
    .box (1, 6, 9) true ((mkRat (517557573) 20000000000)),
    .box (1, 8, 9) false ((mkRat (74761057311) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-68142331817) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-20781443887) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-4371236273) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-87083527) 8000000000)),
    .box (3, 4, 5) true ((mkRat (-12688600027) 100000000000)),
    .box (3, 5, 8) false ((mkRat (-75734916999) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-24517935309) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (10094196029) 125000000000)),
    .box (4, 5, 7) true ((mkRat (-147038154167) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-8650459733) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (2039323519) 250000000000)),
    .box (5, 6, 8) true ((mkRat (5673632437) 62500000000)),
    .box (5, 6, 9) true ((mkRat (71833201049) 1000000000000)),
    .box (5, 7, 9) true ((mkRat (38176696859) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (17774005361) 1000000000000)),
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(5, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 5), [], 6, ((4, 5, 6), true)⟩ false ((mkRat (65688577979) 250000000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (279351309) 500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (129428808521) 1000000000000))),
    (.floor (0, 2, 7) true, ((mkRat (190838345649) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (220081982299) 250000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (57383553461) 250000000000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (6703188129) 10000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (81873) 100000))),
    (.cap (0, 1, 7) false .box, ((mkRat (81873) 100000))),
    (.cap (0, 2, 4) true .box, ((mkRat (81873) 100000))),
    (.cap (0, 3, 4) true .box, ((mkRat (246841222791) 250000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (56478449631) 100000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (292098443459) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (473006204927) 500000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (393552625379) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (615542358231) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (66555889183) 125000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (97302220351) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (249539508551) 500000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (97880537791) 200000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (538391889341) 1000000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [20, 5, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (78857) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [54, 39, 27], ⟨areaIndex (1, 4, 9), false, ((mkRat (203209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [19, 2, 20, 0, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (134993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 7⟩), [22, 1, 24, 0, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (247059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [33, 0, 61, 10, 47], ⟨areaIndex (1, 3, 7), true, ((mkRat (53183) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [34, 0, 61, 11, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (92439) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [36, 0, 60, 9, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (27301) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [33, 1, 24, 7, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (57411) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [35, 13, 39, 7, 55], ⟨areaIndex (0, 4, 9), true, ((mkRat (58673) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [35, 24, 39, 65, 55], ⟨areaIndex (1, 4, 9), true, ((mkRat (2637) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [39, 3, 27, 13, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (4677) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [33, 27, 39, 62, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (26041) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [19, 12, 29, 1, 20, 7, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (8169) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 9), [62, 66, 69, 1, 27, 7, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (45451) 250000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [24, 16, 39, 2, 27, 12, 59], ⟨areaIndex (0, 5, 7), true, ((mkRat (21281) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [8, 21, 36, 58, 9, 20, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (5193) 50000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 8), [12, 63, 15, 65, 14, 70, 44], ⟨areaIndex (4, 5, 8), true, ((mkRat (65141) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 9), [12, 71, 16, 65, 66, 70, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (111799) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [65, 5, 7, 20, 1, 29, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (177067) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [65, 73, 7, 26, 1, 36, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (5879) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [70, 44, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (11247) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [64, 9, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (23569) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 2, 73], ⟨areaIndex (0, 1, 6), true, ((mkRat (14493) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [76, 5, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (79899) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 9, 73], ⟨areaIndex (0, 3, 5), true, ((mkRat (14493) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [77, 12, 73], ⟨areaIndex (0, 4, 6), true, ((mkRat (68767) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [74, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (158141) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [75, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (297799) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [39, 67, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (7287) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 69, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (63241) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [43, 20, 5, 2, 7, 65, 28], ⟨areaIndex (3, 4, 5), true, ((mkRat (330931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [44, 70, 82, 2, 13, 86, 87], ⟨areaIndex (4, 5, 7), true, ((mkRat (93653) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [44, 70, 82, 2, 84, 25, 34], ⟨areaIndex (4, 5, 8), true, ((mkRat (39671) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 9, false⟩, [44, 70, 82, 2, 68, 27, 69], ⟨areaIndex (5, 7, 9), true, ((mkRat (138399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [44, 64, 9, 80, 85, 67, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (128563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [79, 26, 73, 2, 85, 67, 92], ⟨areaIndex (4, 5, 9), true, ((mkRat (139477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [78, 36, 73, 9, 0, 70], ⟨areaIndex (1, 3, 6), true, ((mkRat (141791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 89, 72, 12, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (69593) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 1, 4, true⟩, [51, 42, 18, 68, 1, 86, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (116451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [54, 39, 27, 96, 58, 81, 6], ⟨areaIndex (0, 2, 9), true, ((mkRat (135233) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [54, 39, 27, 96, 0, 7, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (521847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 4, false⟩, [54, 39, 27, 96, 1, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (471699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [54, 39, 27, 96, 80, 83, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (7999) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [54, 39, 27, 96, 62, 87], ⟨areaIndex (3, 7, 9), true, ((mkRat (27819) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [57, 42, 41, 91, 23, 86, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (31821) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [90, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (86171) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [93, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (325477) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 21, 94], ⟨areaIndex (1, 2, 3), true, ((mkRat (327791) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [39, 102, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (78321) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 101, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (65019) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [81, 16, 97, 12, 99], ⟨areaIndex (0, 2, 5), true, ((mkRat (132089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [12, 100, 83, 16, 99], ⟨areaIndex (0, 5, 6), true, ((mkRat (107217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [36, 0, 70, 9, 95], ⟨areaIndex (1, 3, 6), true, ((mkRat (143219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [31, 88, 29, 107, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (248217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [107, 1, 106, 7, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (32349) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 68, 39, 98, 99], ⟨areaIndex (3, 7, 9), true, ((mkRat (80951) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [105, 12, 29, 1, 20, 7, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (84461) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [106, 16, 39, 2, 27, 12, 59], ⟨areaIndex (0, 5, 7), true, ((mkRat (457) 2000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 113, 106, 98, 3, 35, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (30457) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [112, 109, 7, 26, 1, 36, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (152923) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 39, 7, 27, 1, 113, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (303259) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [110, 9, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (582511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 2, 109], ⟨areaIndex (0, 1, 6), true, ((mkRat (293217) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 9, 109], ⟨areaIndex (0, 3, 5), true, ((mkRat (293217) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [117, 12, 109], ⟨areaIndex (0, 4, 6), true, ((mkRat (17657) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [39, 104, 118], ⟨areaIndex (0, 4, 7), true, ((mkRat (90217) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 113, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (173951) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [43, 20, 108, 2, 7, 112, 111], ⟨areaIndex (3, 4, 5), true, ((mkRat (87687) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [44, 114, 121, 2, 123, 106, 124], ⟨areaIndex (4, 5, 7), true, ((mkRat (25093) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [44, 114, 121, 2, 103, 25, 34], ⟨areaIndex (4, 5, 8), true, ((mkRat (33211) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 9, false⟩, [44, 114, 121, 2, 118, 27, 113], ⟨areaIndex (5, 7, 9), true, ((mkRat (144207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [44, 110, 9, 120, 104, 102, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (137561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [119, 26, 109, 2, 104, 102, 129], ⟨areaIndex (4, 5, 9), true, ((mkRat (80283) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [47, 125, 12, 121, 47], ⟨areaIndex (0, 3, 5), false, ((mkRat (543617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [131, 36, 109, 9, 0, 114], ⟨areaIndex (1, 3, 6), true, ((mkRat (1181) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 126, 115, 12, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (528693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 6, false⟩, [99, 130, 16, 12, 122, 100], ⟨areaIndex (0, 5, 6), true, ((mkRat (109051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [99, 130, 16, 12, 44, 112, 116], ⟨areaIndex (1, 3, 5), false, ((mkRat (384071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [99, 130, 16, 12, 47, 35], ⟨areaIndex (3, 4, 5), false, ((mkRat (579693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [54, 39, 27, 102, 120, 122, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (203) 1000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [54, 39, 27, 102, 3, 123], ⟨areaIndex (0, 7, 9), true, ((mkRat (61191) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [57, 42, 41, 128, 23, 106, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (131051) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [36, 9, 134], ⟨areaIndex (0, 3, 5), true, ((mkRat (295051) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [117, 12, 134], ⟨areaIndex (0, 4, 6), true, ((mkRat (177487) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [39, 104, 138], ⟨areaIndex (0, 4, 7), true, ((mkRat (45277) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [127, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (70411) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [130, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (173283) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 21, 132], ⟨areaIndex (1, 2, 3), true, ((mkRat (2669) 8000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [39, 139, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (317051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [140, 1, 12, 0, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (46579) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [12, 137, 141, 16, 99], ⟨areaIndex (0, 5, 6), true, ((mkRat (110009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [124, 0, 112, 10, 47], ⟨areaIndex (1, 3, 7), true, ((mkRat (167971) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [36, 0, 114, 9, 133], ⟨areaIndex (1, 3, 6), true, ((mkRat (9487) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [31, 125, 29, 124, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (33123) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [124, 1, 146, 7, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (164619) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 3⟩), [29, 147, 20, 140, 135], ⟨areaIndex (0, 2, 5), true, ((mkRat (139117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [39, 3, 27, 142, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (1533) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [124, 27, 39, 149, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (163401) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [145, 12, 29, 1, 20, 7, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (33917) 200000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [146, 16, 39, 147, 27, 12, 59], ⟨areaIndex (0, 5, 7), true, ((mkRat (230297) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [152, 153, 7, 20, 1, 29, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (11727) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [152, 148, 7, 26, 1, 36, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (154799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [150, 9, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (286969) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 147, 148], ⟨areaIndex (0, 1, 6), true, ((mkRat (296167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [124, 7, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (282217) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 9, 148], ⟨areaIndex (0, 3, 5), true, ((mkRat (296009) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [159, 12, 148], ⟨areaIndex (0, 4, 6), true, ((mkRat (22363) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [39, 144, 154], ⟨areaIndex (0, 4, 7), true, ((mkRat (373083) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 155, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (349401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [43, 20, 153, 147, 7, 152, 151], ⟨areaIndex (3, 4, 5), true, ((mkRat (363691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [44, 156, 163, 147, 165, 146, 166], ⟨areaIndex (4, 5, 7), true, ((mkRat (81923) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [44, 156, 163, 147, 143, 25, 34], ⟨areaIndex (4, 5, 8), true, ((mkRat (83911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 9, false⟩, [44, 156, 163, 147, 154, 27, 155], ⟨areaIndex (5, 7, 9), true, ((mkRat (145253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [44, 150, 9, 161, 144, 139, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (144333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [160, 26, 148, 147, 144, 139, 171], ⟨areaIndex (4, 5, 9), true, ((mkRat (2627) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [133, 36, 148, 9, 0, 156], ⟨areaIndex (1, 3, 6), true, ((mkRat (151909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [133, 36, 148, 9, 144, 35, 172], ⟨areaIndex (4, 6, 9), true, ((mkRat (150819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 168, 157, 12, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (520211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 6, false⟩, [99, 172, 16, 12, 164, 137], ⟨areaIndex (0, 5, 6), true, ((mkRat (13821) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [54, 39, 27, 139, 0, 7, 162], ⟨areaIndex (0, 3, 9), true, ((mkRat (523527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [54, 39, 27, 139, 161, 164, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (10241) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [54, 39, 27, 139, 3, 165], ⟨areaIndex (0, 7, 9), true, ((mkRat (311793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [54, 39, 27, 139, 149, 166], ⟨areaIndex (3, 7, 9), true, ((mkRat (2047) 12500))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [57, 42, 41, 170, 23, 146, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (131701) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [36, 9, 176], ⟨areaIndex (0, 3, 5), true, ((mkRat (37071) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [159, 12, 176], ⟨areaIndex (0, 4, 6), true, ((mkRat (358367) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [39, 144, 179], ⟨areaIndex (0, 4, 7), true, ((mkRat (751359) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [169, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (176911) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [172, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (22133) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 21, 173], ⟨areaIndex (1, 2, 3), true, ((mkRat (337909) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [39, 181, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (317701) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 180, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (1093) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [182, 1, 12, 0, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (93301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [12, 178, 183, 16, 99], ⟨areaIndex (0, 5, 6), true, ((mkRat (111037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [189, 0, 152, 162, 47], ⟨areaIndex (1, 3, 7), true, ((mkRat (67989) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [36, 0, 156, 9, 175], ⟨areaIndex (1, 3, 6), true, ((mkRat (77193) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [31, 167, 29, 189, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (268503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [189, 1, 188, 7, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (165013) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 12, 158, 182, 136], ⟨areaIndex (0, 2, 5), true, ((mkRat (140751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [39, 3, 27, 184, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (156517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 197, 39, 177, 99], ⟨areaIndex (3, 7, 9), true, ((mkRat (20617) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [187, 12, 29, 1, 20, 7, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (170071) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [188, 16, 39, 190, 27, 12, 59], ⟨areaIndex (0, 5, 7), true, ((mkRat (230659) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [195, 196, 7, 20, 1, 29, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (23553) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [195, 191, 7, 26, 1, 36, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (155319) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [193, 9, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (35709) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 190, 191], ⟨areaIndex (0, 1, 6), true, ((mkRat (148669) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [189, 7, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (11363) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 9, 191], ⟨areaIndex (0, 3, 5), true, ((mkRat (297037) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [202, 12, 191], ⟨areaIndex (0, 4, 6), true, ((mkRat (89839) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [39, 186, 197], ⟨areaIndex (0, 4, 7), true, ((mkRat (380081) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 198, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (43867) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [43, 20, 196, 190, 7, 195, 194], ⟨areaIndex (3, 4, 5), true, ((mkRat (73261) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [44, 199, 206, 190, 208, 188, 209], ⟨areaIndex (4, 5, 7), true, ((mkRat (206699) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [44, 199, 206, 190, 185, 25, 34], ⟨areaIndex (4, 5, 8), true, ((mkRat (1347) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 9, false⟩, [44, 199, 206, 190, 197, 27, 198], ⟨areaIndex (5, 7, 9), true, ((mkRat (18363) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [203, 26, 191, 190, 186, 181, 174], ⟨areaIndex (4, 5, 9), true, ((mkRat (42757) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [175, 36, 191, 9, 0, 199], ⟨areaIndex (1, 3, 6), true, ((mkRat (154473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [175, 36, 191, 9, 186, 35, 214], ⟨areaIndex (4, 6, 9), true, ((mkRat (4801) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 211, 200, 12, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (258131) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 6, false⟩, [99, 214, 16, 12, 207, 178], ⟨areaIndex (0, 5, 6), true, ((mkRat (1738) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [54, 39, 27, 181, 0, 7, 205], ⟨areaIndex (0, 3, 9), true, ((mkRat (524497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [54, 39, 27, 181, 204, 207, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (20547) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [54, 39, 27, 181, 3, 208], ⟨areaIndex (0, 7, 9), true, ((mkRat (315137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [54, 39, 27, 181, 192, 209], ⟨areaIndex (3, 7, 9), true, ((mkRat (165083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [57, 42, 41, 213, 23, 188, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (65907) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [36, 9, 218], ⟨areaIndex (0, 3, 5), true, ((mkRat (18577) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [202, 12, 218], ⟨areaIndex (0, 4, 6), true, ((mkRat (359551) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [39, 186, 221], ⟨areaIndex (0, 4, 7), true, ((mkRat (152453) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [212, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (567) 1600))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [214, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (89257) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 21, 215], ⟨areaIndex (1, 2, 3), true, ((mkRat (340473) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [39, 223, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (158907) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 222, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (351083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [224, 1, 12, 0, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (23341) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [205, 1, 226, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (281269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [12, 220, 225, 16, 99], ⟨areaIndex (0, 5, 6), true, ((mkRat (111399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [36, 0, 199, 9, 217], ⟨areaIndex (1, 3, 6), true, ((mkRat (77827) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [31, 210, 29, 231, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (134877) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [231, 1, 230, 7, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (330261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 12, 201, 224, 136], ⟨areaIndex (0, 2, 5), true, ((mkRat (35343) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [39, 233, 27, 226, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (79139) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 239, 39, 219, 99], ⟨areaIndex (3, 7, 9), true, ((mkRat (165821) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [229, 12, 29, 1, 20, 7, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (170363) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [230, 16, 39, 232, 27, 12, 59], ⟨areaIndex (0, 5, 7), true, ((mkRat (11537) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [237, 238, 7, 20, 1, 29, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (37743) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [237, 234, 7, 26, 1, 36, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (155497) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [235, 9, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (142519) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 232, 234], ⟨areaIndex (0, 1, 6), true, ((mkRat (297763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [231, 7, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (142699) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 9, 234], ⟨areaIndex (0, 3, 5), true, ((mkRat (297399) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [244, 12, 234], ⟨areaIndex (0, 4, 6), true, ((mkRat (44987) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [39, 228, 239], ⟨areaIndex (0, 4, 7), true, ((mkRat (95823) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 240, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (351821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [43, 20, 238, 232, 7, 237, 236], ⟨areaIndex (3, 4, 5), true, ((mkRat (183613) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [44, 241, 248, 232, 250, 230, 251], ⟨areaIndex (4, 5, 7), true, ((mkRat (12971) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [44, 241, 248, 232, 227, 25, 34], ⟨areaIndex (4, 5, 8), true, ((mkRat (168597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 9, false⟩, [44, 241, 248, 232, 239, 27, 240], ⟨areaIndex (5, 7, 9), true, ((mkRat (73911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [245, 26, 234, 232, 228, 223, 216], ⟨areaIndex (4, 5, 9), true, ((mkRat (172127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [217, 36, 234, 9, 0, 241], ⟨areaIndex (1, 3, 6), true, ((mkRat (155707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [217, 36, 234, 9, 228, 35, 256], ⟨areaIndex (4, 6, 9), true, ((mkRat (2419) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 253, 242, 12, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (102903) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 6, false⟩, [99, 256, 16, 12, 249, 220], ⟨areaIndex (0, 5, 6), true, ((mkRat (111467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [54, 39, 27, 223, 0, 7, 247], ⟨areaIndex (0, 3, 9), true, ((mkRat (131297) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [54, 39, 27, 223, 246, 249, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (205701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [54, 39, 27, 223, 233, 250], ⟨areaIndex (0, 7, 9), true, ((mkRat (79397) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [57, 42, 41, 255, 23, 230, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (131833) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [36, 9, 260], ⟨areaIndex (0, 3, 5), true, ((mkRat (297467) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [244, 12, 260], ⟨areaIndex (0, 4, 6), true, ((mkRat (89991) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [39, 228, 263], ⟨areaIndex (0, 4, 7), true, ((mkRat (11994) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [254, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (354597) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [256, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (358127) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 21, 257], ⟨areaIndex (1, 2, 3), true, ((mkRat (341707) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [39, 264, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (317833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [265, 1, 12, 0, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (46693) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [247, 1, 267, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (70803) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [12, 262, 266, 16, 99], ⟨areaIndex (0, 5, 6), true, ((mkRat (55763) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [36, 0, 241, 9, 259], ⟨areaIndex (1, 3, 6), true, ((mkRat (31247) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [31, 252, 29, 251, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (5407) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [251, 1, 271, 7, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (330351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 12, 243, 265, 136], ⟨areaIndex (0, 2, 5), true, ((mkRat (70799) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [39, 273, 27, 267, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (318763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 279, 39, 261, 99], ⟨areaIndex (3, 7, 9), true, ((mkRat (166393) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [270, 12, 29, 1, 20, 7, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (170503) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [271, 16, 39, 272, 27, 12, 59], ⟨areaIndex (0, 5, 7), true, ((mkRat (230759) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [277, 278, 7, 20, 1, 29, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (94411) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [277, 274, 7, 26, 1, 36, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (3889) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [275, 9, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (113899) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 272, 274], ⟨areaIndex (0, 1, 6), true, ((mkRat (37239) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [251, 7, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (35767) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 9, 274], ⟨areaIndex (0, 3, 5), true, ((mkRat (148763) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [284, 12, 274], ⟨areaIndex (0, 4, 6), true, ((mkRat (180043) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [39, 269, 279], ⟨areaIndex (0, 4, 7), true, ((mkRat (76989) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 280, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (352393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [43, 20, 278, 272, 7, 277, 276], ⟨areaIndex (3, 4, 5), true, ((mkRat (91913) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [44, 281, 288, 272, 290, 271, 291], ⟨areaIndex (4, 5, 7), true, ((mkRat (415917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [44, 281, 288, 272, 268, 25, 34], ⟨areaIndex (4, 5, 8), true, ((mkRat (168693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 9, false⟩, [44, 281, 288, 272, 279, 27, 280], ⟨areaIndex (5, 7, 9), true, ((mkRat (148387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [285, 26, 274, 272, 269, 264, 258], ⟨areaIndex (4, 5, 9), true, ((mkRat (43139) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [259, 36, 274, 9, 0, 281], ⟨areaIndex (1, 3, 6), true, ((mkRat (156261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [259, 36, 274, 9, 269, 35, 296], ⟨areaIndex (4, 6, 9), true, ((mkRat (77651) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 293, 282, 12, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (513633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 6, false⟩, [99, 296, 16, 12, 289, 262], ⟨areaIndex (0, 5, 6), true, ((mkRat (2231) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [54, 39, 27, 264, 0, 7, 287], ⟨areaIndex (0, 3, 9), true, ((mkRat (525573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [54, 39, 27, 264, 286, 289, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (102891) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [54, 39, 27, 264, 273, 290], ⟨areaIndex (0, 7, 9), true, ((mkRat (319307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [57, 42, 41, 295, 23, 271, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (32959) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [36, 9, 300], ⟨areaIndex (0, 3, 5), true, ((mkRat (5951) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [284, 12, 300], ⟨areaIndex (0, 4, 6), true, ((mkRat (36011) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [39, 269, 303], ⟨areaIndex (0, 4, 7), true, ((mkRat (385217) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [294, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (354693) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [296, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (89639) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 21, 297], ⟨areaIndex (1, 2, 3), true, ((mkRat (342261) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [39, 304, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (79459) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [305, 1, 12, 0, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (46697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [287, 1, 307, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (284237) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [12, 302, 306, 16, 99], ⟨areaIndex (0, 5, 6), true, ((mkRat (111571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [36, 0, 281, 9, 299], ⟨areaIndex (1, 3, 6), true, ((mkRat (156529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [31, 292, 29, 291, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (270757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [291, 1, 311, 7, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (33041) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 12, 283, 305, 136], ⟨areaIndex (0, 2, 5), true, ((mkRat (1771) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [39, 313, 27, 307, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (319927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 319, 39, 301, 99], ⟨areaIndex (3, 7, 9), true, ((mkRat (83349) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [310, 12, 29, 1, 20, 7, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (85283) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [311, 16, 39, 312, 27, 12, 59], ⟨areaIndex (0, 5, 7), true, ((mkRat (57691) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [317, 318, 7, 20, 1, 29, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (37773) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [317, 314, 7, 26, 1, 36, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (77793) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [315, 9, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (569201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 312, 314], ⟨areaIndex (0, 1, 6), true, ((mkRat (59593) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [291, 7, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (71677) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 9, 314], ⟨areaIndex (0, 3, 5), true, ((mkRat (297571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [324, 12, 314], ⟨areaIndex (0, 4, 6), true, ((mkRat (360157) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [39, 309, 319], ⟨areaIndex (0, 4, 7), true, ((mkRat (771483) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 320, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (176349) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [43, 20, 318, 312, 7, 317, 316], ⟨areaIndex (3, 4, 5), true, ((mkRat (367937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [44, 321, 328, 312, 330, 311, 331], ⟨areaIndex (4, 5, 7), true, ((mkRat (416321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [44, 321, 328, 312, 308, 25, 34], ⟨areaIndex (4, 5, 8), true, ((mkRat (33747) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 9, false⟩, [44, 321, 328, 312, 319, 27, 320], ⟨areaIndex (5, 7, 9), true, ((mkRat (74341) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [325, 26, 314, 312, 309, 304, 298], ⟨areaIndex (4, 5, 9), true, ((mkRat (172729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [299, 36, 314, 9, 0, 321], ⟨areaIndex (1, 3, 6), true, ((mkRat (156541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [299, 36, 314, 9, 309, 35, 336], ⟨areaIndex (4, 6, 9), true, ((mkRat (77759) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 333, 322, 12, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (128303) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 6, false⟩, [99, 336, 16, 12, 329, 302], ⟨areaIndex (0, 5, 6), true, ((mkRat (5579) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [54, 39, 27, 304, 0, 7, 327], ⟨areaIndex (0, 3, 9), true, ((mkRat (32867) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [54, 39, 27, 304, 326, 329, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (205811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [54, 39, 27, 304, 313, 330], ⟨areaIndex (0, 7, 9), true, ((mkRat (320177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [57, 42, 41, 335, 23, 311, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (131837) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [36, 9, 340], ⟨areaIndex (0, 3, 5), true, ((mkRat (14879) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [324, 12, 340], ⟨areaIndex (0, 4, 6), true, ((mkRat (180083) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [39, 309, 343], ⟨areaIndex (0, 4, 7), true, ((mkRat (771733) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [334, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (70947) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [336, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (358729) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 21, 337], ⟨areaIndex (1, 2, 3), true, ((mkRat (342541) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [39, 344, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (317837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [345, 1, 12, 0, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (93397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [327, 1, 347, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (569441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [12, 342, 346, 16, 99], ⟨areaIndex (0, 5, 6), true, ((mkRat (111587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [36, 0, 321, 9, 339], ⟨areaIndex (1, 3, 6), true, ((mkRat (156669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [31, 332, 29, 331, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (54197) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [331, 1, 351, 7, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (330441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 12, 323, 345, 136], ⟨areaIndex (0, 2, 5), true, ((mkRat (141711) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [39, 353, 27, 347, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (80117) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 359, 39, 341, 99], ⟨areaIndex (3, 7, 9), true, ((mkRat (10429) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [350, 12, 29, 1, 20, 7, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (85299) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [351, 16, 39, 352, 27, 12, 59], ⟨areaIndex (0, 5, 7), true, ((mkRat (115383) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [357, 358, 7, 20, 1, 29, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (188883) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [357, 354, 7, 26, 1, 36, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (155597) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [355, 9, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (569061) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 352, 354], ⟨areaIndex (0, 1, 6), true, ((mkRat (4656) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [331, 7, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (287013) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 9, 354], ⟨areaIndex (0, 3, 5), true, ((mkRat (297587) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [364, 12, 354], ⟨areaIndex (0, 4, 6), true, ((mkRat (45023) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [39, 349, 359], ⟨areaIndex (0, 4, 7), true, ((mkRat (772197) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 360, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (11027) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [43, 20, 358, 352, 7, 357, 356], ⟨areaIndex (3, 4, 5), true, ((mkRat (184047) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [44, 361, 368, 352, 370, 351, 371], ⟨areaIndex (4, 5, 7), true, ((mkRat (416507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [44, 361, 368, 352, 348, 25, 34], ⟨areaIndex (4, 5, 8), true, ((mkRat (33751) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [365, 26, 354, 352, 349, 344, 338], ⟨areaIndex (4, 5, 9), true, ((mkRat (172803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [339, 36, 354, 9, 0, 361], ⟨areaIndex (1, 3, 6), true, ((mkRat (6267) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [339, 36, 354, 9, 349, 35, 375], ⟨areaIndex (4, 6, 9), true, ((mkRat (77807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 373, 362, 12, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (513017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 6, false⟩, [99, 375, 16, 12, 369, 342], ⟨areaIndex (0, 5, 6), true, ((mkRat (111591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [54, 39, 27, 344, 0, 7, 367], ⟨areaIndex (0, 3, 9), true, ((mkRat (526031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [54, 39, 27, 344, 366, 369, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (102911) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [54, 39, 27, 344, 353, 370], ⟨areaIndex (0, 7, 9), true, ((mkRat (320579) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [36, 9, 379], ⟨areaIndex (0, 3, 5), true, ((mkRat (297591) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [364, 12, 379], ⟨areaIndex (0, 4, 6), true, ((mkRat (90047) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [39, 349, 382], ⟨areaIndex (0, 4, 7), true, ((mkRat (193077) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [374, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (70951) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [375, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (358803) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 21, 376], ⟨areaIndex (1, 2, 3), true, ((mkRat (13707) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [383, 1, 12, 0, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (46699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [367, 1, 385, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (284937) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [12, 381, 384, 16, 99], ⟨areaIndex (0, 5, 6), true, ((mkRat (55797) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [36, 0, 361, 9, 378], ⟨areaIndex (1, 3, 6), true, ((mkRat (78367) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [31, 372, 29, 371, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (271109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [371, 1, 351, 7, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (330457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 12, 363, 383, 136], ⟨areaIndex (0, 2, 5), true, ((mkRat (35431) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [39, 390, 27, 385, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (320709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 396, 39, 380, 99], ⟨areaIndex (3, 7, 9), true, ((mkRat (83471) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [388, 12, 29, 1, 20, 7, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (170613) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [394, 395, 7, 20, 1, 29, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (188891) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [394, 391, 7, 26, 1, 36, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (77801) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [392, 9, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (142249) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 389, 391], ⟨areaIndex (0, 1, 6), true, ((mkRat (37249) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [371, 7, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (287179) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 9, 391], ⟨areaIndex (0, 3, 5), true, ((mkRat (148797) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [400, 12, 391], ⟨areaIndex (0, 4, 6), true, ((mkRat (90049) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [39, 387, 396], ⟨areaIndex (0, 4, 7), true, ((mkRat (24141) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 397, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (176471) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [43, 20, 395, 389, 7, 394, 393], ⟨areaIndex (3, 4, 5), true, ((mkRat (368179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [44, 398, 404, 389, 406, 351, 407], ⟨areaIndex (4, 5, 7), true, ((mkRat (41659) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [44, 398, 404, 389, 386, 25, 34], ⟨areaIndex (4, 5, 8), true, ((mkRat (42191) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [401, 26, 391, 389, 387, 344, 377], ⟨areaIndex (4, 5, 9), true, ((mkRat (43209) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [378, 36, 391, 9, 0, 398], ⟨areaIndex (1, 3, 6), true, ((mkRat (156737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [378, 36, 391, 9, 406, 407, 409], ⟨areaIndex (4, 6, 7), true, ((mkRat (22027) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [50, 409, 362, 12, 47, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (512931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [99, 411, 16, 12, 99], ⟨areaIndex (0, 4, 5), false, ((mkRat (205863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 6, false⟩, [99, 411, 16, 12, 405, 381], ⟨areaIndex (0, 5, 6), true, ((mkRat (22319) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [54, 39, 27, 344, 0, 7, 403], ⟨areaIndex (0, 3, 9), true, ((mkRat (263059) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [54, 39, 27, 344, 402, 405, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (205827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [54, 39, 27, 344, 390, 406], ⟨areaIndex (0, 7, 9), true, ((mkRat (160379) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [36, 9, 416], ⟨areaIndex (0, 3, 5), true, ((mkRat (59519) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [400, 12, 416], ⟨areaIndex (0, 4, 6), true, ((mkRat (360197) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [39, 387, 419], ⟨areaIndex (0, 4, 7), true, ((mkRat (772561) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [410, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (88691) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [411, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (89709) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 21, 412], ⟨areaIndex (1, 2, 3), true, ((mkRat (342737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [403, 1, 422, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (570067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [12, 418, 421, 16, 99], ⟨areaIndex (0, 5, 6), true, ((mkRat (111597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [408, 9, 36, 7, 414], ⟨areaIndex (3, 4, 6), true, ((mkRat (226367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [407, 9, 428, 403, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (99083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [407, 1, 351, 7, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (66093) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 12, 399, 420, 136], ⟨areaIndex (0, 2, 5), true, ((mkRat (14173) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [39, 426, 27, 422, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (64163) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 432, 39, 417, 99], ⟨areaIndex (3, 7, 9), true, ((mkRat (8349) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [425, 12, 29, 1, 20, 7, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (8531) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [430, 431, 7, 20, 1, 29, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (37779) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [430, 427, 7, 26, 1, 36, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (38901) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 413, 430, 17, 1, 429, 47], ⟨areaIndex (1, 6, 7), true, ((mkRat (175053) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 40, 430, 18, 1, 38, 47], ⟨areaIndex (1, 8, 9), true, ((mkRat (52627) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 389, 427], ⟨areaIndex (0, 1, 6), true, ((mkRat (59599) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [435, 431, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (3389) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [407, 7, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (287257) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 9, 427], ⟨areaIndex (0, 3, 5), true, ((mkRat (297597) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [436, 12, 427], ⟨areaIndex (0, 4, 6), true, ((mkRat (360201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [39, 424, 432], ⟨areaIndex (0, 4, 7), true, ((mkRat (772651) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [27, 438, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (145627) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 433, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (17649) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [44, 434, 442, 389, 444, 351, 446], ⟨areaIndex (4, 5, 7), true, ((mkRat (416627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [47, 428, 443, 9, 441, 446], ⟨areaIndex (3, 6, 7), true, ((mkRat (3097) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [414, 36, 427, 9, 47, 415], ⟨areaIndex (0, 4, 6), false, ((mkRat (13333) 20000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 440 (0, 2, 4) true, [((mkRat (-3389) 8000), []), (1, [1])]⟩,
    ⟨.endpoint 444 (0, 4, 7) false, [((mkRat (-772651) 1000000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 423 (0, 4, 8) false, [((mkRat (-88691) 250000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 37 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 446 (3, 4, 7) false, [((mkRat (-67649) 50000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 445 (1, 7, 8) true, [((mkRat (-145627) 500000), []), (-1, [0, 8]), (1, [0, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 351 (1, 4, 7) false, [((mkRat (-317837) 1000000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 20 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 29 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 448 (3, 6, 7) false, [((mkRat (-3097) 31250), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 439 (0, 1, 6) false, [((mkRat (-59599) 200000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 433 (3, 7, 9) true, [((mkRat (-8349) 50000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 39 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 36 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 9 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 12 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 27 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 449 (0, 4, 6) false, [((mkRat (13333) 20000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 424 (0, 4, 9) false, [((mkRat (-89709) 250000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 437 (1, 6, 7) true, [((mkRat (-175053) 500000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 447 (4, 5, 7) true, [((mkRat (-416627) 1000000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 8, 4, 1) [5] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.endpoint 32 (2, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩],
    [⟨0, 2, true, ((mkRat (11359) 100000))⟩,
    ⟨1, 1, true, ((mkRat (3389) 8000))⟩,
    ⟨2, 8, true, ((mkRat (413319) 500000))⟩,
    ⟨3, 10, true, ((mkRat (445137) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (11359) 100000))⟩,
    ⟨5, 10, false, ((mkRat (417127) 500000))⟩,
    ⟨6, 2, false, ((mkRat (69119) 250000))⟩,
    ⟨6, 3, false, ((mkRat (185457) 500000))⟩,
    ⟨6, 8, true, ((mkRat (418557) 500000))⟩,
    ⟨6, 9, true, ((mkRat (511803) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (166651) 200000))⟩,
    ⟨8, 0, false, ((mkRat (782609) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (662087) 1000000))⟩,
    ⟨9, 1, true, ((mkRat (212793) 500000))⟩,
    ⟨9, 4, false, ((mkRat (89781) 250000))⟩,
    ⟨9, 5, false, ((mkRat (272561) 500000))⟩,
    ⟨10, 5, true, ((mkRat (42907) 125000))⟩,
    ⟨11, 6, false, ((mkRat (409659) 500000))⟩,
    ⟨12, 6, true, ((mkRat (380771) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (695569) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (415423) 500000))⟩,
    ⟨15, 7, false, ((mkRat (78187) 200000))⟩,
    ⟨16, 7, true, ((mkRat (136251) 1000000))⟩,
    ⟨17, 4, true, ((mkRat (13199) 100000))⟩,
    ⟨18, 13, true, ((mkRat (326853) 500000))⟩,
    ⟨19, 6, false, ((mkRat (405827) 500000))⟩,
    ⟨20, 12, true, ((mkRat (43309) 100000))⟩,
    ⟨21, 7, false, ((mkRat (96653) 250000))⟩,
    ⟨22, 5, false, ((mkRat (261571) 500000))⟩,
    ⟨23, 1, false, ((mkRat (782609) 1000000))⟩,
    ⟨24, 10, true, ((mkRat (14211) 31250))⟩,
    ⟨25, 10, false, ((mkRat (415223) 500000))⟩,
    ⟨0, 2, true, ((mkRat (118833) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (118833) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (82881) 100000))⟩,
    ⟨6, 2, false, ((mkRat (52301) 200000))⟩,
    ⟨6, 3, false, ((mkRat (350249) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (53583) 62500))⟩,
    ⟨6, 9, true, ((mkRat (103883) 200000))⟩,
    ⟨7, 11, true, ((mkRat (210139) 250000))⟩,
    ⟨8, 0, false, ((mkRat (769893) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (132041) 200000))⟩,
    ⟨9, 1, true, ((mkRat (57021) 125000))⟩,
    ⟨9, 4, false, ((mkRat (39111) 125000))⟩,
    ⟨9, 5, false, ((mkRat (104243) 200000))⟩,
    ⟨10, 5, true, ((mkRat (357143) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (19353) 50000))⟩,
    ⟨13, 12, false, ((mkRat (345781) 500000))⟩,
    ⟨14, 13, false, ((mkRat (406773) 500000))⟩,
    ⟨15, 7, false, ((mkRat (357831) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (27799) 200000))⟩,
    ⟨17, 4, true, ((mkRat (1693) 12500))⟩,
    ⟨18, 13, true, ((mkRat (661647) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (39599) 50000))⟩,
    ⟨20, 12, true, ((mkRat (437461) 1000000))⟩,
    ⟨22, 5, false, ((mkRat (32549) 62500))⟩,
    ⟨26, 6, true, ((mkRat (394593) 1000000))⟩,
    ⟨23, 1, false, ((mkRat (769893) 1000000))⟩,
    ⟨24, 10, true, ((mkRat (457397) 1000000))⟩,
    ⟨25, 10, false, ((mkRat (165643) 200000))⟩,
    ⟨0, 2, true, ((mkRat (30199) 250000))⟩,
    ⟨4, 3, true, ((mkRat (30199) 250000))⟩,
    ⟨5, 10, false, ((mkRat (82759) 100000))⟩,
    ⟨6, 2, false, ((mkRat (258729) 1000000))⟩,
    ⟨6, 3, false, ((mkRat (172809) 500000))⟩,
    ⟨6, 8, true, ((mkRat (862067) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (16321) 31250))⟩,
    ⟨7, 11, true, ((mkRat (843133) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (766611) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (82469) 125000))⟩,
    ⟨9, 1, true, ((mkRat (60087) 125000))⟩,
    ⟨9, 4, false, ((mkRat (72477) 250000))⟩,
    ⟨9, 5, false, ((mkRat (510953) 1000000))⟩,
    ⟨10, 5, true, ((mkRat (365243) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (690179) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (50633) 62500))⟩,
    ⟨15, 7, false, ((mkRat (342801) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (28133) 200000))⟩,
    ⟨17, 4, true, ((mkRat (137119) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (664393) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (785129) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (109773) 250000))⟩,
    ⟨26, 6, true, ((mkRat (206427) 500000))⟩,
    ⟨23, 1, false, ((mkRat (766611) 1000000))⟩,
    ⟨24, 10, true, ((mkRat (458243) 1000000))⟩,
    ⟨25, 10, false, ((mkRat (165489) 200000))⟩],
    [((mkRat (347) 500), (mkRat (766611) 1000000)), ((mkRat (60087) 125000), (mkRat (766611) 1000000)), ((mkRat (30199) 250000), (mkRat (258729) 1000000)), ((mkRat (30199) 250000), (mkRat (172809) 500000)), ((mkRat (137119) 1000000), (mkRat (72477) 250000)), ((mkRat (365243) 1000000), (mkRat (510953) 1000000)), ((mkRat (206427) 500000), (mkRat (785129) 1000000)), ((mkRat (28133) 200000), (mkRat (342801) 1000000)), ((mkRat (862067) 1000000), 1), ((mkRat (16321) 31250), (mkRat (82469) 125000)), ((mkRat (458243) 1000000), (mkRat (165489) 200000)), ((mkRat (843133) 1000000), 1), ((mkRat (109773) 250000), (mkRat (690179) 1000000)), ((mkRat (664393) 1000000), (mkRat (50633) 62500))]⟩⟩

def bittt_node_rmpppmmmmpppmpEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-485823677509) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-147187901991) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-4971786903) 31250000000)),
    .box (0, 6, 8) true ((mkRat (-64441858137) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-129125657007) 500000000000)),
    .box (1, 3, 5) false ((mkRat (-1054410923) 62500000000)),
    .box (1, 3, 9) true ((mkRat (-15098615393) 125000000000)),
    .box (1, 5, 6) true ((mkRat (42422278521) 500000000000)),
    .box (1, 5, 7) true ((mkRat (-864107657) 8000000000)),
    .box (1, 5, 8) true ((mkRat (-13041121781) 125000000000)),
    .box (1, 5, 9) true ((mkRat (-1121736987) 15625000000)),
    .box (1, 6, 7) true ((mkRat (-167928435421) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-222504638939) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-52918632199) 500000000000)),
    .box (1, 8, 9) false ((mkRat (7651606431) 250000000000)),
    .box (2, 4, 5) true ((mkRat (-68960153) 10000000000)),
    .box (2, 4, 9) false ((mkRat (47814197751) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-238936318489) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-29877446219) 200000000000)),
    .box (2, 5, 9) false ((mkRat (-1648445673) 15625000000)),
    .box (2, 7, 9) true ((mkRat (-3229330991) 31250000000)),
    .box (3, 4, 5) true ((mkRat (-14064406587) 50000000000)),
    .box (3, 5, 8) false ((mkRat (-695841219) 2500000000)),
    .box (3, 5, 9) false ((mkRat (-1145189857) 7812500000)),
    .box (3, 6, 8) false ((mkRat (-17468255371) 500000000000)),
    .box (3, 6, 9) false ((mkRat (7721149553) 1000000000000)),
    .box (4, 5, 6) true ((mkRat (1246885897) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-271523050183) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-28145474199) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-129443055343) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (86071948851) 1000000000000)),
    .box (5, 6, 7) true ((mkRat (-1004577491) 31250000000)),
    .box (5, 6, 8) true ((mkRat (-6253243801) 100000000000)),
    .box (5, 6, 9) true ((mkRat (-10031820807) 250000000000)),
    .box (5, 7, 9) true ((mkRat (-28232152431) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (-20891708373) 500000000000)),
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(1, 5, 6), [], 3, ((1, 3, 6), false)⟩ 2 3 true], ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (47580293) 500000000))),
    (.floor (0, 1, 7) false, ((mkRat (299137249) 500000000))),
    (.floor (0, 2, 4) true, ((mkRat (60087) 125000))),
    (.floor (0, 2, 5) true, ((mkRat (21946356141) 125000000000))),
    (.floor (0, 2, 7) true, ((mkRat (980679927) 3906250000))),
    (.floor (0, 3, 4) true, ((mkRat (455289300239) 500000000000))),
    (.floor (0, 3, 5) true, ((mkRat (72558848267) 250000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 9) true, ((mkRat (485823677509) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (14582060131) 31250000000))),
    (.floor (1, 3, 4) true, ((mkRat (36842389259) 125000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (71060817607) 250000000000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (587692425321) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (766611) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (198344497419) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (766611) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (61588020399) 62500000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (123597393319) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (138904438667) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (7319622121) 7812500000))),
    (.cap (0, 7, 8) true .box, ((mkRat (23771015997) 31250000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (32654634633) 62500000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (63013702509) 125000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (134739) 250000))),
    (.cap (1, 4, 7) false .box, ((mkRat (11417258997) 31250000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (70846654069) 200000000000))),
    (.cap (2, 5, 7) false .box, ((mkRat (534559415701) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (29615766939) 62500000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (138131756331) 250000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (497293974321) 1000000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [17, 5, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (363731) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [50, 35, 25], ⟨areaIndex (1, 4, 9), false, ((mkRat (179353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [16, 2, 17, 0, 38], ⟨areaIndex (1, 3, 5), true, ((mkRat (154999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [31, 0, 20, 10, 42], ⟨areaIndex (1, 3, 7), true, ((mkRat (279943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [32, 0, 20, 11, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (210809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [33, 0, 58, 9, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (31941) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [31, 1, 22, 7, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (74713) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [27, 13, 31, 4, 42], ⟨areaIndex (2, 4, 7), true, ((mkRat (67257) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 13, 35, 7, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (7873) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [32, 22, 35, 62, 53], ⟨areaIndex (1, 4, 9), true, ((mkRat (113411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [35, 3, 25, 13, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (164473) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [63, 25, 35, 19, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (10219) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [32, 25, 35, 60, 57], ⟨areaIndex (3, 7, 9), true, ((mkRat (78767) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [35, 26, 36, 25, 57], ⟨areaIndex (7, 8, 9), true, ((mkRat (48223) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [16, 12, 28, 1, 17, 7, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (178157) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [8, 18, 33, 56, 9, 17, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (132959) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 9), [12, 60, 14, 62, 64, 70, 39], ⟨areaIndex (4, 5, 9), true, ((mkRat (67507) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [62, 5, 7, 17, 1, 28, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (42551) 200000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [16, 35, 30, 65, 19, 32, 49], ⟨areaIndex (2, 4, 9), true, ((mkRat (148231) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 36, 62, 15, 1, 34, 42], ⟨areaIndex (1, 8, 9), true, ((mkRat (102479) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [70, 39, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (246647) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [61, 9, 39], ⟨areaIndex (0, 1, 6), false, ((mkRat (256953) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (321119) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [73, 5, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (19253) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [33, 9, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (318959) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [72, 12, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (160507) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 81, 66], ⟨areaIndex (0, 4, 7), true, ((mkRat (9287) 12500))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [35, 65, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (299411) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [25, 75, 69], ⟨areaIndex (1, 7, 8), true, ((mkRat (11677) 40000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [74, 67, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (445611) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 68, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (171767) 500000))⟩⟩,
    ⟨.support (.relation (.supportQuad (7, 1, 4, 8) [9] false 0)) ⟨areaIndex (1, 7, 8), areaIndex (1, 4, 7), areaIndex (4, 7, 8), (mkRat (2697) 5000)⟩, [84, 50], ⟨areaIndex (4, 7, 8), true, ((mkRat (18839) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [38, 17, 5, 2, 7, 62, 27], ⟨areaIndex (3, 4, 5), true, ((mkRat (193861) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 9, false⟩, [39, 70, 80, 2, 66, 25, 68], ⟨areaIndex (5, 7, 9), true, ((mkRat (155843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [39, 61, 9, 78, 81, 65, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (142977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [77, 24, 71, 2, 81, 65, 90], ⟨areaIndex (4, 5, 9), true, ((mkRat (31291) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [42, 88, 12, 80, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (239) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [76, 33, 71, 9, 0, 70], ⟨areaIndex (1, 3, 6), true, ((mkRat (82213) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 1, 4, true⟩, [46, 69, 15, 66, 1, 83, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (23647) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [50, 35, 25, 94, 56, 79, 6], ⟨areaIndex (0, 2, 9), true, ((mkRat (338351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [50, 35, 25, 94, 0, 7, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (109081) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 4, false⟩, [50, 35, 25, 94, 1, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (21813) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [50, 35, 25, 94, 3, 82], ⟨areaIndex (0, 7, 9), true, ((mkRat (341409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 2, 7, false⟩, [50, 35, 25, 94, 19, 85], ⟨areaIndex (2, 7, 9), true, ((mkRat (14513) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [50, 35, 25, 94, 59, 86], ⟨areaIndex (3, 7, 9), true, ((mkRat (31741) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 4, 5, true⟩, [50, 35, 25, 94, 21, 54], ⟨areaIndex (4, 5, 9), false, ((mkRat (61891) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 7, 8, false⟩, [50, 35, 25, 94, 84, 87], ⟨areaIndex (7, 8, 9), true, ((mkRat (49143) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [53, 35, 100, 32, 7, 82], ⟨areaIndex (0, 4, 9), true, ((mkRat (324529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [55, 102, 37, 89, 21, 83, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (131601) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 5, 92], ⟨areaIndex (0, 1, 2), true, ((mkRat (36417) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [39, 70, 92], ⟨areaIndex (0, 3, 5), false, ((mkRat (246427) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [35, 103, 98], ⟨areaIndex (0, 4, 7), true, ((mkRat (379469) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [91, 12, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (68491) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [29, 18, 93], ⟨areaIndex (1, 2, 3), true, ((mkRat (175213) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 104, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (317601) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [74, 99, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (473439) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [32, 100, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (68941) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [109, 7, 48, 40, 39], ⟨areaIndex (2, 3, 4), true, ((mkRat (285807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [33, 0, 70, 9, 106], ⟨areaIndex (1, 3, 6), true, ((mkRat (164573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [112, 1, 110, 7, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (34289) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 107, 35, 7, 97], ⟨areaIndex (3, 4, 7), true, ((mkRat (3559) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [35, 3, 25, 107, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (86369) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [111, 25, 35, 19, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (59823) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 117, 35, 96, 97], ⟨areaIndex (3, 7, 9), true, ((mkRat (94957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [35, 75, 36, 25, 57], ⟨areaIndex (7, 8, 9), true, ((mkRat (101361) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [109, 12, 28, 1, 17, 7, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (93411) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [110, 14, 35, 92, 25, 12, 57], ⟨areaIndex (0, 5, 7), true, ((mkRat (3281) 12500))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [80, 18, 33, 105, 9, 17, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (2763) 20000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [115, 5, 7, 17, 1, 28, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (5571) 25000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 119, 110, 96, 3, 32, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (131561) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [109, 35, 30, 104, 19, 32, 49], ⟨areaIndex (2, 4, 9), true, ((mkRat (32739) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 36, 115, 15, 1, 34, 42], ⟨areaIndex (1, 8, 9), true, ((mkRat (21327) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [121, 39, 92], ⟨areaIndex (0, 3, 5), false, ((mkRat (484189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [114, 9, 39], ⟨areaIndex (0, 1, 6), false, ((mkRat (254519) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 92, 123], ⟨areaIndex (0, 1, 6), true, ((mkRat (1307) 4000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [124, 5, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (49141) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [116, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (164783) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [33, 9, 123], ⟨areaIndex (0, 3, 5), true, ((mkRat (6483) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 108, 117], ⟨areaIndex (0, 4, 7), true, ((mkRat (780931) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [126, 118, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (495987) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 119, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (187957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [38, 17, 5, 92, 7, 115, 113], ⟨areaIndex (3, 4, 5), true, ((mkRat (401727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [39, 121, 133, 92, 134, 110, 136], ⟨areaIndex (4, 5, 7), true, ((mkRat (87557) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 9, false⟩, [39, 121, 133, 92, 117, 25, 119], ⟨areaIndex (5, 7, 9), true, ((mkRat (166613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [39, 114, 9, 130, 108, 104, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (75617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [129, 24, 123, 92, 108, 104, 140], ⟨areaIndex (4, 5, 9), true, ((mkRat (17381) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [42, 137, 12, 133, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (9609) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [128, 33, 123, 9, 0, 121], ⟨areaIndex (1, 3, 6), true, ((mkRat (84591) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [45, 138, 122, 12, 42, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (482301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [97, 141, 14, 12, 131, 95], ⟨areaIndex (0, 2, 5), true, ((mkRat (44221) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [97, 141, 14, 12, 39, 115, 125], ⟨areaIndex (1, 3, 5), false, ((mkRat (310579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [50, 35, 25, 104, 0, 7, 132], ⟨areaIndex (0, 3, 9), true, ((mkRat (142557) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 2, 7, false⟩, [50, 35, 25, 104, 19, 135], ⟨areaIndex (2, 7, 9), true, ((mkRat (30629) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [55, 120, 37, 139, 21, 110, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (135003) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 145, 142], ⟨areaIndex (0, 1, 2), true, ((mkRat (182987) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [124, 145, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (123181) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [138, 12, 122], ⟨areaIndex (0, 4, 7), true, ((mkRat (158653) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [141, 12, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (35981) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [29, 18, 143], ⟨areaIndex (1, 2, 3), true, ((mkRat (177591) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 149, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (321003) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [126, 148, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (501727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [33, 0, 121, 9, 144], ⟨areaIndex (1, 3, 6), true, ((mkRat (33969) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [30, 115, 136, 154, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (306901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [156, 1, 155, 151, 45], ⟨areaIndex (1, 2, 4), true, ((mkRat (109309) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [136, 1, 155, 7, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (174647) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 3⟩), [28, 142, 17, 133, 146], ⟨areaIndex (0, 2, 5), true, ((mkRat (183383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [35, 3, 25, 152, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (177107) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [156, 25, 35, 19, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (246493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 162, 35, 147, 97], ⟨areaIndex (3, 7, 9), true, ((mkRat (49267) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [35, 127, 36, 25, 57], ⟨areaIndex (7, 8, 9), true, ((mkRat (25879) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [154, 12, 28, 1, 17, 7, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (187399) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [155, 14, 35, 142, 25, 12, 57], ⟨areaIndex (0, 5, 7), true, ((mkRat (132249) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [136, 150, 152, 154, 132, 159, 42], ⟨areaIndex (1, 2, 7), true, ((mkRat (498653) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [133, 18, 33, 150, 9, 17, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (27879) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [136, 142, 152, 166, 132, 21, 42], ⟨areaIndex (1, 5, 7), true, ((mkRat (109309) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [160, 161, 7, 17, 1, 28, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (227867) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 164, 155, 147, 3, 32, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (137159) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [154, 35, 30, 149, 168, 32, 49], ⟨areaIndex (2, 4, 9), true, ((mkRat (170629) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 4 5 7), [21, 165, 170, 36, 155, 37, 54], ⟨areaIndex (1, 8, 9), true, ((mkRat (108251) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [157, 9, 39], ⟨areaIndex (0, 1, 6), false, ((mkRat (251883) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 142, 169], ⟨areaIndex (0, 1, 6), true, ((mkRat (65697) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [171, 161, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (2017) 4000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [136, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (17479) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [33, 9, 169], ⟨areaIndex (0, 3, 5), true, ((mkRat (65079) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 153, 162], ⟨areaIndex (0, 4, 7), true, ((mkRat (50439) 62500))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [173, 163, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (255061) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 164, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (95767) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [38, 17, 161, 142, 7, 160, 158], ⟨areaIndex (3, 4, 5), true, ((mkRat (207829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [39, 166, 179, 142, 180, 155, 182], ⟨areaIndex (4, 5, 7), true, ((mkRat (44759) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 9, false⟩, [39, 166, 179, 142, 162, 25, 164], ⟨areaIndex (5, 7, 9), true, ((mkRat (84949) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [39, 157, 9, 176, 153, 149, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (19651) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [175, 24, 169, 142, 153, 149, 186], ⟨areaIndex (4, 5, 9), true, ((mkRat (180739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [42, 183, 12, 179, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (96207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [42, 183, 12, 179, 42], ⟨areaIndex (0, 3, 5), false, ((mkRat (476751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [189, 33, 169, 9, 0, 166], ⟨areaIndex (1, 3, 6), true, ((mkRat (85967) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [189, 33, 169, 9, 153, 32, 187], ⟨areaIndex (4, 6, 9), true, ((mkRat (81081) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [45, 184, 167, 12, 42, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (471989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [97, 187, 14, 12, 39, 160, 172], ⟨areaIndex (1, 3, 5), false, ((mkRat (306827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [50, 35, 25, 149, 0, 7, 178], ⟨areaIndex (0, 3, 9), true, ((mkRat (580053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [50, 35, 25, 149, 3, 180], ⟨areaIndex (0, 7, 9), true, ((mkRat (357717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 2, 7, false⟩, [50, 35, 25, 149, 168, 181], ⟨areaIndex (2, 7, 9), true, ((mkRat (128391) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [55, 165, 37, 185, 21, 155, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (135639) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 161, 188], ⟨areaIndex (0, 1, 2), true, ((mkRat (37259) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [35, 153, 195], ⟨areaIndex (0, 4, 7), true, ((mkRat (810527) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [187, 12, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (366739) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [29, 18, 190], ⟨areaIndex (1, 2, 3), true, ((mkRat (178967) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 197, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (321639) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [173, 196, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (520411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [178, 1, 199, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (603827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [33, 0, 166, 9, 192], ⟨areaIndex (1, 3, 6), true, ((mkRat (173669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [30, 160, 182, 201, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (314677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [203, 1, 202, 177, 45], ⟨areaIndex (1, 2, 4), true, ((mkRat (56191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [182, 1, 202, 7, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (350623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 3⟩), [28, 188, 17, 179, 193], ⟨areaIndex (0, 2, 5), true, ((mkRat (186109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [35, 204, 25, 199, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (180011) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [203, 25, 35, 168, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (259401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 210, 35, 194, 97], ⟨areaIndex (3, 7, 9), true, ((mkRat (200401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [35, 174, 36, 25, 57], ⟨areaIndex (7, 8, 9), true, ((mkRat (52177) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [201, 12, 28, 1, 17, 7, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (187733) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [202, 14, 35, 188, 25, 12, 57], ⟨areaIndex (0, 5, 7), true, ((mkRat (264889) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [182, 198, 199, 201, 178, 207, 42], ⟨areaIndex (1, 2, 7), true, ((mkRat (129747) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [179, 18, 33, 198, 9, 17, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (70397) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [182, 188, 199, 214, 178, 21, 42], ⟨areaIndex (1, 5, 7), true, ((mkRat (224807) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [208, 209, 7, 17, 1, 28, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (229431) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 212, 202, 194, 204, 32, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (3487) 12500))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [201, 35, 30, 197, 216, 32, 49], ⟨areaIndex (2, 4, 9), true, ((mkRat (174723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [205, 9, 39], ⟨areaIndex (0, 1, 6), false, ((mkRat (249971) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [219, 209, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (25427) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [182, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (178367) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [33, 9, 217], ⟨areaIndex (0, 3, 5), true, ((mkRat (163397) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 200, 210], ⟨areaIndex (0, 4, 7), true, ((mkRat (819761) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 45, 200], ⟨areaIndex (0, 7, 9), false, ((mkRat (477173) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [221, 211, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (131781) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 212, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (386401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [38, 17, 209, 188, 7, 208, 206], ⟨areaIndex (3, 4, 5), true, ((mkRat (420359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [39, 214, 225, 188, 226, 202, 229], ⟨areaIndex (4, 5, 7), true, ((mkRat (451749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [222, 24, 217, 188, 200, 197, 191], ⟨areaIndex (4, 5, 9), true, ((mkRat (45933) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [42, 230, 12, 225, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (96339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [192, 33, 217, 9, 0, 214], ⟨areaIndex (1, 3, 6), true, ((mkRat (34747) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [192, 33, 217, 9, 200, 32, 232], ⟨areaIndex (4, 6, 9), true, ((mkRat (82407) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [45, 231, 215, 12, 42, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (233807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [97, 232, 14, 12, 39, 208, 220], ⟨areaIndex (1, 3, 5), false, ((mkRat (152777) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [50, 35, 25, 197, 0, 7, 224], ⟨areaIndex (0, 3, 9), true, ((mkRat (116713) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [50, 35, 25, 197, 204, 226], ⟨areaIndex (0, 7, 9), true, ((mkRat (90593) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 2, 7, false⟩, [50, 35, 25, 197, 216, 228], ⟨areaIndex (2, 7, 9), true, ((mkRat (133143) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 5, 7, false⟩, [50, 35, 25, 197, 218, 231], ⟨areaIndex (5, 7, 9), true, ((mkRat (21527) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [55, 213, 37, 241, 21, 202, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (67879) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 209, 233], ⟨areaIndex (0, 1, 2), true, ((mkRat (46931) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [35, 200, 239], ⟨areaIndex (0, 4, 7), true, ((mkRat (822111) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [232, 12, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (92433) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [29, 18, 234], ⟨areaIndex (1, 2, 3), true, ((mkRat (71947) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 242, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (160879) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [221, 240, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (534009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [224, 1, 244, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (612661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [30, 219, 28, 248, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (318627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [33, 0, 214, 9, 236], ⟨areaIndex (1, 3, 6), true, ((mkRat (548) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [248, 1, 247, 223, 45], ⟨areaIndex (1, 2, 4), true, ((mkRat (227651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [229, 1, 247, 7, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (351069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [35, 1, 247, 245, 45], ⟨areaIndex (1, 4, 9), true, ((mkRat (68103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 3⟩), [28, 233, 17, 225, 237], ⟨areaIndex (0, 2, 5), true, ((mkRat (187431) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [35, 249, 25, 244, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (365219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [248, 25, 35, 216, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (268039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 256, 35, 238, 97], ⟨areaIndex (3, 7, 9), true, ((mkRat (202257) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [246, 12, 28, 1, 17, 7, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (11747) 62500))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [247, 14, 35, 233, 25, 12, 57], ⟨areaIndex (0, 5, 7), true, ((mkRat (265019) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [229, 243, 244, 246, 224, 252, 42], ⟨areaIndex (1, 2, 7), true, ((mkRat (132439) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [225, 18, 33, 243, 9, 17, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (8847) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [229, 233, 244, 259, 224, 21, 42], ⟨areaIndex (1, 5, 7), true, ((mkRat (228249) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [253, 255, 7, 17, 1, 28, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (46029) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [229, 255, 244, 28, 224, 264, 42], ⟨areaIndex (2, 5, 7), true, ((mkRat (389577) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [246, 35, 30, 254, 261, 32, 49], ⟨areaIndex (2, 4, 9), true, ((mkRat (176989) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 35, 7, 25, 1, 258, 227], ⟨areaIndex (1, 3, 4), true, ((mkRat (88037) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [251, 9, 39], ⟨areaIndex (0, 1, 6), false, ((mkRat (498251) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [264, 255, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (31911) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [229, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (360067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [33, 9, 262], ⟨areaIndex (0, 3, 5), true, ((mkRat (5118) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 245, 256], ⟨areaIndex (0, 4, 7), true, ((mkRat (827951) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 45, 245], ⟨areaIndex (0, 7, 9), false, ((mkRat (23709) 50000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [35, 254, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (161103) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [266, 257, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (134507) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 258, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (388257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [38, 17, 255, 233, 7, 267, 250], ⟨areaIndex (3, 4, 5), true, ((mkRat (422991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [39, 259, 271, 233, 272, 274, 276], ⟨areaIndex (4, 5, 7), true, ((mkRat (454501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [268, 24, 262, 233, 245, 254, 235], ⟨areaIndex (4, 5, 9), true, ((mkRat (7413) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [42, 277, 12, 271, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (96411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [236, 33, 262, 9, 0, 259], ⟨areaIndex (1, 3, 6), true, ((mkRat (43851) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [236, 33, 262, 9, 245, 32, 279], ⟨areaIndex (4, 6, 9), true, ((mkRat (83199) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [45, 278, 260, 12, 42, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (5809) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [45, 35, 256, 245, 1, 274], ⟨areaIndex (1, 4, 9), true, ((mkRat (136383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [50, 35, 25, 284, 0, 7, 270], ⟨areaIndex (0, 3, 9), true, ((mkRat (585201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [50, 35, 25, 284, 249, 272], ⟨areaIndex (0, 7, 9), true, ((mkRat (183353) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 2, 7, false⟩, [50, 35, 25, 284, 261, 275], ⟨areaIndex (2, 7, 9), true, ((mkRat (271803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [53, 35, 258, 32, 259, 21, 263], ⟨areaIndex (1, 5, 9), true, ((mkRat (6909) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [53, 35, 258, 32, 28, 264, 265], ⟨areaIndex (2, 5, 9), true, ((mkRat (16939) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 255, 280], ⟨areaIndex (0, 1, 2), true, ((mkRat (188421) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [288, 280, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (327591) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [35, 245, 286], ⟨areaIndex (0, 4, 7), true, ((mkRat (414719) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [279, 12, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (14853) 40000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [29, 18, 281], ⟨areaIndex (1, 2, 3), true, ((mkRat (90351) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 284, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (322383) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [266, 287, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (16931) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [270, 1, 292, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (123627) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [30, 264, 28, 296, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (161407) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [33, 0, 259, 9, 283], ⟨areaIndex (1, 3, 6), true, ((mkRat (11031) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [296, 1, 295, 269, 45], ⟨areaIndex (1, 2, 4), true, ((mkRat (28683) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 9⟩), [264, 14, 289, 12, 101], ⟨areaIndex (0, 2, 5), true, ((mkRat (188269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [35, 297, 25, 292, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (184239) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [296, 25, 35, 261, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (272761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [35, 291, 25, 293, 273], ⟨areaIndex (1, 4, 9), true, ((mkRat (137077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 302, 35, 285, 97], ⟨areaIndex (3, 7, 9), true, ((mkRat (203301) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [294, 12, 28, 1, 17, 7, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (94077) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [295, 14, 35, 280, 25, 12, 57], ⟨areaIndex (0, 5, 7), true, ((mkRat (13269) 50000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [276, 290, 292, 294, 270, 300, 42], ⟨areaIndex (1, 2, 7), true, ((mkRat (134131) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [271, 18, 33, 290, 9, 17, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (28387) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [276, 280, 292, 306, 270, 21, 42], ⟨areaIndex (1, 5, 7), true, ((mkRat (230341) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [267, 301, 7, 17, 1, 28, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (115397) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [276, 301, 292, 28, 270, 311, 42], ⟨areaIndex (2, 5, 7), true, ((mkRat (7867) 20000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [294, 35, 30, 304, 308, 32, 49], ⟨areaIndex (2, 4, 9), true, ((mkRat (44649) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 35, 7, 25, 1, 305, 273], ⟨areaIndex (1, 3, 4), true, ((mkRat (14183) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [299, 9, 39], ⟨areaIndex (0, 1, 6), false, ((mkRat (99423) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [311, 301, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (512063) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [276, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (361923) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [33, 9, 309], ⟨areaIndex (0, 3, 5), true, ((mkRat (65587) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 293, 302], ⟨areaIndex (0, 4, 7), true, ((mkRat (832803) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 45, 293], ⟨areaIndex (0, 7, 9), false, ((mkRat (472587) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [35, 304, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (323077) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [313, 303, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (544357) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 305, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (389301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [38, 17, 301, 280, 7, 314, 298], ⟨areaIndex (3, 4, 5), true, ((mkRat (213) 500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [39, 306, 318, 280, 319, 321, 323], ⟨areaIndex (4, 5, 7), true, ((mkRat (45651) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [315, 24, 309, 280, 293, 304, 282], ⟨areaIndex (4, 5, 9), true, ((mkRat (93293) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [42, 324, 12, 318, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (96447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [283, 33, 309, 9, 0, 306], ⟨areaIndex (1, 3, 6), true, ((mkRat (176537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [283, 33, 309, 9, 293, 32, 326], ⟨areaIndex (4, 6, 9), true, ((mkRat (167427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [45, 325, 307, 12, 42, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (462607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [45, 35, 302, 293, 1, 321], ⟨areaIndex (1, 4, 9), true, ((mkRat (34319) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [50, 35, 25, 331, 0, 7, 317], ⟨areaIndex (0, 3, 9), true, ((mkRat (9158) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [50, 35, 25, 331, 297, 319], ⟨areaIndex (0, 7, 9), true, ((mkRat (184667) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 2, 7, false⟩, [50, 35, 25, 331, 308, 322], ⟨areaIndex (2, 7, 9), true, ((mkRat (275137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [53, 35, 305, 32, 306, 21, 310], ⟨areaIndex (1, 5, 9), true, ((mkRat (13863) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [53, 35, 305, 32, 28, 311, 312], ⟨areaIndex (2, 5, 9), true, ((mkRat (136079) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 301, 327], ⟨areaIndex (0, 1, 2), true, ((mkRat (94429) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [335, 327, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (328077) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [35, 293, 333], ⟨areaIndex (0, 4, 7), true, ((mkRat (833659) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [326, 12, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (186293) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [29, 18, 328], ⟨areaIndex (1, 2, 3), true, ((mkRat (362537) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 331, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (80819) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [313, 334, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (546733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [317, 1, 339, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (621283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [30, 311, 28, 343, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (162753) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [33, 0, 306, 9, 330], ⟨areaIndex (1, 3, 6), true, ((mkRat (177343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [343, 1, 342, 316, 45], ⟨areaIndex (1, 2, 4), true, ((mkRat (115477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 9⟩), [311, 14, 336, 12, 101], ⟨areaIndex (0, 2, 5), true, ((mkRat (188939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [35, 344, 25, 339, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (370353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [343, 25, 35, 308, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (275741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [35, 338, 25, 340, 320], ⟨areaIndex (1, 4, 9), true, ((mkRat (68941) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 349, 35, 332, 97], ⟨areaIndex (3, 7, 9), true, ((mkRat (40779) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [341, 12, 28, 1, 17, 7, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (47073) 250000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [342, 14, 35, 327, 25, 12, 57], ⟨areaIndex (0, 5, 7), true, ((mkRat (132931) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [323, 337, 339, 341, 317, 347, 42], ⟨areaIndex (1, 2, 7), true, ((mkRat (108151) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [318, 18, 33, 337, 9, 17, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (142159) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [323, 327, 339, 353, 317, 21, 42], ⟨areaIndex (1, 5, 7), true, ((mkRat (46311) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [314, 348, 7, 17, 1, 28, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (2317) 10000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [323, 348, 339, 28, 317, 358, 42], ⟨areaIndex (2, 5, 7), true, ((mkRat (395777) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [341, 35, 30, 351, 355, 32, 49], ⟨areaIndex (2, 4, 9), true, ((mkRat (8983) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 35, 7, 25, 1, 352, 320], ⟨areaIndex (1, 3, 4), true, ((mkRat (22243) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [346, 9, 39], ⟨areaIndex (0, 1, 6), false, ((mkRat (124067) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [358, 348, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (513639) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [323, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (362967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [33, 9, 356], ⟨areaIndex (0, 3, 5), true, ((mkRat (328159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 340, 349], ⟨areaIndex (0, 4, 7), true, ((mkRat (835939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 45, 340], ⟨areaIndex (0, 7, 9), false, ((mkRat (235663) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [35, 351, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (161941) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [360, 350, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (548401) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 352, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (77979) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [38, 17, 348, 327, 7, 361, 345], ⟨areaIndex (3, 4, 5), true, ((mkRat (427859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [39, 353, 365, 327, 366, 368, 370], ⟨areaIndex (4, 5, 7), true, ((mkRat (114489) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [362, 24, 356, 327, 340, 351, 329], ⟨areaIndex (4, 5, 9), true, ((mkRat (187607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [42, 371, 12, 365, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (24117) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [330, 33, 356, 9, 0, 353], ⟨areaIndex (1, 3, 6), true, ((mkRat (177371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [330, 33, 356, 9, 340, 32, 373], ⟨areaIndex (4, 6, 9), true, ((mkRat (6729) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [45, 372, 354, 12, 42, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (230543) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [45, 35, 349, 340, 1, 368], ⟨areaIndex (1, 4, 9), true, ((mkRat (138031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [50, 35, 25, 378, 0, 7, 364], ⟨areaIndex (0, 3, 9), true, ((mkRat (9166) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [50, 35, 25, 378, 344, 366], ⟨areaIndex (0, 7, 9), true, ((mkRat (185467) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 2, 7, false⟩, [50, 35, 25, 378, 355, 369], ⟨areaIndex (2, 7, 9), true, ((mkRat (277243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [53, 35, 352, 32, 353, 21, 357], ⟨areaIndex (1, 5, 9), true, ((mkRat (27779) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [53, 35, 352, 32, 28, 358, 359], ⟨areaIndex (2, 5, 9), true, ((mkRat (54637) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 348, 374], ⟨areaIndex (0, 1, 2), true, ((mkRat (378407) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [382, 374, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (328363) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [35, 340, 380], ⟨areaIndex (0, 4, 7), true, ((mkRat (20913) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [373, 12, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (373607) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [29, 18, 375], ⟨areaIndex (1, 2, 3), true, ((mkRat (363371) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 378, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (324031) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [360, 381, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (549903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [364, 1, 386, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (623397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [30, 358, 28, 390, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (163659) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [33, 0, 353, 9, 377], ⟨areaIndex (1, 3, 6), true, ((mkRat (44489) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [390, 1, 389, 363, 45], ⟨areaIndex (1, 2, 4), true, ((mkRat (116113) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 9⟩), [358, 14, 383, 12, 101], ⟨areaIndex (0, 2, 5), true, ((mkRat (37933) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [35, 391, 25, 386, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (18581) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [390, 25, 35, 355, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (2221) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [35, 385, 25, 387, 367], ⟨areaIndex (1, 4, 9), true, ((mkRat (138509) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 396, 35, 379, 97], ⟨areaIndex (3, 7, 9), true, ((mkRat (102137) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [388, 12, 28, 1, 17, 7, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (188393) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [389, 14, 35, 374, 25, 12, 57], ⟨areaIndex (0, 5, 7), true, ((mkRat (33283) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [370, 384, 386, 388, 364, 394, 42], ⟨areaIndex (1, 2, 7), true, ((mkRat (54373) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [365, 18, 33, 384, 9, 17, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (71161) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [370, 374, 386, 400, 364, 21, 42], ⟨areaIndex (1, 5, 7), true, ((mkRat (232353) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [361, 395, 7, 17, 1, 28, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (5809) 25000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [370, 395, 386, 28, 364, 405, 42], ⟨areaIndex (2, 5, 7), true, ((mkRat (397477) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [388, 35, 30, 398, 402, 32, 49], ⟨areaIndex (2, 4, 9), true, ((mkRat (90213) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 35, 7, 25, 1, 399, 367], ⟨areaIndex (1, 3, 4), true, ((mkRat (178457) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [393, 9, 39], ⟨areaIndex (0, 1, 6), false, ((mkRat (99131) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [370, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (363561) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [33, 9, 403], ⟨areaIndex (0, 3, 5), true, ((mkRat (164161) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 387, 396], ⟨areaIndex (0, 4, 7), true, ((mkRat (838227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 45, 387], ⟨areaIndex (0, 7, 9), false, ((mkRat (94061) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [35, 398, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (324509) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [407, 397, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (551051) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 399, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (195137) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [38, 17, 395, 374, 7, 408, 392], ⟨areaIndex (3, 4, 5), true, ((mkRat (26823) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [39, 400, 411, 374, 412, 414, 416], ⟨areaIndex (4, 5, 7), true, ((mkRat (459029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [409, 24, 403, 374, 387, 398, 376], ⟨areaIndex (4, 5, 9), true, ((mkRat (47101) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [42, 417, 12, 411, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (96483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [377, 33, 403, 9, 0, 400], ⟨areaIndex (1, 3, 6), true, ((mkRat (22247) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [377, 33, 403, 9, 387, 32, 419], ⟨areaIndex (4, 6, 9), true, ((mkRat (4221) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [45, 418, 401, 12, 42, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (459957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [45, 35, 396, 387, 1, 414], ⟨areaIndex (1, 4, 9), true, ((mkRat (69317) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [50, 35, 25, 424, 0, 7, 410], ⟨areaIndex (0, 3, 9), true, ((mkRat (146729) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [50, 35, 25, 424, 391, 412], ⟨areaIndex (0, 7, 9), true, ((mkRat (186027) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 2, 7, false⟩, [50, 35, 25, 424, 402, 415], ⟨areaIndex (2, 7, 9), true, ((mkRat (11147) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [53, 35, 399, 32, 400, 21, 404], ⟨areaIndex (1, 5, 9), true, ((mkRat (2173) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [53, 35, 399, 32, 28, 405, 406], ⟨areaIndex (2, 5, 9), true, ((mkRat (856) 3125))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 395, 420], ⟨areaIndex (0, 1, 2), true, ((mkRat (94787) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [428, 420, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (65711) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [35, 387, 426], ⟨areaIndex (0, 4, 7), true, ((mkRat (838661) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [419, 12, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (93601) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [29, 18, 421], ⟨areaIndex (1, 2, 3), true, ((mkRat (45497) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 424, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (162317) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [407, 427, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (552101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [410, 1, 432, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (624961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [30, 405, 28, 436, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (16429) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [33, 0, 400, 9, 423], ⟨areaIndex (1, 3, 6), true, ((mkRat (178413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 9⟩), [405, 14, 429, 12, 101], ⟨areaIndex (0, 2, 5), true, ((mkRat (190189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [35, 437, 25, 432, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (372563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [35, 431, 25, 433, 413], ⟨areaIndex (1, 4, 9), true, ((mkRat (27801) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 441, 35, 425, 97], ⟨areaIndex (3, 7, 9), true, ((mkRat (204537) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [434, 12, 28, 1, 17, 7, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (94233) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [435, 14, 35, 420, 25, 12, 57], ⟨areaIndex (0, 5, 7), true, ((mkRat (53317) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [411, 18, 33, 430, 9, 17, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (142483) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [416, 420, 432, 444, 410, 21, 42], ⟨areaIndex (1, 5, 7), true, ((mkRat (232923) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 443, 435, 425, 437, 32, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (2857) 10000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 35, 7, 25, 1, 443, 413], ⟨areaIndex (1, 3, 4), true, ((mkRat (357741) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [439, 9, 39], ⟨areaIndex (0, 1, 6), false, ((mkRat (247599) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [416, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (18197) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [33, 9, 446], ⟨areaIndex (0, 3, 5), true, ((mkRat (328483) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 433, 441], ⟨areaIndex (0, 4, 7), true, ((mkRat (839967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 45, 433], ⟨areaIndex (0, 7, 9), false, ((mkRat (117377) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [35, 442, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (65001) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 443, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (390537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [38, 17, 440, 420, 7, 449, 438], ⟨areaIndex (3, 4, 5), true, ((mkRat (107529) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [39, 444, 452, 420, 453, 455, 456], ⟨areaIndex (4, 5, 7), true, ((mkRat (114963) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [450, 24, 446, 420, 433, 442, 422], ⟨areaIndex (4, 5, 9), true, ((mkRat (94513) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [42, 457, 12, 452, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (96499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [423, 33, 446, 9, 0, 444], ⟨areaIndex (1, 3, 6), true, ((mkRat (44607) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [423, 33, 446, 9, 433, 32, 459], ⟨areaIndex (4, 6, 9), true, ((mkRat (169313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, true⟩, [45, 458, 445, 12, 42, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (114773) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [45, 35, 441, 433, 1, 455], ⟨areaIndex (1, 4, 9), true, ((mkRat (34777) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [97, 459, 14, 12, 39, 449, 448], ⟨areaIndex (1, 3, 5), false, ((mkRat (1513) 5000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [50, 35, 25, 464, 0, 7, 451], ⟨areaIndex (0, 3, 9), true, ((mkRat (293551) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [50, 35, 25, 464, 437, 453], ⟨areaIndex (0, 7, 9), true, ((mkRat (74579) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [53, 35, 443, 32, 444, 21, 447], ⟨areaIndex (1, 5, 9), true, ((mkRat (69599) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 440, 460], ⟨areaIndex (0, 1, 2), true, ((mkRat (47461) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [468, 460, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (328697) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [35, 433, 467], ⟨areaIndex (0, 4, 7), true, ((mkRat (840299) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [459, 12, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (187513) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [29, 18, 461], ⟨areaIndex (1, 2, 3), true, ((mkRat (91107) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [451, 1, 471, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (12523) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [33, 0, 444, 9, 463], ⟨areaIndex (1, 3, 6), true, ((mkRat (44691) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [35, 474, 25, 471, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (186641) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [35, 470, 25, 472, 454], ⟨areaIndex (1, 4, 9), true, ((mkRat (139393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 476, 35, 466, 97], ⟨areaIndex (3, 7, 9), true, ((mkRat (20473) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [465, 41, 473, 12, 28, 1, 7], ⟨areaIndex (1, 2, 5), false, ((mkRat (189043) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [452, 18, 33, 469, 9, 17, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (142607) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [475, 9, 39], ⟨areaIndex (0, 1, 6), false, ((mkRat (494847) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [35, 477, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (325393) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 478, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (39073) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [481, 24, 480, 460, 472, 477, 462], ⟨areaIndex (4, 5, 9), true, ((mkRat (189511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [97, 484, 14, 12, 97], ⟨areaIndex (0, 4, 5), false, ((mkRat (153749) 1000000))⟩⟩]⟩, .lift ⟨[.rectangle 2 3 false true,
    .rectangle 2 8 false false,
    .rectangle 1 5 true true,
    .rectangle 2 4 true true,
    .rectangle 3 9 true true,
    .rectangle 3 9 false false,
    .rectangle 3 5 true true,
    .rectangle 0 1 true false,
    .rectangle 0 3 true false,
    .rectangle 0 8 true true,
    .rectangle 0 4 true true,
    .rectangle 2 0 false true,
    .rectangle 0 5 true true,
    .physical ⟨.order, [(1, [0]), (-1, [1])]⟩ (some (2, true)),
    .physical ⟨.order, [(1, [0]), (-1, [1])]⟩ (some (5, false)),
    .identity [(1, [.coordinate 1, .coordinate 2]), (-1, [.coordinate 1, .coordinate 5]), (-1, [.coordinate 2, .coordinate 4]), (1, [.coordinate 5]), (-1, [.area (2, 3, 5) true])],
    .identity [(-1, []), (1, [.coordinate 2, .coordinate 3]), (-1, [.coordinate 2, .coordinate 8]), (-1, [.coordinate 3, .coordinate 9]), (1, [.coordinate 8]), (1, [.coordinate 9]), (-1, [.area (3, 4, 7) false])],
    .identity [(1, [.coordinate 0, .coordinate 1]), (-1, [.coordinate 0, .coordinate 4]), (-1, [.coordinate 1, .coordinate 5]), (-1, [.area (1, 2, 5) false])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.coordinate 0, .coordinate 8]), (-1, [.coordinate 3, .coordinate 9]), (1, [.coordinate 8]), (-1, [.area (1, 4, 7) false])],
    .identity [(-1, [.coordinate 3, .coordinate 5]), (1, [.coordinate 4]), (-1, [.area (0, 4, 5) false])]], [20, 20, 53, 32, 94, 26, 22, 27, 100, 100, 27, 32, 6, 32, 6, 32, 20, 27, 100, 22], [((mkRat (1689717152997) 62500000000), []), ((mkRat (-58721) 2000), [0]), ((mkRat (1439) 8000), [1]), ((mkRat (14757) 62500), [2]), ((mkRat (146057) 500000), [3]), ((mkRat (-37717) 62500), [4]), ((mkRat (-373) 1250), [5]), ((mkRat (2271271) 50000), [8]), ((mkRat (-85223) 250000), [9]), (-22, [59]), (-27, [139]), (-100, [161]), (-32, [249]), (-20, [361])], [12, 17, 28, 50, 51, 53, 479, 482, 483, 485]⟩⟩

def bittt_node_rmpppmmmmpppmpStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (302993) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295659) 1000000), (mkRat (907) 1000)), ((mkRat (7531) 62500), (mkRat (125693) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (340901) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmmmpppmpStage0Facts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmpppmmmmpppmpStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmpStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmpStage0Facts1 : List SFact := bittt_node_rmpppmmmmpppmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmpStage0Facts0
theorem bittt_node_rmpppmmmmpppmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts0 bittt_node_rmpppmmmmpppmpStage0SignData1 = some bittt_node_rmpppmmmmpppmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmpStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmpStage0Facts2 : List SFact := bittt_node_rmpppmmmmpppmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmpStage0Facts1
theorem bittt_node_rmpppmmmmpppmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts1 bittt_node_rmpppmmmmpppmpStage0SignData2 = some bittt_node_rmpppmmmmpppmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmpStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmpStage0Facts3 : List SFact := bittt_node_rmpppmmmmpppmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmpStage0Facts2
theorem bittt_node_rmpppmmmmpppmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts2 bittt_node_rmpppmmmmpppmpStage0SignData3 = some bittt_node_rmpppmmmmpppmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmpStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmpStage0Facts4 : List SFact := bittt_node_rmpppmmmmpppmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmpStage0Facts3
theorem bittt_node_rmpppmmmmpppmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts3 bittt_node_rmpppmmmmpppmpStage0SignData4 = some bittt_node_rmpppmmmmpppmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmpStage0.signs.drop 32).take 7
def bittt_node_rmpppmmmmpppmpStage0Facts5 : List SFact := bittt_node_rmpppmmmmpppmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmpStage0Facts4
theorem bittt_node_rmpppmmmmpppmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts4 bittt_node_rmpppmmmmpppmpStage0SignData5 = some bittt_node_rmpppmmmmpppmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts0 bittt_node_rmpppmmmmpppmpStage0.signs = some bittt_node_rmpppmmmmpppmpStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppmpStage0SignData1 ++ (bittt_node_rmpppmmmmpppmpStage0SignData2 ++ (bittt_node_rmpppmmmmpppmpStage0SignData3 ++ (bittt_node_rmpppmmmmpppmpStage0SignData4 ++ (bittt_node_rmpppmmmmpppmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts0 steps = some bittt_node_rmpppmmmmpppmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmpStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmpStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmpStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmpStage0Signs4_checked (bittt_node_rmpppmmmmpppmpStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppmpStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage0.area.seeds (56,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Seeds_checked : bittt_node_rmpppmmmmpppmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmpStage0Seeds0_checked, bittt_node_rmpppmmmmpppmpStage0Seeds1_checked, bittt_node_rmpppmmmmpppmpStage0Seeds2_checked, bittt_node_rmpppmmmmpppmpStage0Seeds3_checked, bittt_node_rmpppmmmmpppmpStage0Seeds4_checked, bittt_node_rmpppmmmmpppmpStage0Seeds5_checked, bittt_node_rmpppmmmmpppmpStage0Seeds6_checked, bittt_node_rmpppmmmmpppmpStage0Seeds7_checked]

def bittt_node_rmpppmmmmpppmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (302993) 1000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨17, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (387929837) 500000000))⟩,
    ⟨37, false, ((mkRat (101769149) 125000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨78, false, ((mkRat (839514031551) 1000000000000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨134, false, ((mkRat (124226149) 226750000))⟩,
    ⟨147, false, ((mkRat (96157317857) 226750000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨357, false, ((mkRat (8680937561) 12500000000))⟩,
    ⟨578, false, ((mkRat (593678986531) 1000000000000))⟩,
    ⟨345, false, ((mkRat (619351) 1000000))⟩,
    ⟨149, false, ((mkRat (59517) 250000))⟩,
    ⟨25, true, ((mkRat (93997) 1000000))⟩,
    ⟨134, true, ((mkRat (8091) 40000))⟩,
    ⟨345, true, ((mkRat (67187) 500000))⟩,
    ⟨137, true, ((mkRat (126121) 500000))⟩,
    ⟨136, true, ((mkRat (18867) 200000))⟩,
    ⟨346, true, ((mkRat (58281) 500000))⟩,
    ⟨134, true, ((mkRat (269817) 1000000))⟩,
    ⟨379, true, ((mkRat (116503) 1000000))⟩,
    ⟨135, true, ((mkRat (129833) 1000000))⟩,
    ⟨57, true, ((mkRat (181649) 1000000))⟩,
    ⟨157, true, ((mkRat (35809) 250000))⟩,
    ⟨245, true, ((mkRat (4039) 31250))⟩,
    ⟨79, true, ((mkRat (279847) 1000000))⟩,
    ⟨16, false, ((mkRat (162533) 200000))⟩,
    ⟨123, true, ((mkRat (56067) 200000))⟩,
    ⟨347, true, ((mkRat (302503) 1000000))⟩,
    ⟨457, true, ((mkRat (167533) 500000))⟩,
    ⟨459, true, ((mkRat (29287) 250000))⟩,
    ⟨579, true, ((mkRat (29861) 250000))⟩,
    ⟨345, true, ((mkRat (108333) 500000))⟩,
    ⟨35, false, ((mkRat (136337) 200000))⟩,
    ⟨136, true, ((mkRat (14049) 125000))⟩,
    ⟨469, true, ((mkRat (121669) 1000000))⟩,
    ⟨35, false, ((mkRat (157303) 250000))⟩,
    ⟨149, true, ((mkRat (28401) 250000))⟩,
    ⟨19, false, ((mkRat (162411) 250000))⟩,
    ⟨39, true, ((mkRat (98523) 200000))⟩,
    ⟨49, false, ((mkRat (6501) 12500))⟩,
    ⟨379, true, ((mkRat (60829) 500000))⟩,
    ⟨159, true, ((mkRat (13039) 125000))⟩,
    ⟨149, true, ((mkRat (15267) 125000))⟩,
    ⟨234, true, ((mkRat (95813) 500000))⟩,
    ⟨15, false, ((mkRat (113083) 250000))⟩,
    ⟨49, true, ((mkRat (75787) 250000))⟩,
    ⟨123, true, ((mkRat (37299) 125000))⟩,
    ⟨147, true, ((mkRat (38517) 125000))⟩,
    ⟨347, true, ((mkRat (153829) 500000))⟩,
    ⟨136, true, ((mkRat (24353) 200000))⟩,
    ⟨134, true, ((mkRat (74487) 250000))⟩,
    ⟨25, true, ((mkRat (25029) 250000))⟩,
    ⟨379, true, ((mkRat (13813) 100000))⟩,
    ⟨135, true, ((mkRat (32909) 250000))⟩,
    ⟨57, true, ((mkRat (193031) 1000000))⟩,
    ⟨245, true, ((mkRat (26743) 200000))⟩,
    ⟨79, true, ((mkRat (283519) 1000000))⟩,
    ⟨16, false, ((mkRat (157047) 200000))⟩,
    ⟨123, true, ((mkRat (61553) 200000))⟩,
    ⟨347, true, ((mkRat (32413) 100000))⟩,
    ⟨345, true, ((mkRat (65597) 250000))⟩,
    ⟨457, true, ((mkRat (360417) 1000000))⟩,
    ⟨579, true, ((mkRat (30569) 250000))⟩,
    ⟨459, true, ((mkRat (143217) 1000000))⟩,
    ⟨16, false, ((mkRat (771249) 1000000))⟩,
    ⟨346, true, ((mkRat (3253) 20000))⟩,
    ⟨467, true, ((mkRat (384161) 1000000))⟩,
    ⟨469, true, ((mkRat (65741) 500000))⟩,
    ⟨35, false, ((mkRat (150777) 250000))⟩,
    ⟨15, false, ((mkRat (426541) 1000000))⟩,
    ⟨149, true, ((mkRat (126701) 1000000))⟩,
    ⟨234, true, ((mkRat (210377) 1000000))⟩,
    ⟨46, false, ((mkRat (735701) 1000000))⟩,
    ⟨49, true, ((mkRat (329217) 1000000))⟩,
    ⟨147, true, ((mkRat (312701) 1000000))⟩,
    ⟨137, true, ((mkRat (310761) 1000000))⟩,
    ⟨136, true, ((mkRat (63657) 500000))⟩,
    ⟨134, true, ((mkRat (303513) 1000000))⟩,
    ⟨25, true, ((mkRat (6383) 62500))⟩,
    ⟨379, true, ((mkRat (69617) 500000))⟩,
    ⟨135, true, ((mkRat (33447) 250000))⟩,
    ⟨57, true, ((mkRat (97407) 500000))⟩,
    ⟨245, true, ((mkRat (134883) 1000000))⟩,
    ⟨167, true, ((mkRat (306131) 1000000))⟩,
    ⟨79, true, ((mkRat (141853) 500000))⟩,
    ⟨47, true, ((mkRat (705923) 1000000))⟩,
    ⟨123, true, ((mkRat (156657) 500000))⟩,
    ⟨347, true, ((mkRat (162617) 500000))⟩,
    ⟨345, true, ((mkRat (278263) 1000000))⟩,
    ⟨579, true, ((mkRat (122813) 1000000))⟩,
    ⟨457, true, ((mkRat (184367) 500000))⟩,
    ⟨459, true, ((mkRat (151697) 1000000))⟩,
    ⟨16, false, ((mkRat (757371) 1000000))⟩,
    ⟨346, true, ((mkRat (172137) 1000000))⟩,
    ⟨467, true, ((mkRat (97661) 250000))⟩,
    ⟨469, true, ((mkRat (34619) 250000))⟩,
    ⟨35, false, ((mkRat (37159) 62500))⟩,
    ⟨15, false, ((mkRat (103987) 250000))⟩,
    ⟨379, true, ((mkRat (34869) 250000))⟩,
    ⟨679, true, ((mkRat (76403) 500000))⟩,
    ⟨149, true, ((mkRat (15927) 125000))⟩,
    ⟨234, true, ((mkRat (21417) 100000))⟩,
    ⟨46, false, ((mkRat (363107) 500000))⟩,
    ⟨49, true, ((mkRat (337697) 1000000))⟩,
    ⟨147, true, ((mkRat (39177) 125000))⟩,
    ⟨347, true, ((mkRat (81369) 250000))⟩,
    ⟨137, true, ((mkRat (313269) 1000000))⟩,
    ⟨136, true, ((mkRat (32371) 250000))⟩,
    ⟨134, true, ((mkRat (60853) 200000))⟩,
    ⟨25, true, ((mkRat (51327) 500000))⟩,
    ⟨379, true, ((mkRat (140079) 1000000))⟩,
    ⟨135, true, ((mkRat (67907) 500000))⟩,
    ⟨57, true, ((mkRat (97547) 500000))⟩,
    ⟨245, true, ((mkRat (1689) 12500))⟩,
    ⟨167, true, ((mkRat (15537) 50000))⟩,
    ⟨79, true, ((mkRat (283849) 1000000))⟩,
    ⟨47, true, ((mkRat (357273) 500000))⟩,
    ⟨123, true, ((mkRat (78871) 250000))⟩,
    ⟨347, true, ((mkRat (326079) 1000000))⟩,
    ⟨345, true, ((mkRat (1759) 6250))⟩,
    ⟨457, true, ((mkRat (74431) 200000))⟩,
    ⟨459, true, ((mkRat (30919) 200000))⟩,
    ⟨579, true, ((mkRat (61889) 500000))⟩,
    ⟨16, false, ((mkRat (752219) 1000000))⟩,
    ⟨346, true, ((mkRat (87557) 500000))⟩,
    ⟨467, true, ((mkRat (394051) 1000000))⟩,
    ⟨469, true, ((mkRat (14091) 100000))⟩,
    ⟨35, false, ((mkRat (591021) 1000000))⟩,
    ⟨15, false, ((mkRat (51541) 125000))⟩,
    ⟨379, true, ((mkRat (35053) 250000))⟩,
    ⟨679, true, ((mkRat (154563) 1000000))⟩,
    ⟨149, true, ((mkRat (15941) 125000))⟩,
    ⟨234, true, ((mkRat (215653) 1000000))⟩,
    ⟨46, false, ((mkRat (723237) 1000000))⟩,
    ⟨49, true, ((mkRat (68119) 200000))⟩,
    ⟨147, true, ((mkRat (39191) 125000))⟩,
    ⟨347, true, ((mkRat (81553) 250000))⟩,
    ⟨137, true, ((mkRat (78499) 250000))⟩,
    ⟨136, true, ((mkRat (5223) 40000))⟩,
    ⟨134, true, ((mkRat (152217) 500000))⟩,
    ⟨25, true, ((mkRat (102761) 1000000))⟩,
    ⟨379, true, ((mkRat (351) 2500))⟩,
    ⟨135, true, ((mkRat (136513) 1000000))⟩,
    ⟨57, true, ((mkRat (195137) 1000000))⟩,
    ⟨245, true, ((mkRat (13517) 100000))⟩,
    ⟨167, true, ((mkRat (313141) 1000000))⟩,
    ⟨79, true, ((mkRat (4436) 15625))⟩,
    ⟨47, true, ((mkRat (717499) 1000000))⟩,
    ⟨347, true, ((mkRat (204) 625))⟩,
    ⟨345, true, ((mkRat (282659) 1000000))⟩,
    ⟨457, true, ((mkRat (93357) 250000))⟩,
    ⟨459, true, ((mkRat (38881) 250000))⟩,
    ⟨579, true, ((mkRat (124213) 1000000))⟩,
    ⟨16, false, ((mkRat (750173) 1000000))⟩,
    ⟨346, true, ((mkRat (3527) 20000))⟩,
    ⟨467, true, ((mkRat (395341) 1000000))⟩,
    ⟨469, true, ((mkRat (70899) 500000))⟩,
    ⟨35, false, ((mkRat (58971) 100000))⟩,
    ⟨15, false, ((mkRat (12849) 31250))⟩,
    ⟨45, false, ((mkRat (67889) 250000))⟩,
    ⟨379, true, ((mkRat (140441) 1000000))⟩,
    ⟨679, true, ((mkRat (155373) 1000000))⟩,
    ⟨149, true, ((mkRat (25509) 200000))⟩,
    ⟨46, false, ((mkRat (722001) 1000000))⟩,
    ⟨49, true, ((mkRat (85381) 250000))⟩,
    ⟨147, true, ((mkRat (62709) 200000))⟩,
    ⟨347, true, ((mkRat (326441) 1000000))⟩,
    ⟨137, true, ((mkRat (78551) 250000))⟩,
    ⟨136, true, ((mkRat (5239) 40000))⟩,
    ⟨134, true, ((mkRat (304471) 1000000))⟩,
    ⟨25, true, ((mkRat (1606) 15625))⟩,
    ⟨379, true, ((mkRat (8781) 62500))⟩,
    ⟨135, true, ((mkRat (68399) 500000))⟩,
    ⟨57, true, ((mkRat (24393) 125000))⟩,
    ⟨245, true, ((mkRat (135181) 1000000))⟩,
    ⟨79, true, ((mkRat (3549) 12500))⟩,
    ⟨47, true, ((mkRat (179611) 250000))⟩,
    ⟨347, true, ((mkRat (10203) 31250))⟩,
    ⟨457, true, ((mkRat (373881) 1000000))⟩,
    ⟨459, true, ((mkRat (155839) 1000000))⟩,
    ⟨579, true, ((mkRat (124401) 1000000))⟩,
    ⟨16, false, ((mkRat (374717) 500000))⟩,
    ⟨46, false, ((mkRat (90187) 125000))⟩,
    ⟨467, true, ((mkRat (19789) 50000))⟩,
    ⟨469, true, ((mkRat (142103) 1000000))⟩,
    ⟨35, false, ((mkRat (147311) 250000))⟩,
    ⟨15, false, ((mkRat (205387) 500000))⟩,
    ⟨45, false, ((mkRat (271241) 1000000))⟩,
    ⟨379, true, ((mkRat (35127) 250000))⟩,
    ⟨149, true, ((mkRat (31887) 250000))⟩,
    ⟨49, true, ((mkRat (341839) 1000000))⟩,
    ⟨147, true, ((mkRat (78387) 250000))⟩,
    ⟨347, true, ((mkRat (81627) 250000))⟩,
    ⟨137, true, ((mkRat (157131) 500000))⟩,
    ⟨136, true, ((mkRat (32781) 250000))⟩,
    ⟨134, true, ((mkRat (1903) 6250))⟩,
    ⟨25, true, ((mkRat (102789) 1000000))⟩,
    ⟨379, true, ((mkRat (140523) 1000000))⟩,
    ⟨135, true, ((mkRat (136913) 1000000))⟩,
    ⟨57, true, ((mkRat (39029) 200000))⟩,
    ⟨245, true, ((mkRat (135183) 1000000))⟩,
    ⟨79, true, ((mkRat (11357) 40000))⟩,
    ⟨189, true, ((mkRat (102393) 1000000))⟩,
    ⟨24, true, ((mkRat (82743) 250000))⟩,
    ⟨47, true, ((mkRat (179691) 250000))⟩,
    ⟨178, true, ((mkRat (288393) 1000000))⟩,
    ⟨347, true, ((mkRat (326523) 1000000))⟩,
    ⟨457, true, ((mkRat (374037) 1000000))⟩,
    ⟨459, true, ((mkRat (77973) 500000))⟩,
    ⟨16, false, ((mkRat (374587) 500000))⟩,
    ⟨46, false, ((mkRat (721233) 1000000))⟩,
    ⟨467, true, ((mkRat (395929) 1000000))⟩,
    ⟨469, true, ((mkRat (2222) 15625))⟩,
    ⟨35, false, ((mkRat (589083) 1000000))⟩,
    ⟨15, false, ((mkRat (410641) 1000000))⟩,
    ⟨45, false, ((mkRat (135567) 500000))⟩,
    ⟨379, true, ((mkRat (140527) 1000000))⟩,
    ⟨49, true, ((mkRat (170973) 500000))⟩,
    ⟨347, true, ((mkRat (326527) 1000000))⟩,
    ⟨137, true, ((mkRat (314277) 1000000))⟩,
    ⟨136, true, ((mkRat (65589) 500000))⟩,
    ⟨134, true, ((mkRat (152241) 500000))⟩,
    ⟨379, true, ((mkRat (140531) 1000000))⟩,
    ⟨135, true, ((mkRat (13697) 100000))⟩,
    ⟨167, true, ((mkRat (15723) 50000))⟩,
    ⟨79, true, ((mkRat (141963) 500000))⟩,
    ⟨47, true, ((mkRat (89859) 125000))⟩,
    ⟨347, true, ((mkRat (326531) 1000000))⟩,
    ⟨457, true, ((mkRat (37409) 100000))⟩,
    ⟨459, true, ((mkRat (77991) 500000))⟩,
    ⟨16, false, ((mkRat (187271) 250000))⟩,
    ⟨46, false, ((mkRat (360571) 500000))⟩,
    ⟨467, true, ((mkRat (395979) 1000000))⟩,
    ⟨469, true, ((mkRat (35561) 250000))⟩,
    ⟨35, false, ((mkRat (147257) 250000))⟩,
    ⟨15, false, ((mkRat (102649) 250000))⟩,
    ⟨379, true, ((mkRat (35133) 250000))⟩,
    ⟨679, true, ((mkRat (77901) 500000))⟩,
    ⟨49, true, ((mkRat (170991) 500000))⟩,
    ⟨347, true, ((mkRat (81633) 250000))⟩,
    ⟨137, true, ((mkRat (314281) 1000000))⟩,
    ⟨136, true, ((mkRat (131199) 1000000))⟩,
    ⟨379, true, ((mkRat (140533) 1000000))⟩,
    ⟨135, true, ((mkRat (13699) 100000))⟩,
    ⟨157, true, ((mkRat (156143) 1000000))⟩,
    ⟨79, true, ((mkRat (283927) 1000000))⟩,
    ⟨47, true, ((mkRat (718909) 1000000))⟩,
    ⟨347, true, ((mkRat (326533) 1000000))⟩,
    ⟨457, true, ((mkRat (93527) 250000))⟩,
    ⟨459, true, ((mkRat (77997) 500000))⟩,
    ⟨579, true, ((mkRat (249) 2000))⟩,
    ⟨16, false, ((mkRat (374527) 500000))⟩,
    ⟨467, true, ((mkRat (79199) 200000))⟩,
    ⟨469, true, ((mkRat (142257) 1000000))⟩,
    ⟨159, true, ((mkRat (106919) 1000000))⟩,
    ⟨19, true, ((mkRat (292919) 1000000))⟩,
    ⟨49, true, ((mkRat (170997) 500000))⟩,
    ⟨578, true, ((mkRat (621) 2000))⟩,
    ⟨167, true, ((mkRat (157253) 500000))⟩,
    ⟨47, true, ((mkRat (718921) 1000000))⟩,
    ⟨457, true, ((mkRat (187057) 500000))⟩,
    ⟨459, true, ((mkRat (155999) 1000000))⟩,
    ⟨35, false, ((mkRat (147251) 250000))⟩,
    ⟨57, false, ((mkRat (49563) 100000))⟩,
    ⟨15, false, ((mkRat (205287) 500000))⟩,
    ⟨45, false, ((mkRat (271081) 1000000))⟩]
theorem bittt_node_rmpppmmmmpppmpStage0Records_eq : bittt_node_rmpppmmmmpppmpStage0Records = bittt_node_rmpppmmmmpppmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmpStage0Area0_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area1_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area2_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area3_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area4_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area5_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area6_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area7_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area8_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area9_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area10_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area11_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area12_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area13_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area14_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area15_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area16_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area17_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area18_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area19_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area20_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area21_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records (252,4) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Area_checked :
    bittt_node_rmpppmmmmpppmpStage0.area.check .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 4)] bittt_node_rmpppmmmmpppmpStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmpStage0Area0_checked, bittt_node_rmpppmmmmpppmpStage0Area1_checked, bittt_node_rmpppmmmmpppmpStage0Area2_checked, bittt_node_rmpppmmmmpppmpStage0Area3_checked, bittt_node_rmpppmmmmpppmpStage0Area4_checked, bittt_node_rmpppmmmmpppmpStage0Area5_checked, bittt_node_rmpppmmmmpppmpStage0Area6_checked, bittt_node_rmpppmmmmpppmpStage0Area7_checked, bittt_node_rmpppmmmmpppmpStage0Area8_checked, bittt_node_rmpppmmmmpppmpStage0Area9_checked, bittt_node_rmpppmmmmpppmpStage0Area10_checked, bittt_node_rmpppmmmmpppmpStage0Area11_checked, bittt_node_rmpppmmmmpppmpStage0Area12_checked, bittt_node_rmpppmmmmpppmpStage0Area13_checked, bittt_node_rmpppmmmmpppmpStage0Area14_checked, bittt_node_rmpppmmmmpppmpStage0Area15_checked, bittt_node_rmpppmmmmpppmpStage0Area16_checked, bittt_node_rmpppmmmmpppmpStage0Area17_checked, bittt_node_rmpppmmmmpppmpStage0Area18_checked, bittt_node_rmpppmmmmpppmpStage0Area19_checked, bittt_node_rmpppmmmmpppmpStage0Area20_checked, bittt_node_rmpppmmmmpppmpStage0Area21_checked]

theorem bittt_node_rmpppmmmmpppmpStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Factors4_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage0.coordinate.factors (32,1)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Factors_checked : bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmpStage0Factors0_checked, bittt_node_rmpppmmmmpppmpStage0Factors1_checked, bittt_node_rmpppmmmmpppmpStage0Factors2_checked, bittt_node_rmpppmmmmpppmpStage0Factors3_checked, bittt_node_rmpppmmmmpppmpStage0Factors4_checked]

def bittt_node_rmpppmmmmpppmpStage0CutData1 : List Cut := (bittt_node_rmpppmmmmpppmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmpStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (82743) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295659) 1000000), (mkRat (907) 1000)), ((mkRat (7531) 62500), (mkRat (125693) 200000)), ((mkRat (756177) 1000000), 1), ((mkRat (226507) 500000), (mkRat (737951) 1000000)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (74327) 100000), 1), ((mkRat (340901) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmpppmpStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0CutData1 = some bittt_node_rmpppmmmmpppmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0CutData2 : List Cut := (bittt_node_rmpppmmmmpppmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppmpStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (421827) 500000)), ((mkRat (175451) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (136459) 250000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295659) 1000000), (mkRat (907) 1000)), ((mkRat (7531) 62500), (mkRat (125693) 200000)), ((mkRat (756177) 1000000), 1), ((mkRat (226507) 500000), (mkRat (168811) 250000)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (74327) 100000), 1), ((mkRat (340901) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmpppmpStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0CutBox1 bittt_node_rmpppmmmmpppmpStage0CutData2 = some bittt_node_rmpppmmmmpppmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0CutData3 : List Cut := (bittt_node_rmpppmmmmpppmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppmpStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (421827) 500000)), ((mkRat (175451) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (136459) 250000)), ((mkRat (145079) 500000), (mkRat (649431) 1000000)), ((mkRat (20669) 62500), (mkRat (907) 1000)), ((mkRat (7531) 62500), (mkRat (125693) 200000)), ((mkRat (756177) 1000000), 1), ((mkRat (226507) 500000), (mkRat (168811) 250000)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (74327) 100000), 1), ((mkRat (173601) 500000), (mkRat (189659) 250000)), ((mkRat (436899) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmpppmpStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0CutBox2 bittt_node_rmpppmmmmpppmpStage0CutData3 = some bittt_node_rmpppmmmmpppmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0CutData4 : List Cut := (bittt_node_rmpppmmmmpppmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppmpStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (421827) 500000)), ((mkRat (175451) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (266213) 500000)), ((mkRat (145079) 500000), (mkRat (649431) 1000000)), ((mkRat (20669) 62500), (mkRat (907) 1000)), ((mkRat (24751) 200000), (mkRat (125693) 200000)), ((mkRat (756177) 1000000), 1), ((mkRat (226507) 500000), (mkRat (168811) 250000)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (74327) 100000), 1), ((mkRat (395443) 1000000), (mkRat (189659) 250000)), ((mkRat (57473) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmpppmpStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0CutBox3 bittt_node_rmpppmmmmpppmpStage0CutData4 = some bittt_node_rmpppmmmmpppmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0CutData5 : List Cut := (bittt_node_rmpppmmmmpppmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppmpStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (421827) 500000)), ((mkRat (175451) 500000), (mkRat (421827) 500000)), ((mkRat (93) 1000), (mkRat (367637) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (266213) 500000)), ((mkRat (145079) 500000), (mkRat (316239) 500000)), ((mkRat (20669) 62500), (mkRat (907) 1000)), ((mkRat (24751) 200000), (mkRat (94691) 200000)), ((mkRat (756177) 1000000), 1), ((mkRat (226507) 500000), (mkRat (168811) 250000)), ((mkRat (408603) 1000000), (mkRat (441077) 500000)), ((mkRat (74327) 100000), 1), ((mkRat (395443) 1000000), (mkRat (189659) 250000)), ((mkRat (57473) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmpppmpStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0CutBox4 bittt_node_rmpppmmmmpppmpStage0CutData5 = some bittt_node_rmpppmmmmpppmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0CutData6 : List Cut := (bittt_node_rmpppmmmmpppmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmpppmpStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (421827) 500000)), ((mkRat (175451) 500000), (mkRat (421827) 500000)), ((mkRat (55117) 500000), (mkRat (367637) 1000000)), ((mkRat (55117) 500000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (432491) 1000000)), ((mkRat (145079) 500000), (mkRat (316239) 500000)), ((mkRat (20669) 62500), (mkRat (907) 1000)), ((mkRat (24751) 200000), (mkRat (94691) 200000)), ((mkRat (761051) 1000000), 1), ((mkRat (226507) 500000), (mkRat (168811) 250000)), ((mkRat (408603) 1000000), (mkRat (420137) 500000)), ((mkRat (74327) 100000), 1), ((mkRat (395443) 1000000), (mkRat (189659) 250000)), ((mkRat (57473) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmpppmpStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0CutBox5 bittt_node_rmpppmmmmpppmpStage0CutData6 = some bittt_node_rmpppmmmmpppmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0CutData7 : List Cut := (bittt_node_rmpppmmmmpppmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmpppmpStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (421827) 500000)), ((mkRat (175451) 500000), (mkRat (421827) 500000)), ((mkRat (55117) 500000), (mkRat (308257) 1000000)), ((mkRat (55117) 500000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (432491) 1000000)), ((mkRat (145079) 500000), (mkRat (316239) 500000)), ((mkRat (20669) 62500), (mkRat (907) 1000)), ((mkRat (24751) 200000), (mkRat (94691) 200000)), ((mkRat (801977) 1000000), 1), ((mkRat (477221) 1000000), (mkRat (168811) 250000)), ((mkRat (423799) 1000000), (mkRat (417701) 500000)), ((mkRat (74327) 100000), 1), ((mkRat (395443) 1000000), (mkRat (189659) 250000)), ((mkRat (57473) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmpppmpStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0CutBox6 bittt_node_rmpppmmmmpppmpStage0CutData7 = some bittt_node_rmpppmmmmpppmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0CutData8 : List Cut := (bittt_node_rmpppmmmmpppmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmpppmpStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (827353) 1000000)), ((mkRat (35791) 100000), (mkRat (421827) 500000)), ((mkRat (55117) 500000), (mkRat (308257) 1000000)), ((mkRat (55117) 500000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (432491) 1000000)), ((mkRat (320293) 1000000), (mkRat (119891) 200000)), ((mkRat (20669) 62500), (mkRat (907) 1000)), ((mkRat (24751) 200000), (mkRat (94691) 200000)), ((mkRat (801977) 1000000), 1), ((mkRat (477221) 1000000), (mkRat (168811) 250000)), ((mkRat (423799) 1000000), (mkRat (417701) 500000)), ((mkRat (160259) 200000), 1), ((mkRat (395443) 1000000), (mkRat (189659) 250000)), ((mkRat (57473) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmpppmpStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0CutBox7 bittt_node_rmpppmmmmpppmpStage0CutData8 = some bittt_node_rmpppmmmmpppmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0CutData9 : List Cut := (bittt_node_rmpppmmmmpppmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmpppmpStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (827353) 1000000)), ((mkRat (35791) 100000), (mkRat (421827) 500000)), ((mkRat (55117) 500000), (mkRat (308257) 1000000)), ((mkRat (55117) 500000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (432491) 1000000)), ((mkRat (320293) 1000000), (mkRat (119891) 200000)), ((mkRat (16861) 50000), (mkRat (846141) 1000000)), ((mkRat (24751) 200000), (mkRat (94691) 200000)), ((mkRat (801977) 1000000), 1), ((mkRat (477221) 1000000), (mkRat (168811) 250000)), ((mkRat (423799) 1000000), (mkRat (417701) 500000)), ((mkRat (160259) 200000), 1), ((mkRat (395443) 1000000), (mkRat (375637) 500000)), ((mkRat (57473) 100000), (mkRat (850477) 1000000))]
theorem bittt_node_rmpppmmmmpppmpStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0CutBox8 bittt_node_rmpppmmmmpppmpStage0CutData9 = some bittt_node_rmpppmmmmpppmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0CutData10 : List Cut := (bittt_node_rmpppmmmmpppmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmpppmpStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (827353) 1000000)), ((mkRat (35791) 100000), (mkRat (421827) 500000)), ((mkRat (55117) 500000), (mkRat (308257) 1000000)), ((mkRat (55117) 500000), (mkRat (91249) 226750)), ((mkRat (128307) 1000000), (mkRat (432491) 1000000)), ((mkRat (320293) 1000000), (mkRat (119891) 200000)), ((mkRat (16861) 50000), (mkRat (846141) 1000000)), ((mkRat (130173) 1000000), (mkRat (461553) 1000000)), ((mkRat (801977) 1000000), 1), ((mkRat (477221) 1000000), (mkRat (168811) 250000)), ((mkRat (423799) 1000000), (mkRat (417701) 500000)), ((mkRat (160259) 200000), 1), ((mkRat (408893) 1000000), (mkRat (375637) 500000)), ((mkRat (606889) 1000000), (mkRat (850477) 1000000))]
theorem bittt_node_rmpppmmmmpppmpStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0CutBox9 bittt_node_rmpppmmmmpppmpStage0CutData10 = some bittt_node_rmpppmmmmpppmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0CutData11 : List Cut := (bittt_node_rmpppmmmmpppmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmpppmpStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (827353) 1000000)), ((mkRat (35791) 100000), (mkRat (827353) 1000000)), ((mkRat (56203) 500000), (mkRat (308257) 1000000)), ((mkRat (56203) 500000), (mkRat (390847) 1000000)), ((mkRat (128307) 1000000), (mkRat (432491) 1000000)), ((mkRat (320293) 1000000), (mkRat (119891) 200000)), ((mkRat (16861) 50000), (mkRat (846141) 1000000)), ((mkRat (130173) 1000000), (mkRat (461553) 1000000)), ((mkRat (801977) 1000000), 1), ((mkRat (477221) 1000000), (mkRat (168811) 250000)), ((mkRat (87763) 200000), (mkRat (417701) 500000)), ((mkRat (160259) 200000), 1), ((mkRat (408893) 1000000), (mkRat (375637) 500000)), ((mkRat (606889) 1000000), (mkRat (850477) 1000000))]
theorem bittt_node_rmpppmmmmpppmpStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0CutBox10 bittt_node_rmpppmmmmpppmpStage0CutData11 = some bittt_node_rmpppmmmmpppmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0CutData12 : List Cut := (bittt_node_rmpppmmmmpppmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmpppmpStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (827353) 1000000)), ((mkRat (35791) 100000), (mkRat (827353) 1000000)), ((mkRat (56203) 500000), (mkRat (307359) 1000000)), ((mkRat (56203) 500000), (mkRat (390847) 1000000)), ((mkRat (128307) 1000000), (mkRat (432491) 1000000)), ((mkRat (320293) 1000000), (mkRat (119891) 200000)), ((mkRat (16861) 50000), (mkRat (846141) 1000000)), ((mkRat (130173) 1000000), (mkRat (461553) 1000000)), ((mkRat (805047) 1000000), 1), ((mkRat (480291) 1000000), (mkRat (168811) 250000)), ((mkRat (87763) 200000), (mkRat (417383) 500000)), ((mkRat (160799) 200000), 1), ((mkRat (408893) 1000000), (mkRat (375637) 500000)), ((mkRat (606889) 1000000), (mkRat (850477) 1000000))]
theorem bittt_node_rmpppmmmmpppmpStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0CutBox11 bittt_node_rmpppmmmmpppmpStage0CutData12 = some bittt_node_rmpppmmmmpppmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0CutData13 : List Cut := (bittt_node_rmpppmmmmpppmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmpppmpStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (81873) 100000)), ((mkRat (397339) 1000000), (mkRat (827353) 1000000)), ((mkRat (56203) 500000), (mkRat (307359) 1000000)), ((mkRat (56203) 500000), (mkRat (390847) 1000000)), ((mkRat (128307) 1000000), (mkRat (390097) 1000000)), ((mkRat (320293) 1000000), (mkRat (289677) 500000)), ((mkRat (16861) 50000), (mkRat (846141) 1000000)), ((mkRat (130173) 1000000), (mkRat (461553) 1000000)), ((mkRat (805047) 1000000), 1), ((mkRat (480291) 1000000), (mkRat (674689) 1000000)), ((mkRat (87763) 200000), (mkRat (417383) 500000)), ((mkRat (160799) 200000), 1), ((mkRat (408893) 1000000), (mkRat (375637) 500000)), ((mkRat (606889) 1000000), (mkRat (850477) 1000000))]
theorem bittt_node_rmpppmmmmpppmpStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0CutBox12 bittt_node_rmpppmmmmpppmpStage0CutData13 = some bittt_node_rmpppmmmmpppmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0CutData14 : List Cut := (bittt_node_rmpppmmmmpppmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmpppmpStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (81873) 100000)), ((mkRat (397339) 1000000), (mkRat (827353) 1000000)), ((mkRat (56203) 500000), (mkRat (307359) 1000000)), ((mkRat (56203) 500000), (mkRat (390847) 1000000)), ((mkRat (128307) 1000000), (mkRat (390097) 1000000)), ((mkRat (325739) 1000000), (mkRat (289677) 500000)), ((mkRat (340771) 1000000), (mkRat (42043) 50000)), ((mkRat (130173) 1000000), (mkRat (461553) 1000000)), ((mkRat (805047) 1000000), 1), ((mkRat (480291) 1000000), (mkRat (674689) 1000000)), ((mkRat (87763) 200000), (mkRat (417383) 500000)), ((mkRat (160799) 200000), 1), ((mkRat (408893) 1000000), (mkRat (187517) 250000)), ((mkRat (606889) 1000000), (mkRat (209423) 250000))]
theorem bittt_node_rmpppmmmmpppmpStage0Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0CutBox13 bittt_node_rmpppmmmmpppmpStage0CutData14 = some bittt_node_rmpppmmmmpppmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0CutData15 : List Cut := (bittt_node_rmpppmmmmpppmpStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmmmpppmpStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (81873) 100000)), ((mkRat (397339) 1000000), (mkRat (827353) 1000000)), ((mkRat (56203) 500000), (mkRat (307359) 1000000)), ((mkRat (56203) 500000), (mkRat (390847) 1000000)), ((mkRat (25923) 200000), (mkRat (390097) 1000000)), ((mkRat (325739) 1000000), (mkRat (289677) 500000)), ((mkRat (340771) 1000000), (mkRat (42043) 50000)), ((mkRat (16413) 125000), (mkRat (22757) 50000)), ((mkRat (805047) 1000000), 1), ((mkRat (480291) 1000000), (mkRat (674689) 1000000)), ((mkRat (87763) 200000), (mkRat (417383) 500000)), ((mkRat (160799) 200000), 1), ((mkRat (410607) 1000000), (mkRat (187517) 250000)), ((mkRat (610407) 1000000), (mkRat (209423) 250000))]
theorem bittt_node_rmpppmmmmpppmpStage0Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0CutBox14 bittt_node_rmpppmmmmpppmpStage0CutData15 = some bittt_node_rmpppmmmmpppmpStage0CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage0CutData16 : List Cut := (bittt_node_rmpppmmmmpppmpStage0.coordinate.updates.drop 75).take 4
def bittt_node_rmpppmmmmpppmpStage0CutBox16 : Box := [((mkRat (347) 500), (mkRat (81873) 100000)), ((mkRat (397339) 1000000), (mkRat (81873) 100000)), ((mkRat (56203) 500000), (mkRat (307359) 1000000)), ((mkRat (56203) 500000), (mkRat (97339) 250000)), ((mkRat (25923) 200000), (mkRat (390097) 1000000)), ((mkRat (325739) 1000000), (mkRat (289677) 500000)), ((mkRat (340771) 1000000), (mkRat (42043) 50000)), ((mkRat (16413) 125000), (mkRat (22757) 50000)), ((mkRat (805047) 1000000), 1), ((mkRat (480291) 1000000), (mkRat (674689) 1000000)), ((mkRat (221631) 500000), (mkRat (834603) 1000000)), ((mkRat (160799) 200000), 1), ((mkRat (410607) 1000000), (mkRat (187517) 250000)), ((mkRat (610407) 1000000), (mkRat (209423) 250000))]
theorem bittt_node_rmpppmmmmpppmpStage0Cut16_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0CutBox15 bittt_node_rmpppmmmmpppmpStage0CutData16 = some bittt_node_rmpppmmmmpppmpStage0CutBox16 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0.coordinate.updates = some bittt_node_rmpppmmmmpppmpStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmpStage0CutData1 ++ (bittt_node_rmpppmmmmpppmpStage0CutData2 ++ (bittt_node_rmpppmmmmpppmpStage0CutData3 ++ (bittt_node_rmpppmmmmpppmpStage0CutData4 ++ (bittt_node_rmpppmmmmpppmpStage0CutData5 ++ (bittt_node_rmpppmmmmpppmpStage0CutData6 ++ (bittt_node_rmpppmmmmpppmpStage0CutData7 ++ (bittt_node_rmpppmmmmpppmpStage0CutData8 ++ (bittt_node_rmpppmmmmpppmpStage0CutData9 ++ (bittt_node_rmpppmmmmpppmpStage0CutData10 ++ (bittt_node_rmpppmmmmpppmpStage0CutData11 ++ (bittt_node_rmpppmmmmpppmpStage0CutData12 ++ (bittt_node_rmpppmmmmpppmpStage0CutData13 ++ (bittt_node_rmpppmmmmpppmpStage0CutData14 ++ (bittt_node_rmpppmmmmpppmpStage0CutData15 ++ (bittt_node_rmpppmmmmpppmpStage0CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmpStage0CutBox16 = bittt_node_rmpppmmmmpppmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0Input updates = some bittt_node_rmpppmmmmpppmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage0Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage0Cut15_checked (bittt_node_rmpppmmmmpppmpStage0Cut16_checked)))))))))))))))))

theorem bittt_node_rmpppmmmmpppmpStage0Coordinate_checked :
    bittt_node_rmpppmmmmpppmpStage0.coordinate.check .bittt bittt_node_rmpppmmmmpppmpStage0Input bittt_node_rmpppmmmmpppmpStage0Facts5 bittt_node_rmpppmmmmpppmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmpStage0Factors_checked bittt_node_rmpppmmmmpppmpStage0Cuts_checked

theorem bittt_node_rmpppmmmmpppmpStage0_checked : bittt_node_rmpppmmmmpppmpStage0.check .bittt bittt_node_rmpppmmmmpppmpStage0Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmpStage0Signs_checked bittt_node_rmpppmmmmpppmpStage0Area_checked (bittt_node_rmpppmmmmpppmpStage0Records_eq ▸ bittt_node_rmpppmmmmpppmpStage0Coordinate_checked)

def bittt_node_rmpppmmmmpppmpStage1Input : Box := [((mkRat (347) 500), (mkRat (81873) 100000)), ((mkRat (397339) 1000000), (mkRat (81873) 100000)), ((mkRat (56203) 500000), (mkRat (307359) 1000000)), ((mkRat (56203) 500000), (mkRat (97339) 250000)), ((mkRat (25923) 200000), (mkRat (390097) 1000000)), ((mkRat (325739) 1000000), (mkRat (289677) 500000)), ((mkRat (340771) 1000000), (mkRat (42043) 50000)), ((mkRat (16413) 125000), (mkRat (22757) 50000)), ((mkRat (805047) 1000000), 1), ((mkRat (480291) 1000000), (mkRat (674689) 1000000)), ((mkRat (221631) 500000), (mkRat (834603) 1000000)), ((mkRat (160799) 200000), 1), ((mkRat (410607) 1000000), (mkRat (187517) 250000)), ((mkRat (610407) 1000000), (mkRat (209423) 250000))]

def bittt_node_rmpppmmmmpppmpStage1Facts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmpppmmmmpppmpStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmpStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmpStage1Facts1 : List SFact := bittt_node_rmpppmmmmpppmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmpStage1Facts0
theorem bittt_node_rmpppmmmmpppmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts0 bittt_node_rmpppmmmmpppmpStage1SignData1 = some bittt_node_rmpppmmmmpppmpStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmpStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmpStage1Facts2 : List SFact := bittt_node_rmpppmmmmpppmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmpStage1Facts1
theorem bittt_node_rmpppmmmmpppmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts1 bittt_node_rmpppmmmmpppmpStage1SignData2 = some bittt_node_rmpppmmmmpppmpStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmpStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmpStage1Facts3 : List SFact := bittt_node_rmpppmmmmpppmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmpStage1Facts2
theorem bittt_node_rmpppmmmmpppmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts2 bittt_node_rmpppmmmmpppmpStage1SignData3 = some bittt_node_rmpppmmmmpppmpStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmpStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmpStage1Facts4 : List SFact := bittt_node_rmpppmmmmpppmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmpStage1Facts3
theorem bittt_node_rmpppmmmmpppmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts3 bittt_node_rmpppmmmmpppmpStage1SignData4 = some bittt_node_rmpppmmmmpppmpStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmpStage1.signs.drop 32).take 7
def bittt_node_rmpppmmmmpppmpStage1Facts5 : List SFact := bittt_node_rmpppmmmmpppmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmpStage1Facts4
theorem bittt_node_rmpppmmmmpppmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts4 bittt_node_rmpppmmmmpppmpStage1SignData5 = some bittt_node_rmpppmmmmpppmpStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts0 bittt_node_rmpppmmmmpppmpStage1.signs = some bittt_node_rmpppmmmmpppmpStage1Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppmpStage1SignData1 ++ (bittt_node_rmpppmmmmpppmpStage1SignData2 ++ (bittt_node_rmpppmmmmpppmpStage1SignData3 ++ (bittt_node_rmpppmmmmpppmpStage1SignData4 ++ (bittt_node_rmpppmmmmpppmpStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts0 steps = some bittt_node_rmpppmmmmpppmpStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmpStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmpStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmpStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmpStage1Signs4_checked (bittt_node_rmpppmmmmpppmpStage1Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppmpStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage1.area.seeds (56,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Seeds_checked : bittt_node_rmpppmmmmpppmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmpStage1Seeds0_checked, bittt_node_rmpppmmmmpppmpStage1Seeds1_checked, bittt_node_rmpppmmmmpppmpStage1Seeds2_checked, bittt_node_rmpppmmmmpppmpStage1Seeds3_checked, bittt_node_rmpppmmmmpppmpStage1Seeds4_checked, bittt_node_rmpppmmmmpppmpStage1Seeds5_checked, bittt_node_rmpppmmmmpppmpStage1Seeds6_checked, bittt_node_rmpppmmmmpppmpStage1Seeds7_checked]

def bittt_node_rmpppmmmmpppmpStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (279351309) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (129428808521) 1000000000000))⟩,
    ⟨27, true, ((mkRat (190838345649) 1000000000000))⟩,
    ⟨34, true, ((mkRat (220081982299) 250000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (57383553461) 250000000000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (6703188129) 10000000000))⟩,
    ⟨13, false, ((mkRat (81873) 100000))⟩,
    ⟨17, false, ((mkRat (81873) 100000))⟩,
    ⟨24, false, ((mkRat (81873) 100000))⟩,
    ⟨34, false, ((mkRat (246841222791) 250000000000))⟩,
    ⟨35, false, ((mkRat (56478449631) 100000000000))⟩,
    ⟨37, false, ((mkRat (292098443459) 500000000000))⟩,
    ⟨47, false, ((mkRat (473006204927) 500000000000))⟩,
    ⟨78, false, ((mkRat (393552625379) 500000000000))⟩,
    ⟨123, false, ((mkRat (615542358231) 1000000000000))⟩,
    ⟨134, false, ((mkRat (66555889183) 125000000000))⟩,
    ⟨147, false, ((mkRat (97302220351) 250000000000))⟩,
    ⟨347, false, ((mkRat (249539508551) 500000000000))⟩,
    ⟨357, false, ((mkRat (97880537791) 200000000000))⟩,
    ⟨578, false, ((mkRat (538391889341) 1000000000000))⟩,
    ⟨12, true, ((mkRat (78857) 250000))⟩,
    ⟨149, false, ((mkRat (203209) 1000000))⟩,
    ⟨135, true, ((mkRat (134993) 1000000))⟩,
    ⟨134, true, ((mkRat (247059) 1000000))⟩,
    ⟨137, true, ((mkRat (53183) 200000))⟩,
    ⟨138, true, ((mkRat (92439) 250000))⟩,
    ⟨136, true, ((mkRat (27301) 200000))⟩,
    ⟨134, true, ((mkRat (57411) 200000))⟩,
    ⟨49, true, ((mkRat (58673) 200000))⟩,
    ⟨149, true, ((mkRat (2637) 25000))⟩,
    ⟨79, true, ((mkRat (4677) 15625))⟩,
    ⟨379, true, ((mkRat (26041) 200000))⟩,
    ⟨135, true, ((mkRat (8169) 50000))⟩,
    ⟨139, true, ((mkRat (45451) 250000))⟩,
    ⟨57, true, ((mkRat (21281) 100000))⟩,
    ⟨56, true, ((mkRat (5193) 50000))⟩,
    ⟨458, true, ((mkRat (65141) 500000))⟩,
    ⟨459, true, ((mkRat (111799) 1000000))⟩,
    ⟨245, true, ((mkRat (177067) 1000000))⟩,
    ⟨456, true, ((mkRat (5879) 40000))⟩,
    ⟨35, false, ((mkRat (11247) 20000))⟩,
    ⟨16, false, ((mkRat (23569) 40000))⟩,
    ⟨16, true, ((mkRat (14493) 50000))⟩,
    ⟨24, true, ((mkRat (79899) 200000))⟩,
    ⟨35, true, ((mkRat (14493) 50000))⟩,
    ⟨46, true, ((mkRat (68767) 200000))⟩,
    ⟨48, true, ((mkRat (158141) 500000))⟩,
    ⟨49, true, ((mkRat (297799) 1000000))⟩,
    ⟨147, true, ((mkRat (7287) 25000))⟩,
    ⟨347, true, ((mkRat (63241) 200000))⟩,
    ⟨345, true, ((mkRat (330931) 1000000))⟩,
    ⟨457, true, ((mkRat (93653) 250000))⟩,
    ⟨458, true, ((mkRat (39671) 250000))⟩,
    ⟨579, true, ((mkRat (138399) 1000000))⟩,
    ⟨469, true, ((mkRat (128563) 1000000))⟩,
    ⟨459, true, ((mkRat (139477) 1000000))⟩,
    ⟨136, true, ((mkRat (141791) 1000000))⟩,
    ⟨35, false, ((mkRat (69593) 125000))⟩,
    ⟨149, true, ((mkRat (116451) 1000000))⟩,
    ⟨29, true, ((mkRat (135233) 500000))⟩,
    ⟨39, true, ((mkRat (521847) 1000000))⟩,
    ⟨49, false, ((mkRat (471699) 1000000))⟩,
    ⟨69, true, ((mkRat (7999) 40000))⟩,
    ⟨379, true, ((mkRat (27819) 200000))⟩,
    ⟨149, true, ((mkRat (31821) 250000))⟩,
    ⟨48, true, ((mkRat (86171) 250000))⟩,
    ⟨49, true, ((mkRat (325477) 1000000))⟩,
    ⟨123, true, ((mkRat (327791) 1000000))⟩,
    ⟨147, true, ((mkRat (78321) 250000))⟩,
    ⟨347, true, ((mkRat (65019) 200000))⟩,
    ⟨25, true, ((mkRat (132089) 1000000))⟩,
    ⟨56, true, ((mkRat (107217) 1000000))⟩,
    ⟨136, true, ((mkRat (143219) 1000000))⟩,
    ⟨234, true, ((mkRat (248217) 1000000))⟩,
    ⟨134, true, ((mkRat (32349) 100000))⟩,
    ⟨379, true, ((mkRat (80951) 500000))⟩,
    ⟨135, true, ((mkRat (84461) 500000))⟩,
    ⟨57, true, ((mkRat (457) 2000))⟩,
    ⟨139, true, ((mkRat (30457) 125000))⟩,
    ⟨456, true, ((mkRat (152923) 1000000))⟩,
    ⟨79, true, ((mkRat (303259) 1000000))⟩,
    ⟨16, false, ((mkRat (582511) 1000000))⟩,
    ⟨16, true, ((mkRat (293217) 1000000))⟩,
    ⟨35, true, ((mkRat (293217) 1000000))⟩,
    ⟨46, true, ((mkRat (17657) 50000))⟩,
    ⟨47, true, ((mkRat (90217) 125000))⟩,
    ⟨347, true, ((mkRat (173951) 500000))⟩,
    ⟨345, true, ((mkRat (87687) 250000))⟩,
    ⟨457, true, ((mkRat (25093) 62500))⟩,
    ⟨458, true, ((mkRat (33211) 200000))⟩,
    ⟨579, true, ((mkRat (144207) 1000000))⟩,
    ⟨469, true, ((mkRat (137561) 1000000))⟩,
    ⟨459, true, ((mkRat (80283) 500000))⟩,
    ⟨35, false, ((mkRat (543617) 1000000))⟩,
    ⟨136, true, ((mkRat (1181) 8000))⟩,
    ⟨35, false, ((mkRat (528693) 1000000))⟩,
    ⟨56, true, ((mkRat (109051) 1000000))⟩,
    ⟨135, false, ((mkRat (384071) 1000000))⟩,
    ⟨345, false, ((mkRat (579693) 1000000))⟩,
    ⟨69, true, ((mkRat (203) 1000))⟩,
    ⟨79, true, ((mkRat (61191) 200000))⟩,
    ⟨149, true, ((mkRat (131051) 1000000))⟩,
    ⟨35, true, ((mkRat (295051) 1000000))⟩,
    ⟨46, true, ((mkRat (177487) 500000))⟩,
    ⟨47, true, ((mkRat (45277) 62500))⟩,
    ⟨48, true, ((mkRat (70411) 200000))⟩,
    ⟨49, true, ((mkRat (173283) 500000))⟩,
    ⟨123, true, ((mkRat (2669) 8000))⟩,
    ⟨147, true, ((mkRat (317051) 1000000))⟩,
    ⟨15, true, ((mkRat (46579) 500000))⟩,
    ⟨56, true, ((mkRat (110009) 1000000))⟩,
    ⟨137, true, ((mkRat (167971) 500000))⟩,
    ⟨136, true, ((mkRat (9487) 62500))⟩,
    ⟨234, true, ((mkRat (33123) 125000))⟩,
    ⟨134, true, ((mkRat (164619) 500000))⟩,
    ⟨25, true, ((mkRat (139117) 1000000))⟩,
    ⟨79, true, ((mkRat (1533) 5000))⟩,
    ⟨379, true, ((mkRat (163401) 1000000))⟩,
    ⟨135, true, ((mkRat (33917) 200000))⟩,
    ⟨57, true, ((mkRat (230297) 1000000))⟩,
    ⟨245, true, ((mkRat (11727) 62500))⟩,
    ⟨456, true, ((mkRat (154799) 1000000))⟩,
    ⟨16, false, ((mkRat (286969) 500000))⟩,
    ⟨16, true, ((mkRat (296167) 1000000))⟩,
    ⟨37, true, ((mkRat (282217) 1000000))⟩,
    ⟨35, true, ((mkRat (296009) 1000000))⟩,
    ⟨46, true, ((mkRat (22363) 62500))⟩,
    ⟨47, true, ((mkRat (373083) 500000))⟩,
    ⟨347, true, ((mkRat (349401) 1000000))⟩,
    ⟨345, true, ((mkRat (363691) 1000000))⟩,
    ⟨457, true, ((mkRat (81923) 200000))⟩,
    ⟨458, true, ((mkRat (83911) 500000))⟩,
    ⟨579, true, ((mkRat (145253) 1000000))⟩,
    ⟨469, true, ((mkRat (144333) 1000000))⟩,
    ⟨459, true, ((mkRat (2627) 15625))⟩,
    ⟨136, true, ((mkRat (151909) 1000000))⟩,
    ⟨469, true, ((mkRat (150819) 1000000))⟩,
    ⟨35, false, ((mkRat (520211) 1000000))⟩,
    ⟨56, true, ((mkRat (13821) 125000))⟩,
    ⟨39, true, ((mkRat (523527) 1000000))⟩,
    ⟨69, true, ((mkRat (10241) 50000))⟩,
    ⟨79, true, ((mkRat (311793) 1000000))⟩,
    ⟨379, true, ((mkRat (2047) 12500))⟩,
    ⟨149, true, ((mkRat (131701) 1000000))⟩,
    ⟨35, true, ((mkRat (37071) 125000))⟩,
    ⟨46, true, ((mkRat (358367) 1000000))⟩,
    ⟨47, true, ((mkRat (751359) 1000000))⟩,
    ⟨48, true, ((mkRat (176911) 500000))⟩,
    ⟨49, true, ((mkRat (22133) 62500))⟩,
    ⟨123, true, ((mkRat (337909) 1000000))⟩,
    ⟨147, true, ((mkRat (317701) 1000000))⟩,
    ⟨347, true, ((mkRat (1093) 3125))⟩,
    ⟨15, true, ((mkRat (93301) 1000000))⟩,
    ⟨56, true, ((mkRat (111037) 1000000))⟩,
    ⟨137, true, ((mkRat (67989) 200000))⟩,
    ⟨136, true, ((mkRat (77193) 500000))⟩,
    ⟨234, true, ((mkRat (268503) 1000000))⟩,
    ⟨134, true, ((mkRat (165013) 500000))⟩,
    ⟨25, true, ((mkRat (140751) 1000000))⟩,
    ⟨79, true, ((mkRat (156517) 500000))⟩,
    ⟨379, true, ((mkRat (20617) 125000))⟩,
    ⟨135, true, ((mkRat (170071) 1000000))⟩,
    ⟨57, true, ((mkRat (230659) 1000000))⟩,
    ⟨245, true, ((mkRat (23553) 125000))⟩,
    ⟨456, true, ((mkRat (155319) 1000000))⟩,
    ⟨16, false, ((mkRat (35709) 62500))⟩,
    ⟨16, true, ((mkRat (148669) 500000))⟩,
    ⟨37, true, ((mkRat (11363) 40000))⟩,
    ⟨35, true, ((mkRat (297037) 1000000))⟩,
    ⟨46, true, ((mkRat (89839) 250000))⟩,
    ⟨47, true, ((mkRat (380081) 500000))⟩,
    ⟨347, true, ((mkRat (43867) 125000))⟩,
    ⟨345, true, ((mkRat (73261) 200000))⟩,
    ⟨457, true, ((mkRat (206699) 500000))⟩,
    ⟨458, true, ((mkRat (1347) 8000))⟩,
    ⟨579, true, ((mkRat (18363) 125000))⟩,
    ⟨459, true, ((mkRat (42757) 250000))⟩,
    ⟨136, true, ((mkRat (154473) 1000000))⟩,
    ⟨469, true, ((mkRat (4801) 31250))⟩,
    ⟨35, false, ((mkRat (258131) 500000))⟩,
    ⟨56, true, ((mkRat (1738) 15625))⟩,
    ⟨39, true, ((mkRat (524497) 1000000))⟩,
    ⟨69, true, ((mkRat (20547) 100000))⟩,
    ⟨79, true, ((mkRat (315137) 1000000))⟩,
    ⟨379, true, ((mkRat (165083) 1000000))⟩,
    ⟨149, true, ((mkRat (65907) 500000))⟩,
    ⟨35, true, ((mkRat (18577) 62500))⟩,
    ⟨46, true, ((mkRat (359551) 1000000))⟩,
    ⟨47, true, ((mkRat (152453) 200000))⟩,
    ⟨48, true, ((mkRat (567) 1600))⟩,
    ⟨49, true, ((mkRat (89257) 250000))⟩,
    ⟨123, true, ((mkRat (340473) 1000000))⟩,
    ⟨147, true, ((mkRat (158907) 500000))⟩,
    ⟨347, true, ((mkRat (351083) 1000000))⟩,
    ⟨15, true, ((mkRat (23341) 250000))⟩,
    ⟨17, true, ((mkRat (281269) 500000))⟩,
    ⟨56, true, ((mkRat (111399) 1000000))⟩,
    ⟨136, true, ((mkRat (77827) 500000))⟩,
    ⟨234, true, ((mkRat (134877) 500000))⟩,
    ⟨134, true, ((mkRat (330261) 1000000))⟩,
    ⟨25, true, ((mkRat (35343) 250000))⟩,
    ⟨79, true, ((mkRat (79139) 250000))⟩,
    ⟨379, true, ((mkRat (165821) 1000000))⟩,
    ⟨135, true, ((mkRat (170363) 1000000))⟩,
    ⟨57, true, ((mkRat (11537) 50000))⟩,
    ⟨245, true, ((mkRat (37743) 200000))⟩,
    ⟨456, true, ((mkRat (155497) 1000000))⟩,
    ⟨16, false, ((mkRat (142519) 250000))⟩,
    ⟨16, true, ((mkRat (297763) 1000000))⟩,
    ⟨37, true, ((mkRat (142699) 500000))⟩,
    ⟨35, true, ((mkRat (297399) 1000000))⟩,
    ⟨46, true, ((mkRat (44987) 125000))⟩,
    ⟨47, true, ((mkRat (95823) 125000))⟩,
    ⟨347, true, ((mkRat (351821) 1000000))⟩,
    ⟨345, true, ((mkRat (183613) 500000))⟩,
    ⟨457, true, ((mkRat (12971) 31250))⟩,
    ⟨458, true, ((mkRat (168597) 1000000))⟩,
    ⟨579, true, ((mkRat (73911) 500000))⟩,
    ⟨459, true, ((mkRat (172127) 1000000))⟩,
    ⟨136, true, ((mkRat (155707) 1000000))⟩,
    ⟨469, true, ((mkRat (2419) 15625))⟩,
    ⟨35, false, ((mkRat (102903) 200000))⟩,
    ⟨56, true, ((mkRat (111467) 1000000))⟩,
    ⟨39, true, ((mkRat (131297) 250000))⟩,
    ⟨69, true, ((mkRat (205701) 1000000))⟩,
    ⟨79, true, ((mkRat (79397) 250000))⟩,
    ⟨149, true, ((mkRat (131833) 1000000))⟩,
    ⟨35, true, ((mkRat (297467) 1000000))⟩,
    ⟨46, true, ((mkRat (89991) 250000))⟩,
    ⟨47, true, ((mkRat (11994) 15625))⟩,
    ⟨48, true, ((mkRat (354597) 1000000))⟩,
    ⟨49, true, ((mkRat (358127) 1000000))⟩,
    ⟨123, true, ((mkRat (341707) 1000000))⟩,
    ⟨147, true, ((mkRat (317833) 1000000))⟩,
    ⟨15, true, ((mkRat (46693) 500000))⟩,
    ⟨17, true, ((mkRat (70803) 125000))⟩,
    ⟨56, true, ((mkRat (55763) 500000))⟩,
    ⟨136, true, ((mkRat (31247) 200000))⟩,
    ⟨234, true, ((mkRat (5407) 20000))⟩,
    ⟨134, true, ((mkRat (330351) 1000000))⟩,
    ⟨25, true, ((mkRat (70799) 500000))⟩,
    ⟨79, true, ((mkRat (318763) 1000000))⟩,
    ⟨379, true, ((mkRat (166393) 1000000))⟩,
    ⟨135, true, ((mkRat (170503) 1000000))⟩,
    ⟨57, true, ((mkRat (230759) 1000000))⟩,
    ⟨245, true, ((mkRat (94411) 500000))⟩,
    ⟨456, true, ((mkRat (3889) 25000))⟩,
    ⟨16, false, ((mkRat (113899) 200000))⟩,
    ⟨16, true, ((mkRat (37239) 125000))⟩,
    ⟨37, true, ((mkRat (35767) 125000))⟩,
    ⟨35, true, ((mkRat (148763) 500000))⟩,
    ⟨46, true, ((mkRat (180043) 500000))⟩,
    ⟨47, true, ((mkRat (76989) 100000))⟩,
    ⟨347, true, ((mkRat (352393) 1000000))⟩,
    ⟨345, true, ((mkRat (91913) 250000))⟩,
    ⟨457, true, ((mkRat (415917) 1000000))⟩,
    ⟨458, true, ((mkRat (168693) 1000000))⟩,
    ⟨579, true, ((mkRat (148387) 1000000))⟩,
    ⟨459, true, ((mkRat (43139) 250000))⟩,
    ⟨136, true, ((mkRat (156261) 1000000))⟩,
    ⟨469, true, ((mkRat (77651) 500000))⟩,
    ⟨35, false, ((mkRat (513633) 1000000))⟩,
    ⟨56, true, ((mkRat (2231) 20000))⟩,
    ⟨39, true, ((mkRat (525573) 1000000))⟩,
    ⟨69, true, ((mkRat (102891) 500000))⟩,
    ⟨79, true, ((mkRat (319307) 1000000))⟩,
    ⟨149, true, ((mkRat (32959) 250000))⟩,
    ⟨35, true, ((mkRat (5951) 20000))⟩,
    ⟨46, true, ((mkRat (36011) 100000))⟩,
    ⟨47, true, ((mkRat (385217) 500000))⟩,
    ⟨48, true, ((mkRat (354693) 1000000))⟩,
    ⟨49, true, ((mkRat (89639) 250000))⟩,
    ⟨123, true, ((mkRat (342261) 1000000))⟩,
    ⟨147, true, ((mkRat (79459) 250000))⟩,
    ⟨15, true, ((mkRat (46697) 500000))⟩,
    ⟨17, true, ((mkRat (284237) 500000))⟩,
    ⟨56, true, ((mkRat (111571) 1000000))⟩,
    ⟨136, true, ((mkRat (156529) 1000000))⟩,
    ⟨234, true, ((mkRat (270757) 1000000))⟩,
    ⟨134, true, ((mkRat (33041) 100000))⟩,
    ⟨25, true, ((mkRat (1771) 12500))⟩,
    ⟨79, true, ((mkRat (319927) 1000000))⟩,
    ⟨379, true, ((mkRat (83349) 500000))⟩,
    ⟨135, true, ((mkRat (85283) 500000))⟩,
    ⟨57, true, ((mkRat (57691) 250000))⟩,
    ⟨245, true, ((mkRat (37773) 200000))⟩,
    ⟨456, true, ((mkRat (77793) 500000))⟩,
    ⟨16, false, ((mkRat (569201) 1000000))⟩,
    ⟨16, true, ((mkRat (59593) 200000))⟩,
    ⟨37, true, ((mkRat (71677) 250000))⟩,
    ⟨35, true, ((mkRat (297571) 1000000))⟩,
    ⟨46, true, ((mkRat (360157) 1000000))⟩,
    ⟨47, true, ((mkRat (771483) 1000000))⟩,
    ⟨347, true, ((mkRat (176349) 500000))⟩,
    ⟨345, true, ((mkRat (367937) 1000000))⟩,
    ⟨457, true, ((mkRat (416321) 1000000))⟩,
    ⟨458, true, ((mkRat (33747) 200000))⟩,
    ⟨579, true, ((mkRat (74341) 500000))⟩,
    ⟨459, true, ((mkRat (172729) 1000000))⟩,
    ⟨136, true, ((mkRat (156541) 1000000))⟩,
    ⟨469, true, ((mkRat (77759) 500000))⟩,
    ⟨35, false, ((mkRat (128303) 250000))⟩,
    ⟨56, true, ((mkRat (5579) 50000))⟩,
    ⟨39, true, ((mkRat (32867) 62500))⟩,
    ⟨69, true, ((mkRat (205811) 1000000))⟩,
    ⟨79, true, ((mkRat (320177) 1000000))⟩,
    ⟨149, true, ((mkRat (131837) 1000000))⟩,
    ⟨35, true, ((mkRat (14879) 50000))⟩,
    ⟨46, true, ((mkRat (180083) 500000))⟩,
    ⟨47, true, ((mkRat (771733) 1000000))⟩,
    ⟨48, true, ((mkRat (70947) 200000))⟩,
    ⟨49, true, ((mkRat (358729) 1000000))⟩,
    ⟨123, true, ((mkRat (342541) 1000000))⟩,
    ⟨147, true, ((mkRat (317837) 1000000))⟩,
    ⟨15, true, ((mkRat (93397) 1000000))⟩,
    ⟨17, true, ((mkRat (569441) 1000000))⟩,
    ⟨56, true, ((mkRat (111587) 1000000))⟩,
    ⟨136, true, ((mkRat (156669) 1000000))⟩,
    ⟨234, true, ((mkRat (54197) 200000))⟩,
    ⟨134, true, ((mkRat (330441) 1000000))⟩,
    ⟨25, true, ((mkRat (141711) 1000000))⟩,
    ⟨79, true, ((mkRat (80117) 250000))⟩,
    ⟨379, true, ((mkRat (10429) 62500))⟩,
    ⟨135, true, ((mkRat (85299) 500000))⟩,
    ⟨57, true, ((mkRat (115383) 500000))⟩,
    ⟨245, true, ((mkRat (188883) 1000000))⟩,
    ⟨456, true, ((mkRat (155597) 1000000))⟩,
    ⟨16, false, ((mkRat (569061) 1000000))⟩,
    ⟨16, true, ((mkRat (4656) 15625))⟩,
    ⟨37, true, ((mkRat (287013) 1000000))⟩,
    ⟨35, true, ((mkRat (297587) 1000000))⟩,
    ⟨46, true, ((mkRat (45023) 125000))⟩,
    ⟨47, true, ((mkRat (772197) 1000000))⟩,
    ⟨347, true, ((mkRat (11027) 31250))⟩,
    ⟨345, true, ((mkRat (184047) 500000))⟩,
    ⟨457, true, ((mkRat (416507) 1000000))⟩,
    ⟨458, true, ((mkRat (33751) 200000))⟩,
    ⟨459, true, ((mkRat (172803) 1000000))⟩,
    ⟨136, true, ((mkRat (6267) 40000))⟩,
    ⟨469, true, ((mkRat (77807) 500000))⟩,
    ⟨35, false, ((mkRat (513017) 1000000))⟩,
    ⟨56, true, ((mkRat (111591) 1000000))⟩,
    ⟨39, true, ((mkRat (526031) 1000000))⟩,
    ⟨69, true, ((mkRat (102911) 500000))⟩,
    ⟨79, true, ((mkRat (320579) 1000000))⟩,
    ⟨35, true, ((mkRat (297591) 1000000))⟩,
    ⟨46, true, ((mkRat (90047) 250000))⟩,
    ⟨47, true, ((mkRat (193077) 250000))⟩,
    ⟨48, true, ((mkRat (70951) 200000))⟩,
    ⟨49, true, ((mkRat (358803) 1000000))⟩,
    ⟨123, true, ((mkRat (13707) 40000))⟩,
    ⟨15, true, ((mkRat (46699) 500000))⟩,
    ⟨17, true, ((mkRat (284937) 500000))⟩,
    ⟨56, true, ((mkRat (55797) 500000))⟩,
    ⟨136, true, ((mkRat (78367) 500000))⟩,
    ⟨234, true, ((mkRat (271109) 1000000))⟩,
    ⟨134, true, ((mkRat (330457) 1000000))⟩,
    ⟨25, true, ((mkRat (35431) 250000))⟩,
    ⟨79, true, ((mkRat (320709) 1000000))⟩,
    ⟨379, true, ((mkRat (83471) 500000))⟩,
    ⟨135, true, ((mkRat (170613) 1000000))⟩,
    ⟨245, true, ((mkRat (188891) 1000000))⟩,
    ⟨456, true, ((mkRat (77801) 500000))⟩,
    ⟨16, false, ((mkRat (142249) 250000))⟩,
    ⟨16, true, ((mkRat (37249) 125000))⟩,
    ⟨37, true, ((mkRat (287179) 1000000))⟩,
    ⟨35, true, ((mkRat (148797) 500000))⟩,
    ⟨46, true, ((mkRat (90049) 250000))⟩,
    ⟨47, true, ((mkRat (24141) 31250))⟩,
    ⟨347, true, ((mkRat (176471) 500000))⟩,
    ⟨345, true, ((mkRat (368179) 1000000))⟩,
    ⟨457, true, ((mkRat (41659) 100000))⟩,
    ⟨458, true, ((mkRat (42191) 250000))⟩,
    ⟨459, true, ((mkRat (43209) 250000))⟩,
    ⟨136, true, ((mkRat (156737) 1000000))⟩,
    ⟨467, true, ((mkRat (22027) 50000))⟩,
    ⟨35, false, ((mkRat (512931) 1000000))⟩,
    ⟨45, false, ((mkRat (205863) 1000000))⟩,
    ⟨56, true, ((mkRat (22319) 200000))⟩,
    ⟨39, true, ((mkRat (263059) 500000))⟩,
    ⟨69, true, ((mkRat (205827) 1000000))⟩,
    ⟨79, true, ((mkRat (160379) 500000))⟩,
    ⟨35, true, ((mkRat (59519) 200000))⟩,
    ⟨46, true, ((mkRat (360197) 1000000))⟩,
    ⟨47, true, ((mkRat (772561) 1000000))⟩,
    ⟨48, true, ((mkRat (88691) 250000))⟩,
    ⟨49, true, ((mkRat (89709) 250000))⟩,
    ⟨123, true, ((mkRat (342737) 1000000))⟩,
    ⟨17, true, ((mkRat (570067) 1000000))⟩,
    ⟨56, true, ((mkRat (111597) 1000000))⟩,
    ⟨346, true, ((mkRat (226367) 1000000))⟩,
    ⟨367, true, ((mkRat (99083) 1000000))⟩,
    ⟨134, true, ((mkRat (66093) 200000))⟩,
    ⟨25, true, ((mkRat (14173) 100000))⟩,
    ⟨79, true, ((mkRat (64163) 200000))⟩,
    ⟨379, true, ((mkRat (8349) 50000))⟩,
    ⟨135, true, ((mkRat (8531) 50000))⟩,
    ⟨245, true, ((mkRat (37779) 200000))⟩,
    ⟨456, true, ((mkRat (38901) 250000))⟩,
    ⟨167, true, ((mkRat (175053) 500000))⟩,
    ⟨189, true, ((mkRat (52627) 500000))⟩,
    ⟨16, true, ((mkRat (59599) 200000))⟩,
    ⟨24, true, ((mkRat (3389) 8000))⟩,
    ⟨37, true, ((mkRat (287257) 1000000))⟩,
    ⟨35, true, ((mkRat (297597) 1000000))⟩,
    ⟨46, true, ((mkRat (360201) 1000000))⟩,
    ⟨47, true, ((mkRat (772651) 1000000))⟩,
    ⟨178, true, ((mkRat (145627) 500000))⟩,
    ⟨347, true, ((mkRat (17649) 50000))⟩,
    ⟨457, true, ((mkRat (416627) 1000000))⟩,
    ⟨367, true, ((mkRat (3097) 31250))⟩,
    ⟨46, false, ((mkRat (13333) 20000))⟩]
theorem bittt_node_rmpppmmmmpppmpStage1Records_eq : bittt_node_rmpppmmmmpppmpStage1Records = bittt_node_rmpppmmmmpppmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmpStage1Area0_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area1_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area2_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area3_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area4_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area5_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area6_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area7_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area8_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area9_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area10_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area11_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area12_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area13_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area14_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area15_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area16_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area17_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area18_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area19_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area20_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area21_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area22_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area23_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area24_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area25_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area26_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area27_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area28_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area29_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area30_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area31_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area32_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records (384,8) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Area_checked :
    bittt_node_rmpppmmmmpppmpStage1.area.check .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 8)] bittt_node_rmpppmmmmpppmpStage1Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmpStage1Area0_checked, bittt_node_rmpppmmmmpppmpStage1Area1_checked, bittt_node_rmpppmmmmpppmpStage1Area2_checked, bittt_node_rmpppmmmmpppmpStage1Area3_checked, bittt_node_rmpppmmmmpppmpStage1Area4_checked, bittt_node_rmpppmmmmpppmpStage1Area5_checked, bittt_node_rmpppmmmmpppmpStage1Area6_checked, bittt_node_rmpppmmmmpppmpStage1Area7_checked, bittt_node_rmpppmmmmpppmpStage1Area8_checked, bittt_node_rmpppmmmmpppmpStage1Area9_checked, bittt_node_rmpppmmmmpppmpStage1Area10_checked, bittt_node_rmpppmmmmpppmpStage1Area11_checked, bittt_node_rmpppmmmmpppmpStage1Area12_checked, bittt_node_rmpppmmmmpppmpStage1Area13_checked, bittt_node_rmpppmmmmpppmpStage1Area14_checked, bittt_node_rmpppmmmmpppmpStage1Area15_checked, bittt_node_rmpppmmmmpppmpStage1Area16_checked, bittt_node_rmpppmmmmpppmpStage1Area17_checked, bittt_node_rmpppmmmmpppmpStage1Area18_checked, bittt_node_rmpppmmmmpppmpStage1Area19_checked, bittt_node_rmpppmmmmpppmpStage1Area20_checked, bittt_node_rmpppmmmmpppmpStage1Area21_checked, bittt_node_rmpppmmmmpppmpStage1Area22_checked, bittt_node_rmpppmmmmpppmpStage1Area23_checked, bittt_node_rmpppmmmmpppmpStage1Area24_checked, bittt_node_rmpppmmmmpppmpStage1Area25_checked, bittt_node_rmpppmmmmpppmpStage1Area26_checked, bittt_node_rmpppmmmmpppmpStage1Area27_checked, bittt_node_rmpppmmmmpppmpStage1Area28_checked, bittt_node_rmpppmmmmpppmpStage1Area29_checked, bittt_node_rmpppmmmmpppmpStage1Area30_checked, bittt_node_rmpppmmmmpppmpStage1Area31_checked, bittt_node_rmpppmmmmpppmpStage1Area32_checked]

theorem bittt_node_rmpppmmmmpppmpStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Factors3_checked :
    (listSlice bittt_node_rmpppmmmmpppmpStage1.coordinate.factors (24,3)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Factors_checked : bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmpStage1Factors0_checked, bittt_node_rmpppmmmmpppmpStage1Factors1_checked, bittt_node_rmpppmmmmpppmpStage1Factors2_checked, bittt_node_rmpppmmmmpppmpStage1Factors3_checked]

def bittt_node_rmpppmmmmpppmpStage1CutData1 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmpStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (81873) 100000)), ((mkRat (3389) 8000), (mkRat (81873) 100000)), ((mkRat (11359) 100000), (mkRat (307359) 1000000)), ((mkRat (11359) 100000), (mkRat (97339) 250000)), ((mkRat (25923) 200000), (mkRat (390097) 1000000)), ((mkRat (325739) 1000000), (mkRat (289677) 500000)), ((mkRat (340771) 1000000), (mkRat (42043) 50000)), ((mkRat (16413) 125000), (mkRat (22757) 50000)), ((mkRat (413319) 500000), 1), ((mkRat (480291) 1000000), (mkRat (674689) 1000000)), ((mkRat (445137) 1000000), (mkRat (834603) 1000000)), ((mkRat (160799) 200000), 1), ((mkRat (410607) 1000000), (mkRat (187517) 250000)), ((mkRat (610407) 1000000), (mkRat (209423) 250000))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1CutData1 = some bittt_node_rmpppmmmmpppmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1CutData2 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppmpStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (81873) 100000)), ((mkRat (3389) 8000), (mkRat (81873) 100000)), ((mkRat (11359) 100000), (mkRat (69119) 250000)), ((mkRat (11359) 100000), (mkRat (185457) 500000)), ((mkRat (25923) 200000), (mkRat (390097) 1000000)), ((mkRat (325739) 1000000), (mkRat (289677) 500000)), ((mkRat (340771) 1000000), (mkRat (42043) 50000)), ((mkRat (16413) 125000), (mkRat (22757) 50000)), ((mkRat (418557) 500000), 1), ((mkRat (511803) 1000000), (mkRat (674689) 1000000)), ((mkRat (445137) 1000000), (mkRat (417127) 500000)), ((mkRat (160799) 200000), 1), ((mkRat (410607) 1000000), (mkRat (187517) 250000)), ((mkRat (610407) 1000000), (mkRat (209423) 250000))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1CutBox1 bittt_node_rmpppmmmmpppmpStage1CutData2 = some bittt_node_rmpppmmmmpppmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1CutData3 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppmpStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (782609) 1000000)), ((mkRat (212793) 500000), (mkRat (81873) 100000)), ((mkRat (11359) 100000), (mkRat (69119) 250000)), ((mkRat (11359) 100000), (mkRat (185457) 500000)), ((mkRat (25923) 200000), (mkRat (89781) 250000)), ((mkRat (325739) 1000000), (mkRat (289677) 500000)), ((mkRat (340771) 1000000), (mkRat (42043) 50000)), ((mkRat (16413) 125000), (mkRat (22757) 50000)), ((mkRat (418557) 500000), 1), ((mkRat (511803) 1000000), (mkRat (662087) 1000000)), ((mkRat (445137) 1000000), (mkRat (417127) 500000)), ((mkRat (166651) 200000), 1), ((mkRat (410607) 1000000), (mkRat (187517) 250000)), ((mkRat (610407) 1000000), (mkRat (209423) 250000))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1CutBox2 bittt_node_rmpppmmmmpppmpStage1CutData3 = some bittt_node_rmpppmmmmpppmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1CutData4 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppmpStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (782609) 1000000)), ((mkRat (212793) 500000), (mkRat (81873) 100000)), ((mkRat (11359) 100000), (mkRat (69119) 250000)), ((mkRat (11359) 100000), (mkRat (185457) 500000)), ((mkRat (25923) 200000), (mkRat (89781) 250000)), ((mkRat (42907) 125000), (mkRat (272561) 500000)), ((mkRat (380771) 1000000), (mkRat (409659) 500000)), ((mkRat (16413) 125000), (mkRat (22757) 50000)), ((mkRat (418557) 500000), 1), ((mkRat (511803) 1000000), (mkRat (662087) 1000000)), ((mkRat (445137) 1000000), (mkRat (417127) 500000)), ((mkRat (166651) 200000), 1), ((mkRat (410607) 1000000), (mkRat (695569) 1000000)), ((mkRat (610407) 1000000), (mkRat (209423) 250000))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1CutBox3 bittt_node_rmpppmmmmpppmpStage1CutData4 = some bittt_node_rmpppmmmmpppmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1CutData5 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppmpStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (782609) 1000000)), ((mkRat (212793) 500000), (mkRat (81873) 100000)), ((mkRat (11359) 100000), (mkRat (69119) 250000)), ((mkRat (11359) 100000), (mkRat (185457) 500000)), ((mkRat (13199) 100000), (mkRat (89781) 250000)), ((mkRat (42907) 125000), (mkRat (272561) 500000)), ((mkRat (380771) 1000000), (mkRat (409659) 500000)), ((mkRat (136251) 1000000), (mkRat (78187) 200000)), ((mkRat (418557) 500000), 1), ((mkRat (511803) 1000000), (mkRat (662087) 1000000)), ((mkRat (445137) 1000000), (mkRat (417127) 500000)), ((mkRat (166651) 200000), 1), ((mkRat (410607) 1000000), (mkRat (695569) 1000000)), ((mkRat (326853) 500000), (mkRat (415423) 500000))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1CutBox4 bittt_node_rmpppmmmmpppmpStage1CutData5 = some bittt_node_rmpppmmmmpppmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1CutData6 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmpppmpStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (782609) 1000000)), ((mkRat (212793) 500000), (mkRat (782609) 1000000)), ((mkRat (11359) 100000), (mkRat (69119) 250000)), ((mkRat (11359) 100000), (mkRat (185457) 500000)), ((mkRat (13199) 100000), (mkRat (89781) 250000)), ((mkRat (42907) 125000), (mkRat (261571) 500000)), ((mkRat (380771) 1000000), (mkRat (405827) 500000)), ((mkRat (136251) 1000000), (mkRat (96653) 250000)), ((mkRat (418557) 500000), 1), ((mkRat (511803) 1000000), (mkRat (662087) 1000000)), ((mkRat (445137) 1000000), (mkRat (417127) 500000)), ((mkRat (166651) 200000), 1), ((mkRat (43309) 100000), (mkRat (695569) 1000000)), ((mkRat (326853) 500000), (mkRat (415423) 500000))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1CutBox5 bittt_node_rmpppmmmmpppmpStage1CutData6 = some bittt_node_rmpppmmmmpppmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1CutData7 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmpppmpStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (782609) 1000000)), ((mkRat (212793) 500000), (mkRat (782609) 1000000)), ((mkRat (118833) 1000000), (mkRat (69119) 250000)), ((mkRat (118833) 1000000), (mkRat (185457) 500000)), ((mkRat (13199) 100000), (mkRat (89781) 250000)), ((mkRat (42907) 125000), (mkRat (261571) 500000)), ((mkRat (380771) 1000000), (mkRat (405827) 500000)), ((mkRat (136251) 1000000), (mkRat (96653) 250000)), ((mkRat (418557) 500000), 1), ((mkRat (511803) 1000000), (mkRat (662087) 1000000)), ((mkRat (14211) 31250), (mkRat (82881) 100000)), ((mkRat (166651) 200000), 1), ((mkRat (43309) 100000), (mkRat (695569) 1000000)), ((mkRat (326853) 500000), (mkRat (415423) 500000))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1CutBox6 bittt_node_rmpppmmmmpppmpStage1CutData7 = some bittt_node_rmpppmmmmpppmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1CutData8 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmpppmpStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (782609) 1000000)), ((mkRat (212793) 500000), (mkRat (782609) 1000000)), ((mkRat (118833) 1000000), (mkRat (52301) 200000)), ((mkRat (118833) 1000000), (mkRat (350249) 1000000)), ((mkRat (13199) 100000), (mkRat (89781) 250000)), ((mkRat (42907) 125000), (mkRat (261571) 500000)), ((mkRat (380771) 1000000), (mkRat (405827) 500000)), ((mkRat (136251) 1000000), (mkRat (96653) 250000)), ((mkRat (53583) 62500), 1), ((mkRat (103883) 200000), (mkRat (662087) 1000000)), ((mkRat (14211) 31250), (mkRat (82881) 100000)), ((mkRat (210139) 250000), 1), ((mkRat (43309) 100000), (mkRat (695569) 1000000)), ((mkRat (326853) 500000), (mkRat (415423) 500000))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1CutBox7 bittt_node_rmpppmmmmpppmpStage1CutData8 = some bittt_node_rmpppmmmmpppmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1CutData9 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmpppmpStage1CutBox9 : Box := [((mkRat (347) 500), (mkRat (769893) 1000000)), ((mkRat (57021) 125000), (mkRat (782609) 1000000)), ((mkRat (118833) 1000000), (mkRat (52301) 200000)), ((mkRat (118833) 1000000), (mkRat (350249) 1000000)), ((mkRat (13199) 100000), (mkRat (39111) 125000)), ((mkRat (42907) 125000), (mkRat (104243) 200000)), ((mkRat (380771) 1000000), (mkRat (405827) 500000)), ((mkRat (136251) 1000000), (mkRat (96653) 250000)), ((mkRat (53583) 62500), 1), ((mkRat (103883) 200000), (mkRat (132041) 200000)), ((mkRat (14211) 31250), (mkRat (82881) 100000)), ((mkRat (210139) 250000), 1), ((mkRat (43309) 100000), (mkRat (695569) 1000000)), ((mkRat (326853) 500000), (mkRat (415423) 500000))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1CutBox8 bittt_node_rmpppmmmmpppmpStage1CutData9 = some bittt_node_rmpppmmmmpppmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1CutData10 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmpppmpStage1CutBox10 : Box := [((mkRat (347) 500), (mkRat (769893) 1000000)), ((mkRat (57021) 125000), (mkRat (782609) 1000000)), ((mkRat (118833) 1000000), (mkRat (52301) 200000)), ((mkRat (118833) 1000000), (mkRat (350249) 1000000)), ((mkRat (13199) 100000), (mkRat (39111) 125000)), ((mkRat (357143) 1000000), (mkRat (104243) 200000)), ((mkRat (19353) 50000), (mkRat (405827) 500000)), ((mkRat (136251) 1000000), (mkRat (357831) 1000000)), ((mkRat (53583) 62500), 1), ((mkRat (103883) 200000), (mkRat (132041) 200000)), ((mkRat (14211) 31250), (mkRat (82881) 100000)), ((mkRat (210139) 250000), 1), ((mkRat (43309) 100000), (mkRat (345781) 500000)), ((mkRat (326853) 500000), (mkRat (406773) 500000))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1CutBox9 bittt_node_rmpppmmmmpppmpStage1CutData10 = some bittt_node_rmpppmmmmpppmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1CutData11 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmpppmpStage1CutBox11 : Box := [((mkRat (347) 500), (mkRat (769893) 1000000)), ((mkRat (57021) 125000), (mkRat (782609) 1000000)), ((mkRat (118833) 1000000), (mkRat (52301) 200000)), ((mkRat (118833) 1000000), (mkRat (350249) 1000000)), ((mkRat (1693) 12500), (mkRat (39111) 125000)), ((mkRat (357143) 1000000), (mkRat (104243) 200000)), ((mkRat (19353) 50000), (mkRat (39599) 50000)), ((mkRat (27799) 200000), (mkRat (357831) 1000000)), ((mkRat (53583) 62500), 1), ((mkRat (103883) 200000), (mkRat (132041) 200000)), ((mkRat (14211) 31250), (mkRat (82881) 100000)), ((mkRat (210139) 250000), 1), ((mkRat (437461) 1000000), (mkRat (345781) 500000)), ((mkRat (661647) 1000000), (mkRat (406773) 500000))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1CutBox10 bittt_node_rmpppmmmmpppmpStage1CutData11 = some bittt_node_rmpppmmmmpppmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1CutData12 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmpppmpStage1CutBox12 : Box := [((mkRat (347) 500), (mkRat (769893) 1000000)), ((mkRat (57021) 125000), (mkRat (769893) 1000000)), ((mkRat (118833) 1000000), (mkRat (52301) 200000)), ((mkRat (118833) 1000000), (mkRat (350249) 1000000)), ((mkRat (1693) 12500), (mkRat (39111) 125000)), ((mkRat (357143) 1000000), (mkRat (32549) 62500)), ((mkRat (394593) 1000000), (mkRat (39599) 50000)), ((mkRat (27799) 200000), (mkRat (357831) 1000000)), ((mkRat (53583) 62500), 1), ((mkRat (103883) 200000), (mkRat (132041) 200000)), ((mkRat (457397) 1000000), (mkRat (165643) 200000)), ((mkRat (210139) 250000), 1), ((mkRat (437461) 1000000), (mkRat (345781) 500000)), ((mkRat (661647) 1000000), (mkRat (406773) 500000))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1CutBox11 bittt_node_rmpppmmmmpppmpStage1CutData12 = some bittt_node_rmpppmmmmpppmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1CutData13 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmpppmpStage1CutBox13 : Box := [((mkRat (347) 500), (mkRat (769893) 1000000)), ((mkRat (57021) 125000), (mkRat (769893) 1000000)), ((mkRat (30199) 250000), (mkRat (258729) 1000000)), ((mkRat (30199) 250000), (mkRat (172809) 500000)), ((mkRat (1693) 12500), (mkRat (39111) 125000)), ((mkRat (357143) 1000000), (mkRat (32549) 62500)), ((mkRat (394593) 1000000), (mkRat (39599) 50000)), ((mkRat (27799) 200000), (mkRat (357831) 1000000)), ((mkRat (53583) 62500), 1), ((mkRat (103883) 200000), (mkRat (132041) 200000)), ((mkRat (457397) 1000000), (mkRat (82759) 100000)), ((mkRat (210139) 250000), 1), ((mkRat (437461) 1000000), (mkRat (345781) 500000)), ((mkRat (661647) 1000000), (mkRat (406773) 500000))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1CutBox12 bittt_node_rmpppmmmmpppmpStage1CutData13 = some bittt_node_rmpppmmmmpppmpStage1CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1CutData14 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmpppmpStage1CutBox14 : Box := [((mkRat (347) 500), (mkRat (766611) 1000000)), ((mkRat (57021) 125000), (mkRat (769893) 1000000)), ((mkRat (30199) 250000), (mkRat (258729) 1000000)), ((mkRat (30199) 250000), (mkRat (172809) 500000)), ((mkRat (1693) 12500), (mkRat (39111) 125000)), ((mkRat (357143) 1000000), (mkRat (32549) 62500)), ((mkRat (394593) 1000000), (mkRat (39599) 50000)), ((mkRat (27799) 200000), (mkRat (357831) 1000000)), ((mkRat (862067) 1000000), 1), ((mkRat (16321) 31250), (mkRat (82469) 125000)), ((mkRat (457397) 1000000), (mkRat (82759) 100000)), ((mkRat (843133) 1000000), 1), ((mkRat (437461) 1000000), (mkRat (345781) 500000)), ((mkRat (661647) 1000000), (mkRat (406773) 500000))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1CutBox13 bittt_node_rmpppmmmmpppmpStage1CutData14 = some bittt_node_rmpppmmmmpppmpStage1CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1CutData15 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmmmpppmpStage1CutBox15 : Box := [((mkRat (347) 500), (mkRat (766611) 1000000)), ((mkRat (60087) 125000), (mkRat (769893) 1000000)), ((mkRat (30199) 250000), (mkRat (258729) 1000000)), ((mkRat (30199) 250000), (mkRat (172809) 500000)), ((mkRat (1693) 12500), (mkRat (72477) 250000)), ((mkRat (365243) 1000000), (mkRat (510953) 1000000)), ((mkRat (394593) 1000000), (mkRat (39599) 50000)), ((mkRat (27799) 200000), (mkRat (357831) 1000000)), ((mkRat (862067) 1000000), 1), ((mkRat (16321) 31250), (mkRat (82469) 125000)), ((mkRat (457397) 1000000), (mkRat (82759) 100000)), ((mkRat (843133) 1000000), 1), ((mkRat (437461) 1000000), (mkRat (690179) 1000000)), ((mkRat (661647) 1000000), (mkRat (406773) 500000))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1CutBox14 bittt_node_rmpppmmmmpppmpStage1CutData15 = some bittt_node_rmpppmmmmpppmpStage1CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1CutData16 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 75).take 5
def bittt_node_rmpppmmmmpppmpStage1CutBox16 : Box := [((mkRat (347) 500), (mkRat (766611) 1000000)), ((mkRat (60087) 125000), (mkRat (769893) 1000000)), ((mkRat (30199) 250000), (mkRat (258729) 1000000)), ((mkRat (30199) 250000), (mkRat (172809) 500000)), ((mkRat (137119) 1000000), (mkRat (72477) 250000)), ((mkRat (365243) 1000000), (mkRat (510953) 1000000)), ((mkRat (394593) 1000000), (mkRat (39599) 50000)), ((mkRat (28133) 200000), (mkRat (342801) 1000000)), ((mkRat (862067) 1000000), 1), ((mkRat (16321) 31250), (mkRat (82469) 125000)), ((mkRat (457397) 1000000), (mkRat (82759) 100000)), ((mkRat (843133) 1000000), 1), ((mkRat (437461) 1000000), (mkRat (690179) 1000000)), ((mkRat (664393) 1000000), (mkRat (50633) 62500))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut16_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1CutBox15 bittt_node_rmpppmmmmpppmpStage1CutData16 = some bittt_node_rmpppmmmmpppmpStage1CutBox16 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1CutData17 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 80).take 5
def bittt_node_rmpppmmmmpppmpStage1CutBox17 : Box := [((mkRat (347) 500), (mkRat (766611) 1000000)), ((mkRat (60087) 125000), (mkRat (766611) 1000000)), ((mkRat (30199) 250000), (mkRat (258729) 1000000)), ((mkRat (30199) 250000), (mkRat (172809) 500000)), ((mkRat (137119) 1000000), (mkRat (72477) 250000)), ((mkRat (365243) 1000000), (mkRat (510953) 1000000)), ((mkRat (206427) 500000), (mkRat (785129) 1000000)), ((mkRat (28133) 200000), (mkRat (342801) 1000000)), ((mkRat (862067) 1000000), 1), ((mkRat (16321) 31250), (mkRat (82469) 125000)), ((mkRat (458243) 1000000), (mkRat (82759) 100000)), ((mkRat (843133) 1000000), 1), ((mkRat (109773) 250000), (mkRat (690179) 1000000)), ((mkRat (664393) 1000000), (mkRat (50633) 62500))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut17_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1CutBox16 bittt_node_rmpppmmmmpppmpStage1CutData17 = some bittt_node_rmpppmmmmpppmpStage1CutBox17 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpStage1CutData18 : List Cut := (bittt_node_rmpppmmmmpppmpStage1.coordinate.updates.drop 85).take 1
def bittt_node_rmpppmmmmpppmpStage1CutBox18 : Box := [((mkRat (347) 500), (mkRat (766611) 1000000)), ((mkRat (60087) 125000), (mkRat (766611) 1000000)), ((mkRat (30199) 250000), (mkRat (258729) 1000000)), ((mkRat (30199) 250000), (mkRat (172809) 500000)), ((mkRat (137119) 1000000), (mkRat (72477) 250000)), ((mkRat (365243) 1000000), (mkRat (510953) 1000000)), ((mkRat (206427) 500000), (mkRat (785129) 1000000)), ((mkRat (28133) 200000), (mkRat (342801) 1000000)), ((mkRat (862067) 1000000), 1), ((mkRat (16321) 31250), (mkRat (82469) 125000)), ((mkRat (458243) 1000000), (mkRat (165489) 200000)), ((mkRat (843133) 1000000), 1), ((mkRat (109773) 250000), (mkRat (690179) 1000000)), ((mkRat (664393) 1000000), (mkRat (50633) 62500))]
theorem bittt_node_rmpppmmmmpppmpStage1Cut18_checked : fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1CutBox17 bittt_node_rmpppmmmmpppmpStage1CutData18 = some bittt_node_rmpppmmmmpppmpStage1CutBox18 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1.coordinate.updates = some bittt_node_rmpppmmmmpppmpStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmpStage1CutData1 ++ (bittt_node_rmpppmmmmpppmpStage1CutData2 ++ (bittt_node_rmpppmmmmpppmpStage1CutData3 ++ (bittt_node_rmpppmmmmpppmpStage1CutData4 ++ (bittt_node_rmpppmmmmpppmpStage1CutData5 ++ (bittt_node_rmpppmmmmpppmpStage1CutData6 ++ (bittt_node_rmpppmmmmpppmpStage1CutData7 ++ (bittt_node_rmpppmmmmpppmpStage1CutData8 ++ (bittt_node_rmpppmmmmpppmpStage1CutData9 ++ (bittt_node_rmpppmmmmpppmpStage1CutData10 ++ (bittt_node_rmpppmmmmpppmpStage1CutData11 ++ (bittt_node_rmpppmmmmpppmpStage1CutData12 ++ (bittt_node_rmpppmmmmpppmpStage1CutData13 ++ (bittt_node_rmpppmmmmpppmpStage1CutData14 ++ (bittt_node_rmpppmmmmpppmpStage1CutData15 ++ (bittt_node_rmpppmmmmpppmpStage1CutData16 ++ (bittt_node_rmpppmmmmpppmpStage1CutData17 ++ (bittt_node_rmpppmmmmpppmpStage1CutData18)))))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmpStage1CutBox18 = bittt_node_rmpppmmmmpppmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1Input updates = some bittt_node_rmpppmmmmpppmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage1Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage1Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage1Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage1Cut15_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage1Cut16_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmpStage1Cut17_checked (bittt_node_rmpppmmmmpppmpStage1Cut18_checked)))))))))))))))))))

theorem bittt_node_rmpppmmmmpppmpStage1Coordinate_checked :
    bittt_node_rmpppmmmmpppmpStage1.coordinate.check .bittt bittt_node_rmpppmmmmpppmpStage1Input bittt_node_rmpppmmmmpppmpStage1Facts5 bittt_node_rmpppmmmmpppmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmpStage1Factors_checked bittt_node_rmpppmmmmpppmpStage1Cuts_checked

theorem bittt_node_rmpppmmmmpppmpStage1_checked : bittt_node_rmpppmmmmpppmpStage1.check .bittt bittt_node_rmpppmmmmpppmpStage1Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmpStage1Signs_checked bittt_node_rmpppmmmmpppmpStage1Area_checked (bittt_node_rmpppmmmmpppmpStage1Records_eq ▸ bittt_node_rmpppmmmmpppmpStage1Coordinate_checked)

def bittt_node_rmpppmmmmpppmpEndInput : Box := [((mkRat (347) 500), (mkRat (766611) 1000000)), ((mkRat (60087) 125000), (mkRat (766611) 1000000)), ((mkRat (30199) 250000), (mkRat (258729) 1000000)), ((mkRat (30199) 250000), (mkRat (172809) 500000)), ((mkRat (137119) 1000000), (mkRat (72477) 250000)), ((mkRat (365243) 1000000), (mkRat (510953) 1000000)), ((mkRat (206427) 500000), (mkRat (785129) 1000000)), ((mkRat (28133) 200000), (mkRat (342801) 1000000)), ((mkRat (862067) 1000000), 1), ((mkRat (16321) 31250), (mkRat (82469) 125000)), ((mkRat (458243) 1000000), (mkRat (165489) 200000)), ((mkRat (843133) 1000000), 1), ((mkRat (109773) 250000), (mkRat (690179) 1000000)), ((mkRat (664393) 1000000), (mkRat (50633) 62500))]

def bittt_node_rmpppmmmmpppmpEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmpppmmmmpppmpEndSignData1 : List SignStep := (bittt_node_rmpppmmmmpppmpEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmpEndFacts1 : List SFact := bittt_node_rmpppmmmmpppmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmpEndFacts0
theorem bittt_node_rmpppmmmmpppmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts0 bittt_node_rmpppmmmmpppmpEndSignData1 = some bittt_node_rmpppmmmmpppmpEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpEndSignData2 : List SignStep := (bittt_node_rmpppmmmmpppmpEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmpEndFacts2 : List SFact := bittt_node_rmpppmmmmpppmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmpEndFacts1
theorem bittt_node_rmpppmmmmpppmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts1 bittt_node_rmpppmmmmpppmpEndSignData2 = some bittt_node_rmpppmmmmpppmpEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpEndSignData3 : List SignStep := (bittt_node_rmpppmmmmpppmpEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmpEndFacts3 : List SFact := bittt_node_rmpppmmmmpppmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmpEndFacts2
theorem bittt_node_rmpppmmmmpppmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts2 bittt_node_rmpppmmmmpppmpEndSignData3 = some bittt_node_rmpppmmmmpppmpEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpEndSignData4 : List SignStep := (bittt_node_rmpppmmmmpppmpEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmpEndFacts4 : List SFact := bittt_node_rmpppmmmmpppmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmpEndFacts3
theorem bittt_node_rmpppmmmmpppmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts3 bittt_node_rmpppmmmmpppmpEndSignData4 = some bittt_node_rmpppmmmmpppmpEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmpEndSignData5 : List SignStep := (bittt_node_rmpppmmmmpppmpEnd.signs.drop 32).take 7
def bittt_node_rmpppmmmmpppmpEndFacts5 : List SFact := bittt_node_rmpppmmmmpppmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmpEndFacts4
theorem bittt_node_rmpppmmmmpppmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts4 bittt_node_rmpppmmmmpppmpEndSignData5 = some bittt_node_rmpppmmmmpppmpEndFacts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts0 bittt_node_rmpppmmmmpppmpEnd.signs = some bittt_node_rmpppmmmmpppmpEndFacts5 := by
  let chunks := bittt_node_rmpppmmmmpppmpEndSignData1 ++ (bittt_node_rmpppmmmmpppmpEndSignData2 ++ (bittt_node_rmpppmmmmpppmpEndSignData3 ++ (bittt_node_rmpppmmmmpppmpEndSignData4 ++ (bittt_node_rmpppmmmmpppmpEndSignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts0 steps = some bittt_node_rmpppmmmmpppmpEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmpEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmpEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmpEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmpEndSigns4_checked (bittt_node_rmpppmmmmpppmpEndSigns5_checked)))))

theorem bittt_node_rmpppmmmmpppmpEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndSeeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndSeeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndSeeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndSeeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndSeeds_checked : bittt_node_rmpppmmmmpppmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmpEndSeeds0_checked, bittt_node_rmpppmmmmpppmpEndSeeds1_checked, bittt_node_rmpppmmmmpppmpEndSeeds2_checked, bittt_node_rmpppmmmmpppmpEndSeeds3_checked, bittt_node_rmpppmmmmpppmpEndSeeds4_checked, bittt_node_rmpppmmmmpppmpEndSeeds5_checked, bittt_node_rmpppmmmmpppmpEndSeeds6_checked]

def bittt_node_rmpppmmmmpppmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (47580293) 500000000))⟩,
    ⟨17, true, ((mkRat (299137249) 500000000))⟩,
    ⟨24, true, ((mkRat (60087) 125000))⟩,
    ⟨25, true, ((mkRat (21946356141) 125000000000))⟩,
    ⟨27, true, ((mkRat (980679927) 3906250000))⟩,
    ⟨34, true, ((mkRat (455289300239) 500000000000))⟩,
    ⟨35, true, ((mkRat (72558848267) 250000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨39, true, ((mkRat (485823677509) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (14582060131) 31250000000))⟩,
    ⟨134, true, ((mkRat (36842389259) 125000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (71060817607) 250000000000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (587692425321) 1000000000000))⟩,
    ⟨13, false, ((mkRat (766611) 1000000))⟩,
    ⟨23, false, ((mkRat (198344497419) 1000000000000))⟩,
    ⟨24, false, ((mkRat (766611) 1000000))⟩,
    ⟨34, false, ((mkRat (61588020399) 62500000000))⟩,
    ⟨35, false, ((mkRat (123597393319) 250000000000))⟩,
    ⟨37, false, ((mkRat (138904438667) 250000000000))⟩,
    ⟨47, false, ((mkRat (7319622121) 7812500000))⟩,
    ⟨78, false, ((mkRat (23771015997) 31250000000))⟩,
    ⟨123, false, ((mkRat (32654634633) 62500000000))⟩,
    ⟨134, false, ((mkRat (63013702509) 125000000000))⟩,
    ⟨137, false, ((mkRat (134739) 250000))⟩,
    ⟨147, false, ((mkRat (11417258997) 31250000000))⟩,
    ⟨235, false, ((mkRat (70846654069) 200000000000))⟩,
    ⟨257, false, ((mkRat (534559415701) 1000000000000))⟩,
    ⟨347, false, ((mkRat (29615766939) 62500000000))⟩,
    ⟨457, false, ((mkRat (138131756331) 250000000000))⟩,
    ⟨578, false, ((mkRat (497293974321) 1000000000000))⟩,
    ⟨12, true, ((mkRat (363731) 1000000))⟩,
    ⟨149, false, ((mkRat (179353) 1000000))⟩,
    ⟨135, true, ((mkRat (154999) 1000000))⟩,
    ⟨137, true, ((mkRat (279943) 1000000))⟩,
    ⟨139, true, ((mkRat (210809) 1000000))⟩,
    ⟨136, true, ((mkRat (31941) 200000))⟩,
    ⟨134, true, ((mkRat (74713) 250000))⟩,
    ⟨247, true, ((mkRat (67257) 200000))⟩,
    ⟨49, true, ((mkRat (7873) 25000))⟩,
    ⟨149, true, ((mkRat (113411) 1000000))⟩,
    ⟨79, true, ((mkRat (164473) 500000))⟩,
    ⟨279, true, ((mkRat (10219) 50000))⟩,
    ⟨379, true, ((mkRat (78767) 500000))⟩,
    ⟨789, true, ((mkRat (48223) 500000))⟩,
    ⟨135, true, ((mkRat (178157) 1000000))⟩,
    ⟨56, true, ((mkRat (132959) 1000000))⟩,
    ⟨459, true, ((mkRat (67507) 500000))⟩,
    ⟨245, true, ((mkRat (42551) 200000))⟩,
    ⟨249, true, ((mkRat (148231) 1000000))⟩,
    ⟨189, true, ((mkRat (102479) 1000000))⟩,
    ⟨35, false, ((mkRat (246647) 500000))⟩,
    ⟨16, false, ((mkRat (256953) 500000))⟩,
    ⟨16, true, ((mkRat (321119) 1000000))⟩,
    ⟨24, true, ((mkRat (19253) 40000))⟩,
    ⟨35, true, ((mkRat (318959) 1000000))⟩,
    ⟨49, true, ((mkRat (160507) 500000))⟩,
    ⟨47, true, ((mkRat (9287) 12500))⟩,
    ⟨147, true, ((mkRat (299411) 1000000))⟩,
    ⟨178, true, ((mkRat (11677) 40000))⟩,
    ⟨247, true, ((mkRat (445611) 1000000))⟩,
    ⟨347, true, ((mkRat (171767) 500000))⟩,
    ⟨478, true, ((mkRat (18839) 200000))⟩,
    ⟨345, true, ((mkRat (193861) 500000))⟩,
    ⟨579, true, ((mkRat (155843) 1000000))⟩,
    ⟨469, true, ((mkRat (142977) 1000000))⟩,
    ⟨459, true, ((mkRat (31291) 200000))⟩,
    ⟨15, true, ((mkRat (239) 2500))⟩,
    ⟨136, true, ((mkRat (82213) 500000))⟩,
    ⟨149, true, ((mkRat (23647) 200000))⟩,
    ⟨29, true, ((mkRat (338351) 1000000))⟩,
    ⟨39, true, ((mkRat (109081) 200000))⟩,
    ⟨49, false, ((mkRat (21813) 50000))⟩,
    ⟨79, true, ((mkRat (341409) 1000000))⟩,
    ⟨279, true, ((mkRat (14513) 62500))⟩,
    ⟨379, true, ((mkRat (31741) 200000))⟩,
    ⟨459, false, ((mkRat (61891) 250000))⟩,
    ⟨789, true, ((mkRat (49143) 500000))⟩,
    ⟨49, true, ((mkRat (324529) 1000000))⟩,
    ⟨149, true, ((mkRat (131601) 1000000))⟩,
    ⟨12, true, ((mkRat (36417) 100000))⟩,
    ⟨35, false, ((mkRat (246427) 500000))⟩,
    ⟨47, true, ((mkRat (379469) 500000))⟩,
    ⟨49, true, ((mkRat (68491) 200000))⟩,
    ⟨123, true, ((mkRat (175213) 500000))⟩,
    ⟨147, true, ((mkRat (317601) 1000000))⟩,
    ⟨247, true, ((mkRat (473439) 1000000))⟩,
    ⟨347, true, ((mkRat (68941) 200000))⟩,
    ⟨234, true, ((mkRat (285807) 1000000))⟩,
    ⟨136, true, ((mkRat (164573) 1000000))⟩,
    ⟨134, true, ((mkRat (34289) 100000))⟩,
    ⟨347, true, ((mkRat (3559) 10000))⟩,
    ⟨79, true, ((mkRat (86369) 250000))⟩,
    ⟨279, true, ((mkRat (59823) 250000))⟩,
    ⟨379, true, ((mkRat (94957) 500000))⟩,
    ⟨789, true, ((mkRat (101361) 1000000))⟩,
    ⟨135, true, ((mkRat (93411) 500000))⟩,
    ⟨57, true, ((mkRat (3281) 12500))⟩,
    ⟨56, true, ((mkRat (2763) 20000))⟩,
    ⟨245, true, ((mkRat (5571) 25000))⟩,
    ⟨139, true, ((mkRat (131561) 500000))⟩,
    ⟨249, true, ((mkRat (32739) 200000))⟩,
    ⟨189, true, ((mkRat (21327) 200000))⟩,
    ⟨35, false, ((mkRat (484189) 1000000))⟩,
    ⟨16, false, ((mkRat (254519) 500000))⟩,
    ⟨16, true, ((mkRat (1307) 4000))⟩,
    ⟨24, true, ((mkRat (49141) 100000))⟩,
    ⟨37, true, ((mkRat (164783) 500000))⟩,
    ⟨35, true, ((mkRat (6483) 20000))⟩,
    ⟨47, true, ((mkRat (780931) 1000000))⟩,
    ⟨247, true, ((mkRat (495987) 1000000))⟩,
    ⟨347, true, ((mkRat (187957) 500000))⟩,
    ⟨345, true, ((mkRat (401727) 1000000))⟩,
    ⟨457, true, ((mkRat (87557) 200000))⟩,
    ⟨579, true, ((mkRat (166613) 1000000))⟩,
    ⟨469, true, ((mkRat (75617) 500000))⟩,
    ⟨459, true, ((mkRat (17381) 100000))⟩,
    ⟨15, true, ((mkRat (9609) 100000))⟩,
    ⟨136, true, ((mkRat (84591) 500000))⟩,
    ⟨35, false, ((mkRat (482301) 1000000))⟩,
    ⟨25, true, ((mkRat (44221) 250000))⟩,
    ⟨135, false, ((mkRat (310579) 1000000))⟩,
    ⟨39, true, ((mkRat (142557) 250000))⟩,
    ⟨279, true, ((mkRat (30629) 125000))⟩,
    ⟨149, true, ((mkRat (135003) 1000000))⟩,
    ⟨12, true, ((mkRat (182987) 500000))⟩,
    ⟨24, true, ((mkRat (123181) 250000))⟩,
    ⟨47, true, ((mkRat (158653) 200000))⟩,
    ⟨49, true, ((mkRat (35981) 100000))⟩,
    ⟨123, true, ((mkRat (177591) 500000))⟩,
    ⟨147, true, ((mkRat (321003) 1000000))⟩,
    ⟨247, true, ((mkRat (501727) 1000000))⟩,
    ⟨136, true, ((mkRat (33969) 200000))⟩,
    ⟨234, true, ((mkRat (306901) 1000000))⟩,
    ⟨124, true, ((mkRat (109309) 500000))⟩,
    ⟨134, true, ((mkRat (174647) 500000))⟩,
    ⟨25, true, ((mkRat (183383) 1000000))⟩,
    ⟨79, true, ((mkRat (177107) 500000))⟩,
    ⟨279, true, ((mkRat (246493) 1000000))⟩,
    ⟨379, true, ((mkRat (49267) 250000))⟩,
    ⟨789, true, ((mkRat (25879) 250000))⟩,
    ⟨135, true, ((mkRat (187399) 1000000))⟩,
    ⟨57, true, ((mkRat (132249) 500000))⟩,
    ⟨127, true, ((mkRat (498653) 1000000))⟩,
    ⟨56, true, ((mkRat (27879) 200000))⟩,
    ⟨157, true, ((mkRat (109309) 500000))⟩,
    ⟨245, true, ((mkRat (227867) 1000000))⟩,
    ⟨139, true, ((mkRat (137159) 500000))⟩,
    ⟨249, true, ((mkRat (170629) 1000000))⟩,
    ⟨189, true, ((mkRat (108251) 1000000))⟩,
    ⟨16, false, ((mkRat (251883) 500000))⟩,
    ⟨16, true, ((mkRat (65697) 200000))⟩,
    ⟨24, true, ((mkRat (2017) 4000))⟩,
    ⟨37, true, ((mkRat (17479) 50000))⟩,
    ⟨35, true, ((mkRat (65079) 200000))⟩,
    ⟨47, true, ((mkRat (50439) 62500))⟩,
    ⟨247, true, ((mkRat (255061) 500000))⟩,
    ⟨347, true, ((mkRat (95767) 250000))⟩,
    ⟨345, true, ((mkRat (207829) 500000))⟩,
    ⟨457, true, ((mkRat (44759) 100000))⟩,
    ⟨579, true, ((mkRat (84949) 500000))⟩,
    ⟨469, true, ((mkRat (19651) 125000))⟩,
    ⟨459, true, ((mkRat (180739) 1000000))⟩,
    ⟨15, true, ((mkRat (96207) 1000000))⟩,
    ⟨35, false, ((mkRat (476751) 1000000))⟩,
    ⟨136, true, ((mkRat (85967) 500000))⟩,
    ⟨469, true, ((mkRat (81081) 500000))⟩,
    ⟨35, false, ((mkRat (471989) 1000000))⟩,
    ⟨135, false, ((mkRat (306827) 1000000))⟩,
    ⟨39, true, ((mkRat (580053) 1000000))⟩,
    ⟨79, true, ((mkRat (357717) 1000000))⟩,
    ⟨279, true, ((mkRat (128391) 500000))⟩,
    ⟨149, true, ((mkRat (135639) 1000000))⟩,
    ⟨12, true, ((mkRat (37259) 100000))⟩,
    ⟨47, true, ((mkRat (810527) 1000000))⟩,
    ⟨49, true, ((mkRat (366739) 1000000))⟩,
    ⟨123, true, ((mkRat (178967) 500000))⟩,
    ⟨147, true, ((mkRat (321639) 1000000))⟩,
    ⟨247, true, ((mkRat (520411) 1000000))⟩,
    ⟨17, true, ((mkRat (603827) 1000000))⟩,
    ⟨136, true, ((mkRat (173669) 1000000))⟩,
    ⟨234, true, ((mkRat (314677) 1000000))⟩,
    ⟨124, true, ((mkRat (56191) 250000))⟩,
    ⟨134, true, ((mkRat (350623) 1000000))⟩,
    ⟨25, true, ((mkRat (186109) 1000000))⟩,
    ⟨79, true, ((mkRat (180011) 500000))⟩,
    ⟨279, true, ((mkRat (259401) 1000000))⟩,
    ⟨379, true, ((mkRat (200401) 1000000))⟩,
    ⟨789, true, ((mkRat (52177) 500000))⟩,
    ⟨135, true, ((mkRat (187733) 1000000))⟩,
    ⟨57, true, ((mkRat (264889) 1000000))⟩,
    ⟨127, true, ((mkRat (129747) 250000))⟩,
    ⟨56, true, ((mkRat (70397) 500000))⟩,
    ⟨157, true, ((mkRat (224807) 1000000))⟩,
    ⟨245, true, ((mkRat (229431) 1000000))⟩,
    ⟨139, true, ((mkRat (3487) 12500))⟩,
    ⟨249, true, ((mkRat (174723) 1000000))⟩,
    ⟨16, false, ((mkRat (249971) 500000))⟩,
    ⟨24, true, ((mkRat (25427) 50000))⟩,
    ⟨37, true, ((mkRat (178367) 500000))⟩,
    ⟨35, true, ((mkRat (163397) 500000))⟩,
    ⟨47, true, ((mkRat (819761) 1000000))⟩,
    ⟨79, false, ((mkRat (477173) 1000000))⟩,
    ⟨247, true, ((mkRat (131781) 250000))⟩,
    ⟨347, true, ((mkRat (386401) 1000000))⟩,
    ⟨345, true, ((mkRat (420359) 1000000))⟩,
    ⟨457, true, ((mkRat (451749) 1000000))⟩,
    ⟨459, true, ((mkRat (45933) 250000))⟩,
    ⟨15, true, ((mkRat (96339) 1000000))⟩,
    ⟨136, true, ((mkRat (34747) 200000))⟩,
    ⟨469, true, ((mkRat (82407) 500000))⟩,
    ⟨35, false, ((mkRat (233807) 500000))⟩,
    ⟨135, false, ((mkRat (152777) 500000))⟩,
    ⟨39, true, ((mkRat (116713) 200000))⟩,
    ⟨79, true, ((mkRat (90593) 250000))⟩,
    ⟨279, true, ((mkRat (133143) 500000))⟩,
    ⟨579, true, ((mkRat (21527) 125000))⟩,
    ⟨149, true, ((mkRat (67879) 500000))⟩,
    ⟨12, true, ((mkRat (46931) 125000))⟩,
    ⟨47, true, ((mkRat (822111) 1000000))⟩,
    ⟨49, true, ((mkRat (92433) 250000))⟩,
    ⟨123, true, ((mkRat (71947) 200000))⟩,
    ⟨147, true, ((mkRat (160879) 500000))⟩,
    ⟨247, true, ((mkRat (534009) 1000000))⟩,
    ⟨17, true, ((mkRat (612661) 1000000))⟩,
    ⟨234, true, ((mkRat (318627) 1000000))⟩,
    ⟨136, true, ((mkRat (548) 3125))⟩,
    ⟨124, true, ((mkRat (227651) 1000000))⟩,
    ⟨134, true, ((mkRat (351069) 1000000))⟩,
    ⟨149, true, ((mkRat (68103) 500000))⟩,
    ⟨25, true, ((mkRat (187431) 1000000))⟩,
    ⟨79, true, ((mkRat (365219) 1000000))⟩,
    ⟨279, true, ((mkRat (268039) 1000000))⟩,
    ⟨379, true, ((mkRat (202257) 1000000))⟩,
    ⟨135, true, ((mkRat (11747) 62500))⟩,
    ⟨57, true, ((mkRat (265019) 1000000))⟩,
    ⟨127, true, ((mkRat (132439) 250000))⟩,
    ⟨56, true, ((mkRat (8847) 62500))⟩,
    ⟨157, true, ((mkRat (228249) 1000000))⟩,
    ⟨245, true, ((mkRat (46029) 200000))⟩,
    ⟨257, true, ((mkRat (389577) 1000000))⟩,
    ⟨249, true, ((mkRat (176989) 1000000))⟩,
    ⟨134, true, ((mkRat (88037) 250000))⟩,
    ⟨16, false, ((mkRat (498251) 1000000))⟩,
    ⟨24, true, ((mkRat (31911) 62500))⟩,
    ⟨37, true, ((mkRat (360067) 1000000))⟩,
    ⟨35, true, ((mkRat (5118) 15625))⟩,
    ⟨47, true, ((mkRat (827951) 1000000))⟩,
    ⟨79, false, ((mkRat (23709) 50000))⟩,
    ⟨147, true, ((mkRat (161103) 500000))⟩,
    ⟨247, true, ((mkRat (134507) 250000))⟩,
    ⟨347, true, ((mkRat (388257) 1000000))⟩,
    ⟨345, true, ((mkRat (422991) 1000000))⟩,
    ⟨457, true, ((mkRat (454501) 1000000))⟩,
    ⟨459, true, ((mkRat (7413) 40000))⟩,
    ⟨15, true, ((mkRat (96411) 1000000))⟩,
    ⟨136, true, ((mkRat (43851) 250000))⟩,
    ⟨469, true, ((mkRat (83199) 500000))⟩,
    ⟨35, false, ((mkRat (5809) 12500))⟩,
    ⟨149, true, ((mkRat (136383) 1000000))⟩,
    ⟨39, true, ((mkRat (585201) 1000000))⟩,
    ⟨79, true, ((mkRat (183353) 500000))⟩,
    ⟨279, true, ((mkRat (271803) 1000000))⟩,
    ⟨159, true, ((mkRat (6909) 50000))⟩,
    ⟨259, true, ((mkRat (16939) 62500))⟩,
    ⟨12, true, ((mkRat (188421) 500000))⟩,
    ⟨19, true, ((mkRat (327591) 1000000))⟩,
    ⟨47, true, ((mkRat (414719) 500000))⟩,
    ⟨49, true, ((mkRat (14853) 40000))⟩,
    ⟨123, true, ((mkRat (90351) 250000))⟩,
    ⟨147, true, ((mkRat (322383) 1000000))⟩,
    ⟨247, true, ((mkRat (16931) 31250))⟩,
    ⟨17, true, ((mkRat (123627) 200000))⟩,
    ⟨234, true, ((mkRat (161407) 500000))⟩,
    ⟨136, true, ((mkRat (11031) 62500))⟩,
    ⟨124, true, ((mkRat (28683) 125000))⟩,
    ⟨25, true, ((mkRat (188269) 1000000))⟩,
    ⟨79, true, ((mkRat (184239) 500000))⟩,
    ⟨279, true, ((mkRat (272761) 1000000))⟩,
    ⟨149, true, ((mkRat (137077) 1000000))⟩,
    ⟨379, true, ((mkRat (203301) 1000000))⟩,
    ⟨135, true, ((mkRat (94077) 500000))⟩,
    ⟨57, true, ((mkRat (13269) 50000))⟩,
    ⟨127, true, ((mkRat (134131) 250000))⟩,
    ⟨56, true, ((mkRat (28387) 200000))⟩,
    ⟨157, true, ((mkRat (230341) 1000000))⟩,
    ⟨245, true, ((mkRat (115397) 500000))⟩,
    ⟨257, true, ((mkRat (7867) 20000))⟩,
    ⟨249, true, ((mkRat (44649) 250000))⟩,
    ⟨134, true, ((mkRat (14183) 40000))⟩,
    ⟨16, false, ((mkRat (99423) 200000))⟩,
    ⟨24, true, ((mkRat (512063) 1000000))⟩,
    ⟨37, true, ((mkRat (361923) 1000000))⟩,
    ⟨35, true, ((mkRat (65587) 200000))⟩,
    ⟨47, true, ((mkRat (832803) 1000000))⟩,
    ⟨79, false, ((mkRat (472587) 1000000))⟩,
    ⟨147, true, ((mkRat (323077) 1000000))⟩,
    ⟨247, true, ((mkRat (544357) 1000000))⟩,
    ⟨347, true, ((mkRat (389301) 1000000))⟩,
    ⟨345, true, ((mkRat (213) 500))⟩,
    ⟨457, true, ((mkRat (45651) 100000))⟩,
    ⟨459, true, ((mkRat (93293) 500000))⟩,
    ⟨15, true, ((mkRat (96447) 1000000))⟩,
    ⟨136, true, ((mkRat (176537) 1000000))⟩,
    ⟨469, true, ((mkRat (167427) 1000000))⟩,
    ⟨35, false, ((mkRat (462607) 1000000))⟩,
    ⟨149, true, ((mkRat (34319) 250000))⟩,
    ⟨39, true, ((mkRat (9158) 15625))⟩,
    ⟨79, true, ((mkRat (184667) 500000))⟩,
    ⟨279, true, ((mkRat (275137) 1000000))⟩,
    ⟨159, true, ((mkRat (13863) 100000))⟩,
    ⟨259, true, ((mkRat (136079) 500000))⟩,
    ⟨12, true, ((mkRat (94429) 250000))⟩,
    ⟨19, true, ((mkRat (328077) 1000000))⟩,
    ⟨47, true, ((mkRat (833659) 1000000))⟩,
    ⟨49, true, ((mkRat (186293) 500000))⟩,
    ⟨123, true, ((mkRat (362537) 1000000))⟩,
    ⟨147, true, ((mkRat (80819) 250000))⟩,
    ⟨247, true, ((mkRat (546733) 1000000))⟩,
    ⟨17, true, ((mkRat (621283) 1000000))⟩,
    ⟨234, true, ((mkRat (162753) 500000))⟩,
    ⟨136, true, ((mkRat (177343) 1000000))⟩,
    ⟨124, true, ((mkRat (115477) 500000))⟩,
    ⟨25, true, ((mkRat (188939) 1000000))⟩,
    ⟨79, true, ((mkRat (370353) 1000000))⟩,
    ⟨279, true, ((mkRat (275741) 1000000))⟩,
    ⟨149, true, ((mkRat (68941) 500000))⟩,
    ⟨379, true, ((mkRat (40779) 200000))⟩,
    ⟨135, true, ((mkRat (47073) 250000))⟩,
    ⟨57, true, ((mkRat (132931) 500000))⟩,
    ⟨127, true, ((mkRat (108151) 200000))⟩,
    ⟨56, true, ((mkRat (142159) 1000000))⟩,
    ⟨157, true, ((mkRat (46311) 200000))⟩,
    ⟨245, true, ((mkRat (2317) 10000))⟩,
    ⟨257, true, ((mkRat (395777) 1000000))⟩,
    ⟨249, true, ((mkRat (8983) 50000))⟩,
    ⟨134, true, ((mkRat (22243) 62500))⟩,
    ⟨16, false, ((mkRat (124067) 250000))⟩,
    ⟨24, true, ((mkRat (513639) 1000000))⟩,
    ⟨37, true, ((mkRat (362967) 1000000))⟩,
    ⟨35, true, ((mkRat (328159) 1000000))⟩,
    ⟨47, true, ((mkRat (835939) 1000000))⟩,
    ⟨79, false, ((mkRat (235663) 500000))⟩,
    ⟨147, true, ((mkRat (161941) 500000))⟩,
    ⟨247, true, ((mkRat (548401) 1000000))⟩,
    ⟨347, true, ((mkRat (77979) 200000))⟩,
    ⟨345, true, ((mkRat (427859) 1000000))⟩,
    ⟨457, true, ((mkRat (114489) 250000))⟩,
    ⟨459, true, ((mkRat (187607) 1000000))⟩,
    ⟨15, true, ((mkRat (24117) 250000))⟩,
    ⟨136, true, ((mkRat (177371) 1000000))⟩,
    ⟨469, true, ((mkRat (6729) 40000))⟩,
    ⟨35, false, ((mkRat (230543) 500000))⟩,
    ⟨149, true, ((mkRat (138031) 1000000))⟩,
    ⟨39, true, ((mkRat (9166) 15625))⟩,
    ⟨79, true, ((mkRat (185467) 500000))⟩,
    ⟨279, true, ((mkRat (277243) 1000000))⟩,
    ⟨159, true, ((mkRat (27779) 200000))⟩,
    ⟨259, true, ((mkRat (54637) 200000))⟩,
    ⟨12, true, ((mkRat (378407) 1000000))⟩,
    ⟨19, true, ((mkRat (328363) 1000000))⟩,
    ⟨47, true, ((mkRat (20913) 25000))⟩,
    ⟨49, true, ((mkRat (373607) 1000000))⟩,
    ⟨123, true, ((mkRat (363371) 1000000))⟩,
    ⟨147, true, ((mkRat (324031) 1000000))⟩,
    ⟨247, true, ((mkRat (549903) 1000000))⟩,
    ⟨17, true, ((mkRat (623397) 1000000))⟩,
    ⟨234, true, ((mkRat (163659) 500000))⟩,
    ⟨136, true, ((mkRat (44489) 250000))⟩,
    ⟨124, true, ((mkRat (116113) 500000))⟩,
    ⟨25, true, ((mkRat (37933) 200000))⟩,
    ⟨79, true, ((mkRat (18581) 50000))⟩,
    ⟨279, true, ((mkRat (2221) 8000))⟩,
    ⟨149, true, ((mkRat (138509) 1000000))⟩,
    ⟨379, true, ((mkRat (102137) 500000))⟩,
    ⟨135, true, ((mkRat (188393) 1000000))⟩,
    ⟨57, true, ((mkRat (33283) 125000))⟩,
    ⟨127, true, ((mkRat (54373) 100000))⟩,
    ⟨56, true, ((mkRat (71161) 500000))⟩,
    ⟨157, true, ((mkRat (232353) 1000000))⟩,
    ⟨245, true, ((mkRat (5809) 25000))⟩,
    ⟨257, true, ((mkRat (397477) 1000000))⟩,
    ⟨249, true, ((mkRat (90213) 500000))⟩,
    ⟨134, true, ((mkRat (178457) 500000))⟩,
    ⟨16, false, ((mkRat (99131) 200000))⟩,
    ⟨37, true, ((mkRat (363561) 1000000))⟩,
    ⟨35, true, ((mkRat (164161) 500000))⟩,
    ⟨47, true, ((mkRat (838227) 1000000))⟩,
    ⟨79, false, ((mkRat (94061) 200000))⟩,
    ⟨147, true, ((mkRat (324509) 1000000))⟩,
    ⟨247, true, ((mkRat (551051) 1000000))⟩,
    ⟨347, true, ((mkRat (195137) 500000))⟩,
    ⟨345, true, ((mkRat (26823) 62500))⟩,
    ⟨457, true, ((mkRat (459029) 1000000))⟩,
    ⟨459, true, ((mkRat (47101) 250000))⟩,
    ⟨15, true, ((mkRat (96483) 1000000))⟩,
    ⟨136, true, ((mkRat (22247) 125000))⟩,
    ⟨469, true, ((mkRat (4221) 25000))⟩,
    ⟨35, false, ((mkRat (459957) 1000000))⟩,
    ⟨149, true, ((mkRat (69317) 500000))⟩,
    ⟨39, true, ((mkRat (146729) 250000))⟩,
    ⟨79, true, ((mkRat (186027) 500000))⟩,
    ⟨279, true, ((mkRat (11147) 40000))⟩,
    ⟨159, true, ((mkRat (2173) 15625))⟩,
    ⟨259, true, ((mkRat (856) 3125))⟩,
    ⟨12, true, ((mkRat (94787) 250000))⟩,
    ⟨19, true, ((mkRat (65711) 200000))⟩,
    ⟨47, true, ((mkRat (838661) 1000000))⟩,
    ⟨49, true, ((mkRat (93601) 250000))⟩,
    ⟨123, true, ((mkRat (45497) 125000))⟩,
    ⟨147, true, ((mkRat (162317) 500000))⟩,
    ⟨247, true, ((mkRat (552101) 1000000))⟩,
    ⟨17, true, ((mkRat (624961) 1000000))⟩,
    ⟨234, true, ((mkRat (16429) 50000))⟩,
    ⟨136, true, ((mkRat (178413) 1000000))⟩,
    ⟨25, true, ((mkRat (190189) 1000000))⟩,
    ⟨79, true, ((mkRat (372563) 1000000))⟩,
    ⟨149, true, ((mkRat (27801) 200000))⟩,
    ⟨379, true, ((mkRat (204537) 1000000))⟩,
    ⟨135, true, ((mkRat (94233) 500000))⟩,
    ⟨57, true, ((mkRat (53317) 200000))⟩,
    ⟨56, true, ((mkRat (142483) 1000000))⟩,
    ⟨157, true, ((mkRat (232923) 1000000))⟩,
    ⟨139, true, ((mkRat (2857) 10000))⟩,
    ⟨134, true, ((mkRat (357741) 1000000))⟩,
    ⟨16, false, ((mkRat (247599) 500000))⟩,
    ⟨37, true, ((mkRat (18197) 50000))⟩,
    ⟨35, true, ((mkRat (328483) 1000000))⟩,
    ⟨47, true, ((mkRat (839967) 1000000))⟩,
    ⟨79, false, ((mkRat (117377) 250000))⟩,
    ⟨147, true, ((mkRat (65001) 200000))⟩,
    ⟨347, true, ((mkRat (390537) 1000000))⟩,
    ⟨345, true, ((mkRat (107529) 250000))⟩,
    ⟨457, true, ((mkRat (114963) 250000))⟩,
    ⟨459, true, ((mkRat (94513) 500000))⟩,
    ⟨15, true, ((mkRat (96499) 1000000))⟩,
    ⟨136, true, ((mkRat (44607) 250000))⟩,
    ⟨469, true, ((mkRat (169313) 1000000))⟩,
    ⟨35, false, ((mkRat (114773) 250000))⟩,
    ⟨149, true, ((mkRat (34777) 250000))⟩,
    ⟨135, false, ((mkRat (1513) 5000))⟩,
    ⟨39, true, ((mkRat (293551) 500000))⟩,
    ⟨79, true, ((mkRat (74579) 200000))⟩,
    ⟨159, true, ((mkRat (69599) 500000))⟩,
    ⟨12, true, ((mkRat (47461) 125000))⟩,
    ⟨19, true, ((mkRat (328697) 1000000))⟩,
    ⟨47, true, ((mkRat (840299) 1000000))⟩,
    ⟨49, true, ((mkRat (187513) 500000))⟩,
    ⟨123, true, ((mkRat (91107) 250000))⟩,
    ⟨17, true, ((mkRat (12523) 20000))⟩,
    ⟨136, true, ((mkRat (44691) 250000))⟩,
    ⟨79, true, ((mkRat (186641) 500000))⟩,
    ⟨149, true, ((mkRat (139393) 1000000))⟩,
    ⟨379, true, ((mkRat (20473) 100000))⟩,
    ⟨125, false, ((mkRat (189043) 1000000))⟩,
    ⟨56, true, ((mkRat (142607) 1000000))⟩,
    ⟨16, false, ((mkRat (494847) 1000000))⟩,
    ⟨147, true, ((mkRat (325393) 1000000))⟩,
    ⟨347, true, ((mkRat (39073) 100000))⟩,
    ⟨459, true, ((mkRat (189511) 1000000))⟩,
    ⟨45, false, ((mkRat (153749) 1000000))⟩]
theorem bittt_node_rmpppmmmmpppmpEndRecords_eq : bittt_node_rmpppmmmmpppmpEndRecords = bittt_node_rmpppmmmmpppmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmpEndArea0_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea1_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea2_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea3_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea4_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea5_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea6_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea7_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea8_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea9_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea10_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea11_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea12_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea13_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea14_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea15_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea16_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea17_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea18_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea19_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea20_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea21_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea22_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea23_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea24_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea25_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea26_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea27_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea28_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea29_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea30_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea31_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (372,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea32_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (384,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea33_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (396,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea34_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (408,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea35_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 bittt_node_rmpppmmmmpppmpEndRecords (420,10) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmpEndArea_checked :
    bittt_node_rmpppmmmmpppmpEnd.area.check .bittt bittt_node_rmpppmmmmpppmpEndInput bittt_node_rmpppmmmmpppmpEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 10)] bittt_node_rmpppmmmmpppmpEndRecords_eq (by decide +kernel) bittt_node_rmpppmmmmpppmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmpEndArea0_checked, bittt_node_rmpppmmmmpppmpEndArea1_checked, bittt_node_rmpppmmmmpppmpEndArea2_checked, bittt_node_rmpppmmmmpppmpEndArea3_checked, bittt_node_rmpppmmmmpppmpEndArea4_checked, bittt_node_rmpppmmmmpppmpEndArea5_checked, bittt_node_rmpppmmmmpppmpEndArea6_checked, bittt_node_rmpppmmmmpppmpEndArea7_checked, bittt_node_rmpppmmmmpppmpEndArea8_checked, bittt_node_rmpppmmmmpppmpEndArea9_checked, bittt_node_rmpppmmmmpppmpEndArea10_checked, bittt_node_rmpppmmmmpppmpEndArea11_checked, bittt_node_rmpppmmmmpppmpEndArea12_checked, bittt_node_rmpppmmmmpppmpEndArea13_checked, bittt_node_rmpppmmmmpppmpEndArea14_checked, bittt_node_rmpppmmmmpppmpEndArea15_checked, bittt_node_rmpppmmmmpppmpEndArea16_checked, bittt_node_rmpppmmmmpppmpEndArea17_checked, bittt_node_rmpppmmmmpppmpEndArea18_checked, bittt_node_rmpppmmmmpppmpEndArea19_checked, bittt_node_rmpppmmmmpppmpEndArea20_checked, bittt_node_rmpppmmmmpppmpEndArea21_checked, bittt_node_rmpppmmmmpppmpEndArea22_checked, bittt_node_rmpppmmmmpppmpEndArea23_checked, bittt_node_rmpppmmmmpppmpEndArea24_checked, bittt_node_rmpppmmmmpppmpEndArea25_checked, bittt_node_rmpppmmmmpppmpEndArea26_checked, bittt_node_rmpppmmmmpppmpEndArea27_checked, bittt_node_rmpppmmmmpppmpEndArea28_checked, bittt_node_rmpppmmmmpppmpEndArea29_checked, bittt_node_rmpppmmmmpppmpEndArea30_checked, bittt_node_rmpppmmmmpppmpEndArea31_checked, bittt_node_rmpppmmmmpppmpEndArea32_checked, bittt_node_rmpppmmmmpppmpEndArea33_checked, bittt_node_rmpppmmmmpppmpEndArea34_checked, bittt_node_rmpppmmmmpppmpEndArea35_checked]

theorem bittt_node_rmpppmmmmpppmpEnd_checked : bittt_node_rmpppmmmmpppmpEnd.check .bittt bittt_node_rmpppmmmmpppmpEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rmpppmmmmpppmpEndSigns_checked bittt_node_rmpppmmmmpppmpEndArea_checked
  rw [← bittt_node_rmpppmmmmpppmpEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmmmpppmp : Branch :=
  .refine bittt_node_rmpppmmmmpppmpStage0 (.refine bittt_node_rmpppmmmmpppmpStage1 (.weighted bittt_node_rmpppmmmmpppmpEnd))

theorem bittt_node_rmpppmmmmpppmp_checked : bittt_node_rmpppmmmmpppmp.check .bittt [((mkRat (347) 500), 1), ((mkRat (302993) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295659) 1000000), (mkRat (907) 1000)), ((mkRat (7531) 62500), (mkRat (125693) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (340901) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  change bittt_node_rmpppmmmmpppmpStage0.check .bittt bittt_node_rmpppmmmmpppmpStage0Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) && (bittt_node_rmpppmmmmpppmpStage1.check .bittt bittt_node_rmpppmmmmpppmpStage1Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) && (bittt_node_rmpppmmmmpppmpEnd.check .bittt bittt_node_rmpppmmmmpppmpEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true
  rw [bittt_node_rmpppmmmmpppmpStage0_checked, bittt_node_rmpppmmmmpppmpStage1_checked, bittt_node_rmpppmmmmpppmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
