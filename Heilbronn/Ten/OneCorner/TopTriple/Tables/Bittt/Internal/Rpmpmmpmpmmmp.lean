module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpmpmmmp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmpmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-34384565163) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 5) false ((mkRat (3376584877) 45350000000)),
    .box (0, 4, 9) false ((mkRat (-48727011741) 113375000000)),
    .box (1, 2, 9) true ((mkRat (-1461) 40000)),
    .box (1, 8, 9) false ((mkRat (231972273) 2500000000)),
    .box (2, 4, 9) false ((mkRat (20313659119) 226750000000)),
    .box (2, 6, 7) false ((mkRat (16048945681) 200000000000)),
    .box (3, 5, 8) false ((mkRat (7905102487) 500000000000)),
    .box (4, 5, 7) true ((mkRat (6051676171) 200000000000)),
    .box (5, 8, 9) false ((mkRat (85372203489) 1000000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(5, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [9], 6, ((5, 6, 7), false)⟩ false ((mkRat (321641887) 500000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (813404077) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (953336227) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (47734427) 50000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (813272341) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (37776600279) 50000000000))),
    (.cap (0, 8, 9) false .box, ((mkRat (724911636059) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (86017754417) 113375000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (77784387157) 113375000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (321641887) 500000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (20146707043) 31250000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [50, 34, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (581337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [4, 11, 5, 10, 54], ⟨areaIndex (0, 3, 5), true, ((mkRat (14971) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [7, 12, 8, 11, 55], ⟨areaIndex (0, 4, 5), true, ((mkRat (124827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 3, 29, 1, 61], ⟨areaIndex (2, 3, 4), true, ((mkRat (74473) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [29, 5, 34, 3, 58], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [26, 63, 35, 3, 57], ⟨areaIndex (0, 4, 6), true, ((mkRat (130521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [29, 18, 34, 8, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (19457) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [30, 17, 34, 13, 31, 16, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (95697) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [36, 17, 67, 10, 37, 16, 51], ⟨areaIndex (5, 8, 9), true, ((mkRat (123877) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [25, 14, 35, 5, 26, 11, 52], ⟨areaIndex (3, 5, 6), true, ((mkRat (1219) 10000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [20, 2, 3, 19, 0, 23, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (22507) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [10, 28, 16, 25, 11, 27, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [6, 34, 17, 28, 8, 32, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (162619) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [70, 62, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (83667) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [33, 65, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (192531) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 50, 65], ⟨areaIndex (0, 8, 9), false, ((mkRat (26451) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [38, 66, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (316521) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [10, 11, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 69], ⟨areaIndex (0, 8, 9), true, ((mkRat (309877) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 70, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (3079) 10000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [29, 33, 73], ⟨areaIndex (3, 4, 7), true, ((mkRat (348619) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 34, 67], ⟨areaIndex (3, 4, 8), true, ((mkRat (42707) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 68], ⟨areaIndex (3, 6, 8), true, ((mkRat (281697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [47, 71, 63, 2, 65, 24, 29], ⟨areaIndex (3, 5, 9), true, ((mkRat (20987) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [48, 26, 66, 74, 46, 47], ⟨areaIndex (0, 2, 6), false, ((mkRat (103439) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [48, 26, 66, 74, 6, 81], ⟨areaIndex (4, 6, 7), true, ((mkRat (27751) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [50, 34, 79, 65, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (27523) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [53, 37, 12, 63, 1, 64, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (99099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [53, 37, 12, 63, 78, 40, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [53, 39, 15, 66, 78, 40, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (117407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [54, 89, 11, 10, 50, 32], ⟨areaIndex (3, 5, 8), false, ((mkRat (707193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [54, 89, 11, 10, 51, 40], ⟨areaIndex (4, 5, 7), false, ((mkRat (177053) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [76, 69, 12, 11, 77, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (142117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [76, 69, 12, 11, 48, 82, 29], ⟨areaIndex (3, 4, 5), false, ((mkRat (651381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 2, 5, true⟩, [56, 26, 22, 21, 19, 88, 71], ⟨areaIndex (2, 5, 6), true, ((mkRat (48071) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [94, 35, 70, 26, 3, 93], ⟨areaIndex (0, 4, 6), true, ((mkRat (69971) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [94, 35, 70, 26, 58, 91], ⟨areaIndex (3, 6, 8), false, ((mkRat (153087) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [58, 67, 34, 29, 48, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (419703) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [59, 43, 33, 84, 82, 36, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (77919) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [59, 43, 33, 84, 83, 42, 90], ⟨areaIndex (6, 8, 9), true, ((mkRat (124261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [97, 100, 34, 31, 50, 14], ⟨areaIndex (0, 8, 9), false, ((mkRat (324819) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [92, 41, 86, 35, 58, 91, 32], ⟨areaIndex (3, 6, 8), false, ((mkRat (76027) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [60, 42, 38, 35, 73, 43, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (51521) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [38, 96, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (162971) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [10, 11, 89], ⟨areaIndex (0, 7, 8), true, ((mkRat (352221) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 34, 99], ⟨areaIndex (3, 4, 8), true, ((mkRat (170919) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [33, 84, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (58187) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [33, 31, 103], ⟨areaIndex (3, 6, 7), true, ((mkRat (144521) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 100], ⟨areaIndex (3, 6, 8), true, ((mkRat (310261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 10, 75, 93, 51], ⟨areaIndex (0, 3, 5), true, ((mkRat (138959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [104, 12, 8, 11, 101], ⟨areaIndex (0, 4, 5), true, ((mkRat (146011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 3, 29, 1, 87], ⟨areaIndex (2, 3, 4), true, ((mkRat (157301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [26, 111, 35, 3, 94], ⟨areaIndex (0, 4, 6), true, ((mkRat (70249) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [29, 79, 34, 8, 87], ⟨areaIndex (4, 8, 9), true, ((mkRat (42401) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [36, 17, 114, 10, 37, 105, 51], ⟨areaIndex (5, 8, 9), true, ((mkRat (73317) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [80, 14, 35, 5, 26, 11, 52], ⟨areaIndex (3, 5, 6), true, ((mkRat (31301) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [116, 105, 108, 11, 107, 14, 50], ⟨areaIndex (5, 6, 7), true, ((mkRat (25709) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [20, 2, 3, 19, 0, 88, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (56551) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [10, 106, 105, 80, 11, 81, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (174167) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [6, 34, 17, 106, 8, 32, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (168749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [116, 110, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (357163) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [38, 113, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (163249) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [10, 11, 119], ⟨areaIndex (0, 7, 8), true, ((mkRat (360167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 115], ⟨areaIndex (0, 8, 9), true, ((mkRat (166317) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 116, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (77801) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [29, 33, 120], ⟨areaIndex (3, 4, 7), true, ((mkRat (354749) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 34, 114], ⟨areaIndex (3, 4, 8), true, ((mkRat (88901) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [85, 95, 9, 2, 65, 24, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (52661) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [48, 26, 113, 121, 46, 47], ⟨areaIndex (0, 2, 6), false, ((mkRat (410749) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [48, 26, 113, 121, 6, 126], ⟨areaIndex (4, 6, 7), true, ((mkRat (115381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [50, 34, 124, 65, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (527703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [98, 37, 12, 111, 1, 112, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (25031) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [98, 37, 12, 111, 123, 40, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (909) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [98, 39, 15, 113, 123, 40, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (613) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [101, 115, 12, 11, 122, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (146091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [101, 115, 12, 11, 48, 127, 29], ⟨areaIndex (3, 4, 5), false, ((mkRat (321647) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 2, 5, true⟩, [56, 26, 22, 21, 19, 132, 118], ⟨areaIndex (2, 5, 6), true, ((mkRat (96337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [136, 35, 116, 26, 3, 135], ⟨areaIndex (0, 4, 6), true, ((mkRat (35569) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [59, 43, 33, 128, 109, 42, 134], ⟨areaIndex (6, 8, 9), true, ((mkRat (25851) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [102, 139, 34, 31, 50, 14], ⟨areaIndex (0, 8, 9), false, ((mkRat (323787) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [92, 117, 130, 35, 58, 91, 32], ⟨areaIndex (3, 6, 8), false, ((mkRat (608163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [60, 42, 38, 35, 120, 43, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (103927) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [38, 138, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (82069) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [10, 11, 133], ⟨areaIndex (0, 7, 8), true, ((mkRat (1839) 5000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [33, 128, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (145661) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [33, 31, 142], ⟨areaIndex (3, 6, 7), true, ((mkRat (289927) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 139], ⟨areaIndex (3, 6, 8), true, ((mkRat (63051) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 10, 75, 135, 51], ⟨areaIndex (0, 3, 5), true, ((mkRat (70281) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [143, 12, 8, 11, 140], ⟨areaIndex (0, 4, 5), true, ((mkRat (36703) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 3, 29, 1, 131], ⟨areaIndex (2, 3, 4), true, ((mkRat (32817) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [26, 149, 35, 3, 136], ⟨areaIndex (0, 4, 6), true, ((mkRat (7119) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [29, 124, 34, 8, 131], ⟨areaIndex (4, 8, 9), true, ((mkRat (180929) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [36, 17, 152, 10, 37, 144, 51], ⟨areaIndex (5, 8, 9), true, ((mkRat (15229) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [125, 14, 35, 5, 26, 11, 52], ⟨areaIndex (3, 5, 6), true, ((mkRat (62791) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [154, 144, 146, 11, 145, 14, 50], ⟨areaIndex (5, 6, 7), true, ((mkRat (1643) 15625))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [20, 2, 3, 19, 0, 132, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (113197) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [10, 127, 144, 125, 11, 126, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (91049) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [6, 34, 17, 127, 8, 32, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (42523) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [154, 148, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (44893) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [38, 151, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (16419) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [10, 11, 157], ⟨areaIndex (0, 7, 8), true, ((mkRat (184049) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 153], ⟨areaIndex (0, 8, 9), true, ((mkRat (33829) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 154, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (155791) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [29, 33, 158], ⟨areaIndex (3, 4, 7), true, ((mkRat (89023) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 34, 152], ⟨areaIndex (3, 4, 8), true, ((mkRat (366929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [129, 137, 9, 2, 65, 24, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (105437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [48, 26, 151, 159, 46, 47], ⟨areaIndex (0, 2, 6), false, ((mkRat (205091) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [48, 26, 151, 159, 6, 164], ⟨areaIndex (4, 6, 7), true, ((mkRat (116247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [50, 34, 162, 65, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (522047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [98, 37, 12, 149, 1, 150, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (807) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [98, 37, 12, 149, 161, 40, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (46109) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [98, 39, 15, 151, 161, 40, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (61739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [140, 153, 12, 11, 160, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (73413) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [140, 153, 12, 11, 48, 165, 29], ⟨areaIndex (3, 4, 5), false, ((mkRat (320279) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 2, 5, true⟩, [56, 26, 22, 21, 19, 170, 156], ⟨areaIndex (2, 5, 6), true, ((mkRat (96441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [174, 35, 154, 26, 3, 173], ⟨areaIndex (0, 4, 6), true, ((mkRat (142991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [174, 35, 154, 26, 165, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (93779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [59, 43, 33, 166, 147, 42, 172], ⟨areaIndex (6, 8, 9), true, ((mkRat (130127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [141, 178, 34, 31, 50, 14], ⟨areaIndex (0, 8, 9), false, ((mkRat (161887) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [92, 155, 168, 35, 58, 91, 32], ⟨areaIndex (3, 6, 8), false, ((mkRat (608153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [60, 42, 177, 35, 158, 43, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (2603) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [177, 176, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (32977) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [10, 11, 171], ⟨areaIndex (0, 7, 8), true, ((mkRat (92609) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [33, 166, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (291437) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [33, 31, 181], ⟨areaIndex (3, 6, 7), true, ((mkRat (7253) 25000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 178], ⟨areaIndex (3, 6, 8), true, ((mkRat (316127) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 177, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (279779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 10, 75, 173, 51], ⟨areaIndex (0, 3, 5), true, ((mkRat (70429) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [182, 12, 8, 11, 179], ⟨areaIndex (0, 4, 5), true, ((mkRat (18379) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 3, 29, 1, 169], ⟨areaIndex (2, 3, 4), true, ((mkRat (165863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [26, 189, 35, 3, 174], ⟨areaIndex (0, 4, 6), true, ((mkRat (143021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [165, 35, 26, 187, 174], ⟨areaIndex (4, 6, 8), true, ((mkRat (23473) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [29, 162, 34, 8, 169], ⟨areaIndex (4, 8, 9), true, ((mkRat (183897) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [187, 17, 193, 10, 37, 183, 51], ⟨areaIndex (5, 8, 9), true, ((mkRat (6137) 40000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [163, 14, 35, 5, 26, 11, 52], ⟨areaIndex (3, 5, 6), true, ((mkRat (201) 1600))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [195, 183, 185, 11, 184, 14, 50], ⟨areaIndex (5, 6, 7), true, ((mkRat (21109) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [20, 2, 3, 19, 0, 170, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (113267) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [6, 34, 17, 165, 8, 32, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (171197) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [195, 188, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (359483) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [192, 191, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (329913) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 194], ⟨areaIndex (0, 8, 9), true, ((mkRat (13577) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 195, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (2493) 8000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [29, 33, 198], ⟨areaIndex (3, 4, 7), true, ((mkRat (357197) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 34, 193], ⟨areaIndex (3, 4, 8), true, ((mkRat (369897) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 192, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (69973) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [167, 175, 9, 2, 65, 24, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (26367) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [48, 26, 191, 199, 46, 47], ⟨areaIndex (0, 2, 6), false, ((mkRat (819977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [48, 26, 191, 199, 6, 203], ⟨areaIndex (4, 6, 7), true, ((mkRat (116637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [50, 34, 201, 65, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (32557) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [98, 37, 12, 189, 1, 190, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (6317) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [98, 37, 12, 189, 183, 40, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (185213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [98, 39, 15, 191, 183, 40, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (123737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [179, 194, 12, 11, 200, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (147053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [179, 194, 12, 11, 48, 204, 29], ⟨areaIndex (3, 4, 5), false, ((mkRat (320059) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 2, 5, true⟩, [56, 26, 22, 21, 19, 210, 197], ⟨areaIndex (2, 5, 6), true, ((mkRat (96473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [214, 35, 195, 26, 3, 213], ⟨areaIndex (0, 4, 6), true, ((mkRat (71561) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [214, 35, 195, 26, 204, 205], ⟨areaIndex (4, 6, 8), true, ((mkRat (18881) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [59, 43, 33, 206, 186, 42, 212], ⟨areaIndex (6, 8, 9), true, ((mkRat (130297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [180, 218, 34, 31, 50, 14], ⟨areaIndex (0, 8, 9), false, ((mkRat (647543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [92, 196, 208, 35, 58, 91, 32], ⟨areaIndex (3, 6, 8), false, ((mkRat (152037) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [217, 216, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (330527) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [10, 11, 211], ⟨areaIndex (0, 7, 8), true, ((mkRat (371213) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 218], ⟨areaIndex (3, 6, 8), true, ((mkRat (316297) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 217, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (56081) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 10, 75, 213, 51], ⟨areaIndex (0, 3, 5), true, ((mkRat (2819) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [221, 12, 8, 11, 219], ⟨areaIndex (0, 4, 5), true, ((mkRat (73571) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 3, 29, 1, 209], ⟨areaIndex (2, 3, 4), true, ((mkRat (10389) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [26, 226, 35, 3, 214], ⟨areaIndex (0, 4, 6), true, ((mkRat (28627) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [204, 35, 26, 224, 214], ⟨areaIndex (4, 6, 8), true, ((mkRat (94479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [29, 201, 34, 8, 209], ⟨areaIndex (4, 8, 9), true, ((mkRat (369) 2000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [224, 17, 230, 10, 37, 222, 51], ⟨areaIndex (5, 8, 9), true, ((mkRat (38443) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [202, 14, 35, 5, 26, 11, 52], ⟨areaIndex (3, 5, 6), true, ((mkRat (12563) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [20, 2, 3, 19, 0, 210, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (56643) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [232, 225, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (17979) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [229, 228, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (165307) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 231], ⟨areaIndex (0, 8, 9), true, ((mkRat (84943) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 232, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (31163) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 34, 230], ⟨areaIndex (3, 4, 8), true, ((mkRat (741) 2000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 229, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (280479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [207, 215, 9, 2, 65, 24, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (52739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [48, 26, 228, 234, 46, 47], ⟨areaIndex (0, 2, 6), false, ((mkRat (204977) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [50, 34, 236, 65, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (104113) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [98, 37, 12, 226, 1, 227, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (12639) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [98, 37, 12, 226, 222, 40, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (185471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [98, 39, 15, 228, 222, 40, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (123823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [219, 231, 12, 11, 235, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (73577) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [219, 231, 12, 11, 48, 238, 29], ⟨areaIndex (3, 4, 5), false, ((mkRat (160007) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 2, 5, true⟩, [56, 26, 22, 21, 19, 243, 233], ⟨areaIndex (2, 5, 6), true, ((mkRat (603) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [247, 35, 232, 26, 3, 246], ⟨areaIndex (0, 4, 6), true, ((mkRat (143157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [247, 35, 232, 26, 238, 239], ⟨areaIndex (4, 6, 8), true, ((mkRat (94591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [59, 43, 33, 240, 223, 42, 245], ⟨areaIndex (6, 8, 9), true, ((mkRat (4073) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [220, 251, 34, 31, 50, 14], ⟨areaIndex (0, 8, 9), false, ((mkRat (32377) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [250, 249, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (82687) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [10, 11, 244], ⟨areaIndex (0, 7, 8), true, ((mkRat (371471) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 251], ⟨areaIndex (3, 6, 8), true, ((mkRat (19771) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 250, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (280591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [253, 12, 8, 11, 252], ⟨areaIndex (0, 4, 5), true, ((mkRat (73587) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 3, 29, 1, 242], ⟨areaIndex (2, 3, 4), true, ((mkRat (33267) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [26, 257, 35, 3, 247], ⟨areaIndex (0, 4, 6), true, ((mkRat (3579) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [238, 35, 26, 256, 247], ⟨areaIndex (4, 6, 8), true, ((mkRat (94607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [29, 236, 34, 8, 242], ⟨areaIndex (4, 8, 9), true, ((mkRat (36937) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [256, 17, 261, 10, 37, 254, 51], ⟨areaIndex (5, 8, 9), true, ((mkRat (153883) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [237, 14, 35, 5, 26, 11, 52], ⟨areaIndex (3, 5, 6), true, ((mkRat (125631) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [260, 259, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (330767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 262], ⟨areaIndex (0, 8, 9), true, ((mkRat (339883) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 34, 261], ⟨areaIndex (3, 4, 8), true, ((mkRat (74137) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 260, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (280607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [241, 248, 9, 2, 65, 24, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (2637) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [50, 34, 265, 65, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (260227) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [98, 37, 12, 257, 1, 258, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (25281) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [98, 37, 12, 257, 254, 40, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (185557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [98, 39, 15, 259, 254, 40, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (30963) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [252, 262, 12, 11, 264, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (147177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [252, 262, 12, 11, 48, 266, 29], ⟨areaIndex (3, 4, 5), false, ((mkRat (16) 25))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [274, 35, 263, 26, 3, 273], ⟨areaIndex (0, 4, 6), true, ((mkRat (71583) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [274, 35, 263, 26, 266, 267], ⟨areaIndex (4, 6, 8), true, ((mkRat (1183) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [59, 43, 33, 268, 255, 42, 272], ⟨areaIndex (6, 8, 9), true, ((mkRat (65173) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [276, 275, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (165403) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [10, 11, 271], ⟨areaIndex (0, 7, 8), true, ((mkRat (371557) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 277], ⟨areaIndex (3, 6, 8), true, ((mkRat (158173) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 276, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (877) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 10, 75, 273, 51], ⟨areaIndex (0, 3, 5), true, ((mkRat (141) 1000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [278, 12, 8, 11, 252], ⟨areaIndex (0, 4, 5), true, ((mkRat (147183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 3, 29, 1, 269], ⟨areaIndex (2, 3, 4), true, ((mkRat (16637) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [26, 283, 35, 3, 274], ⟨areaIndex (0, 4, 6), true, ((mkRat (143167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [266, 35, 26, 281, 274], ⟨areaIndex (4, 6, 8), true, ((mkRat (18929) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [29, 265, 34, 8, 269], ⟨areaIndex (4, 8, 9), true, ((mkRat (23093) 125000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [281, 17, 287, 10, 37, 279, 51], ⟨areaIndex (5, 8, 9), true, ((mkRat (153919) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [20, 2, 3, 19, 0, 270, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (11329) 100000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [6, 34, 17, 266, 8, 32, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (171563) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [263, 282, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (359631) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 288], ⟨areaIndex (0, 8, 9), true, ((mkRat (339919) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 34, 287], ⟨areaIndex (3, 4, 8), true, ((mkRat (46343) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 286, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (56129) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [48, 26, 285, 291, 46, 47], ⟨areaIndex (0, 2, 6), false, ((mkRat (819889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [50, 34, 292, 65, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (260209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [98, 37, 12, 283, 1, 284, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (12641) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [98, 37, 12, 283, 279, 40, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (92793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [98, 39, 15, 285, 279, 40, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (61931) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [252, 288, 12, 11, 48, 293, 29], ⟨areaIndex (3, 4, 5), false, ((mkRat (79999) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 2, 5, true⟩, [56, 26, 22, 21, 19, 297, 289], ⟨areaIndex (2, 5, 6), true, ((mkRat (96483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [300, 35, 263, 26, 3, 283], ⟨areaIndex (0, 4, 6), true, ((mkRat (143169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [300, 35, 263, 26, 293, 294], ⟨areaIndex (4, 6, 8), true, ((mkRat (1479) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [59, 43, 33, 268, 280, 42, 299], ⟨areaIndex (6, 8, 9), true, ((mkRat (130349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [60, 42, 303, 35, 290, 43, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (104333) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [303, 302, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (13233) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [10, 11, 298], ⟨areaIndex (0, 7, 8), true, ((mkRat (185793) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [33, 31, 305], ⟨areaIndex (3, 6, 7), true, ((mkRat (290333) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 304], ⟨areaIndex (3, 6, 8), true, ((mkRat (316349) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 303, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (17541) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [306, 12, 8, 11, 252], ⟨areaIndex (0, 4, 5), true, ((mkRat (29437) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [293, 35, 26, 310, 300], ⟨areaIndex (4, 6, 8), true, ((mkRat (94657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [29, 292, 34, 8, 296], ⟨areaIndex (4, 8, 9), true, ((mkRat (184763) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [310, 17, 313, 10, 37, 307, 51], ⟨areaIndex (5, 8, 9), true, ((mkRat (153931) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [20, 2, 3, 19, 0, 297, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (113291) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 314], ⟨areaIndex (0, 8, 9), true, ((mkRat (339931) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 34, 313], ⟨areaIndex (3, 4, 8), true, ((mkRat (370763) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 312, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (280657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [295, 301, 9, 2, 65, 24, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (105481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [50, 34, 316, 65, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (260203) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [98, 37, 12, 311, 307, 40, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (37119) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [98, 39, 15, 302, 307, 40, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (24773) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [252, 314, 12, 11, 48, 317, 29], ⟨areaIndex (3, 4, 5), false, ((mkRat (639989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [323, 35, 263, 26, 3, 311], ⟨areaIndex (0, 4, 6), true, ((mkRat (14317) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [323, 35, 263, 26, 317, 318], ⟨areaIndex (4, 6, 8), true, ((mkRat (94661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [59, 43, 33, 319, 309, 42, 322], ⟨areaIndex (6, 8, 9), true, ((mkRat (2607) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [325, 324, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (330831) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [10, 11, 321], ⟨areaIndex (0, 7, 8), true, ((mkRat (74319) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [33, 319, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (291481) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 326], ⟨areaIndex (3, 6, 8), true, ((mkRat (6327) 20000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 325, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (280661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [327, 12, 8, 11, 252], ⟨areaIndex (0, 4, 5), true, ((mkRat (73593) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [29, 316, 34, 8, 320], ⟨areaIndex (4, 8, 9), true, ((mkRat (18477) 100000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [331, 17, 333, 10, 37, 328, 51], ⟨areaIndex (5, 8, 9), true, ((mkRat (30787) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [263, 328, 308, 11, 329, 14, 50], ⟨areaIndex (5, 6, 7), true, ((mkRat (52863) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [6, 34, 17, 317, 8, 32, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (171571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [315, 2, 332], ⟨areaIndex (0, 2, 4), true, ((mkRat (353477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [10, 9, 335], ⟨areaIndex (0, 6, 7), true, ((mkRat (145863) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [11, 12, 334], ⟨areaIndex (0, 8, 9), true, ((mkRat (67987) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [29, 33, 336], ⟨areaIndex (3, 4, 7), true, ((mkRat (357571) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 34, 333], ⟨areaIndex (3, 4, 8), true, ((mkRat (37077) 100000))⟩⟩,
    ⟨.relation (.contact 0), [337], ⟨areaIndex (0, 1, 3), true, ((mkRat (353477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [50, 34, 339, 65, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (260201) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [98, 37, 12, 332, 328, 40, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (92799) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [98, 39, 15, 324, 328, 40, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (61933) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [252, 334, 12, 11, 48, 341, 29], ⟨areaIndex (3, 4, 5), false, ((mkRat (159997) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [346, 35, 263, 26, 341, 331], ⟨areaIndex (4, 6, 8), true, ((mkRat (47331) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [59, 43, 33, 319, 330, 42, 345], ⟨areaIndex (6, 8, 9), true, ((mkRat (130351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [10, 11, 344], ⟨areaIndex (0, 7, 8), true, ((mkRat (185799) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 348], ⟨areaIndex (3, 6, 8), true, ((mkRat (316351) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 347, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (140331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [29, 339, 34, 8, 343], ⟨areaIndex (4, 8, 9), true, ((mkRat (46193) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [351, 17, 352, 10, 37, 349, 51], ⟨areaIndex (5, 8, 9), true, ((mkRat (9621) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 34, 352], ⟨areaIndex (3, 4, 8), true, ((mkRat (92693) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [34, 319, 353], ⟨areaIndex (3, 5, 8), true, ((mkRat (352417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [346, 35, 263, 26, 354, 351], ⟨areaIndex (4, 6, 8), true, ((mkRat (94663) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 337 (0, 2, 4) true, [((mkRat (-353477) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 342 (0, 1, 3) false, [((mkRat (-353477) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 340 (3, 4, 7) false, [((mkRat (-1357571) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 354 (3, 4, 8) false, [((mkRat (-342693) 250000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 351 (4, 5, 8) true, [((mkRat (-140331) 500000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 356 (4, 6, 8) true, [((mkRat (-94663) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 336 (4, 7, 9) false, [((mkRat (-171571) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 355 (3, 5, 8) false, [((mkRat (-352417) 1000000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 350 (3, 6, 8) false, [((mkRat (-316351) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 338 (0, 6, 7) false, [((mkRat (-145863) 500000), []), (-1, [6, 9]), (1, [7, 8])]⟩],
    [⟨0, 1, true, ((mkRat (353477) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (353477) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (243617) 500000))⟩,
    ⟨3, 10, true, ((mkRat (501789) 1000000))⟩,
    ⟨4, 5, false, ((mkRat (644351) 1000000))⟩,
    ⟨5, 7, false, ((mkRat (225621) 250000))⟩,
    ⟨6, 13, false, ((mkRat (728967) 1000000))⟩,
    ⟨7, 4, false, ((mkRat (599747) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (611611) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (198921) 500000))⟩],
    [((mkRat (353477) 1000000), 1), ((mkRat (353477) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (599747) 1000000)), ((mkRat (11441) 62500), (mkRat (644351) 1000000)), ((mkRat (217793) 1000000), (mkRat (611611) 1000000)), ((mkRat (198921) 500000), (mkRat (225621) 250000)), ((mkRat (739311) 1000000), 1), ((mkRat (243617) 500000), (mkRat (11027) 12500)), ((mkRat (501789) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (728967) 1000000))]⟩⟩

def bittt_node_rpmpmmpmpmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-34401781361) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 5) false ((mkRat (16881646899) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-97455392217) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-1461) 40000)),
    .box (1, 8, 9) false ((mkRat (92773793861) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (20313659119) 226750000000)),
    .box (2, 6, 7) false ((mkRat (18553629803) 250000000000)),
    .box (3, 5, 8) false ((mkRat (7730037161) 500000000000)),
    .box (4, 5, 7) true ((mkRat (29982771363) 1000000000000)),
    .box (5, 8, 9) false ((mkRat (42681028399) 500000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(5, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [9], 6, ((5, 6, 7), false)⟩ false ((mkRat (321641887) 500000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), false)],
   ⟨[], #[]⟩,
   ⟨[],
    [],
    [((mkRat (353477) 1000000), 1), ((mkRat (353477) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (599747) 1000000)), ((mkRat (11441) 62500), (mkRat (644351) 1000000)), ((mkRat (217793) 1000000), (mkRat (611611) 1000000)), ((mkRat (198921) 500000), (mkRat (225621) 250000)), ((mkRat (739311) 1000000), 1), ((mkRat (243617) 500000), (mkRat (11027) 12500)), ((mkRat (501789) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (728967) 1000000))]⟩⟩

def bittt_node_rpmpmmpmpmmmpStage0Input : Box := [((mkRat (170583) 500000), 1), ((mkRat (170583) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (600253) 1000000)), ((mkRat (11441) 62500), (mkRat (128873) 200000)), ((mkRat (217793) 1000000), (mkRat (611663) 1000000)), ((mkRat (397787) 1000000), (mkRat (902521) 1000000)), ((mkRat (739311) 1000000), 1), ((mkRat (24361) 50000), (mkRat (11027) 12500)), ((mkRat (501761) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (364491) 500000))]

def bittt_node_rpmpmmpmpmmmpStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))

def bittt_node_rpmpmmpmpmmmpStage0SignData1 : List SignStep := (bittt_node_rpmpmmpmpmmmpStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmmpStage0Facts1 : List SFact := bittt_node_rpmpmmpmpmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpStage0Facts0
theorem bittt_node_rpmpmmpmpmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts0 bittt_node_rpmpmmpmpmmmpStage0SignData1 = some bittt_node_rpmpmmpmpmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpStage0SignData2 : List SignStep := (bittt_node_rpmpmmpmpmmmpStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmmpStage0Facts2 : List SFact := bittt_node_rpmpmmpmpmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpStage0Facts1
theorem bittt_node_rpmpmmpmpmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts1 bittt_node_rpmpmmpmpmmmpStage0SignData2 = some bittt_node_rpmpmmpmpmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpStage0SignData3 : List SignStep := (bittt_node_rpmpmmpmpmmmpStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmmpStage0Facts3 : List SFact := bittt_node_rpmpmmpmpmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpStage0Facts2
theorem bittt_node_rpmpmmpmpmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts2 bittt_node_rpmpmmpmpmmmpStage0SignData3 = some bittt_node_rpmpmmpmpmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpStage0SignData4 : List SignStep := (bittt_node_rpmpmmpmpmmmpStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmmpStage0Facts4 : List SFact := bittt_node_rpmpmmpmpmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpStage0Facts3
theorem bittt_node_rpmpmmpmpmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts3 bittt_node_rpmpmmpmpmmmpStage0SignData4 = some bittt_node_rpmpmmpmpmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpStage0SignData5 : List SignStep := (bittt_node_rpmpmmpmpmmmpStage0.signs.drop 32).take 8
def bittt_node_rpmpmmpmpmmmpStage0Facts5 : List SFact := bittt_node_rpmpmmpmpmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpStage0Facts4
theorem bittt_node_rpmpmmpmpmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts4 bittt_node_rpmpmmpmpmmmpStage0SignData5 = some bittt_node_rpmpmmpmpmmmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts0 bittt_node_rpmpmmpmpmmmpStage0.signs = some bittt_node_rpmpmmpmpmmmpStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpmpmmmpStage0SignData1 ++ (bittt_node_rpmpmmpmpmmmpStage0SignData2 ++ (bittt_node_rpmpmmpmpmmmpStage0SignData3 ++ (bittt_node_rpmpmmpmpmmmpStage0SignData4 ++ (bittt_node_rpmpmmpmpmmmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts0 steps = some bittt_node_rpmpmmpmpmmmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpStage0Signs4_checked (bittt_node_rpmpmmpmpmmmpStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpmpmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpStage0.area.seeds (56,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Seeds_checked : bittt_node_rpmpmmpmpmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmpStage0Seeds0_checked, bittt_node_rpmpmmpmpmmmpStage0Seeds1_checked, bittt_node_rpmpmmpmpmmmpStage0Seeds2_checked, bittt_node_rpmpmmpmpmmmpStage0Seeds3_checked, bittt_node_rpmpmmpmpmmmpStage0Seeds4_checked, bittt_node_rpmpmmpmpmmmpStage0Seeds5_checked, bittt_node_rpmpmmpmpmmmpStage0Seeds6_checked, bittt_node_rpmpmmpmpmmmpStage0Seeds7_checked]

def bittt_node_rpmpmmpmpmmmpStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (813404077) 1000000000))⟩,
    ⟨38, false, ((mkRat (953336227) 1000000000))⟩,
    ⟨47, false, ((mkRat (47734427) 50000000))⟩,
    ⟨48, false, ((mkRat (813272341) 1000000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨78, false, ((mkRat (37776600279) 50000000000))⟩,
    ⟨89, false, ((mkRat (724911636059) 1000000000000))⟩,
    ⟨134, false, ((mkRat (86017754417) 113375000000))⟩,
    ⟨345, false, ((mkRat (77784387157) 113375000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨357, false, ((mkRat (321641887) 500000000))⟩,
    ⟨458, false, ((mkRat (20146707043) 31250000000))⟩,
    ⟨39, false, ((mkRat (581337) 1000000))⟩,
    ⟨35, true, ((mkRat (14971) 125000))⟩,
    ⟨45, true, ((mkRat (124827) 1000000))⟩,
    ⟨234, true, ((mkRat (74473) 500000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨46, true, ((mkRat (130521) 1000000))⟩,
    ⟨489, true, ((mkRat (19457) 125000))⟩,
    ⟨689, true, ((mkRat (95697) 1000000))⟩,
    ⟨589, true, ((mkRat (123877) 1000000))⟩,
    ⟨356, true, ((mkRat (1219) 10000))⟩,
    ⟨245, true, ((mkRat (22507) 200000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨479, true, ((mkRat (162619) 1000000))⟩,
    ⟨36, true, ((mkRat (83667) 250000))⟩,
    ⟨37, true, ((mkRat (192531) 500000))⟩,
    ⟨89, false, ((mkRat (26451) 40000))⟩,
    ⟨48, true, ((mkRat (316521) 1000000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨89, true, ((mkRat (309877) 1000000))⟩,
    ⟨345, true, ((mkRat (3079) 10000))⟩,
    ⟨347, true, ((mkRat (348619) 1000000))⟩,
    ⟨348, true, ((mkRat (42707) 125000))⟩,
    ⟨368, true, ((mkRat (281697) 1000000))⟩,
    ⟨359, true, ((mkRat (20987) 200000))⟩,
    ⟨26, false, ((mkRat (103439) 125000))⟩,
    ⟨467, true, ((mkRat (27751) 250000))⟩,
    ⟨39, false, ((mkRat (27523) 50000))⟩,
    ⟨235, true, ((mkRat (99099) 1000000))⟩,
    ⟨578, true, ((mkRat (166221) 1000000))⟩,
    ⟨678, true, ((mkRat (117407) 1000000))⟩,
    ⟨358, false, ((mkRat (707193) 1000000))⟩,
    ⟨457, false, ((mkRat (177053) 250000))⟩,
    ⟨45, true, ((mkRat (142117) 1000000))⟩,
    ⟨345, false, ((mkRat (651381) 1000000))⟩,
    ⟨256, true, ((mkRat (48071) 500000))⟩,
    ⟨46, true, ((mkRat (69971) 500000))⟩,
    ⟨368, false, ((mkRat (153087) 250000))⟩,
    ⟨49, false, ((mkRat (419703) 500000))⟩,
    ⟨489, true, ((mkRat (77919) 500000))⟩,
    ⟨689, true, ((mkRat (124261) 1000000))⟩,
    ⟨89, false, ((mkRat (324819) 500000))⟩,
    ⟨368, false, ((mkRat (76027) 125000))⟩,
    ⟨679, true, ((mkRat (51521) 500000))⟩,
    ⟨48, true, ((mkRat (162971) 500000))⟩,
    ⟨78, true, ((mkRat (352221) 1000000))⟩,
    ⟨348, true, ((mkRat (170919) 500000))⟩,
    ⟨357, true, ((mkRat (58187) 200000))⟩,
    ⟨367, true, ((mkRat (144521) 500000))⟩,
    ⟨368, true, ((mkRat (310261) 1000000))⟩,
    ⟨35, true, ((mkRat (138959) 1000000))⟩,
    ⟨45, true, ((mkRat (146011) 1000000))⟩,
    ⟨234, true, ((mkRat (157301) 1000000))⟩,
    ⟨46, true, ((mkRat (70249) 500000))⟩,
    ⟨489, true, ((mkRat (42401) 250000))⟩,
    ⟨589, true, ((mkRat (73317) 500000))⟩,
    ⟨356, true, ((mkRat (31301) 250000))⟩,
    ⟨567, true, ((mkRat (25709) 250000))⟩,
    ⟨245, true, ((mkRat (56551) 500000))⟩,
    ⟨578, true, ((mkRat (174167) 1000000))⟩,
    ⟨479, true, ((mkRat (168749) 1000000))⟩,
    ⟨36, true, ((mkRat (357163) 1000000))⟩,
    ⟨48, true, ((mkRat (163249) 500000))⟩,
    ⟨78, true, ((mkRat (360167) 1000000))⟩,
    ⟨89, true, ((mkRat (166317) 500000))⟩,
    ⟨345, true, ((mkRat (77801) 250000))⟩,
    ⟨347, true, ((mkRat (354749) 1000000))⟩,
    ⟨348, true, ((mkRat (88901) 250000))⟩,
    ⟨359, true, ((mkRat (52661) 500000))⟩,
    ⟨26, false, ((mkRat (410749) 500000))⟩,
    ⟨467, true, ((mkRat (115381) 1000000))⟩,
    ⟨39, false, ((mkRat (527703) 1000000))⟩,
    ⟨235, true, ((mkRat (25031) 250000))⟩,
    ⟨578, true, ((mkRat (909) 5000))⟩,
    ⟨678, true, ((mkRat (613) 5000))⟩,
    ⟨45, true, ((mkRat (146091) 1000000))⟩,
    ⟨345, false, ((mkRat (321647) 500000))⟩,
    ⟨256, true, ((mkRat (96337) 1000000))⟩,
    ⟨46, true, ((mkRat (35569) 250000))⟩,
    ⟨689, true, ((mkRat (25851) 200000))⟩,
    ⟨89, false, ((mkRat (323787) 500000))⟩,
    ⟨368, false, ((mkRat (608163) 1000000))⟩,
    ⟨679, true, ((mkRat (103927) 1000000))⟩,
    ⟨48, true, ((mkRat (82069) 250000))⟩,
    ⟨78, true, ((mkRat (1839) 5000))⟩,
    ⟨357, true, ((mkRat (145661) 500000))⟩,
    ⟨367, true, ((mkRat (289927) 1000000))⟩,
    ⟨368, true, ((mkRat (63051) 200000))⟩,
    ⟨35, true, ((mkRat (70281) 500000))⟩,
    ⟨45, true, ((mkRat (36703) 250000))⟩,
    ⟨234, true, ((mkRat (32817) 200000))⟩,
    ⟨46, true, ((mkRat (7119) 50000))⟩,
    ⟨489, true, ((mkRat (180929) 1000000))⟩,
    ⟨589, true, ((mkRat (15229) 100000))⟩,
    ⟨356, true, ((mkRat (62791) 500000))⟩,
    ⟨567, true, ((mkRat (1643) 15625))⟩,
    ⟨245, true, ((mkRat (113197) 1000000))⟩,
    ⟨578, true, ((mkRat (91049) 500000))⟩,
    ⟨479, true, ((mkRat (42523) 250000))⟩,
    ⟨36, true, ((mkRat (44893) 125000))⟩,
    ⟨48, true, ((mkRat (16419) 50000))⟩,
    ⟨78, true, ((mkRat (184049) 500000))⟩,
    ⟨89, true, ((mkRat (33829) 100000))⟩,
    ⟨345, true, ((mkRat (155791) 500000))⟩,
    ⟨347, true, ((mkRat (89023) 250000))⟩,
    ⟨348, true, ((mkRat (366929) 1000000))⟩,
    ⟨359, true, ((mkRat (105437) 1000000))⟩,
    ⟨26, false, ((mkRat (205091) 250000))⟩,
    ⟨467, true, ((mkRat (116247) 1000000))⟩,
    ⟨39, false, ((mkRat (522047) 1000000))⟩,
    ⟨235, true, ((mkRat (807) 8000))⟩,
    ⟨578, true, ((mkRat (46109) 250000))⟩,
    ⟨678, true, ((mkRat (61739) 500000))⟩,
    ⟨45, true, ((mkRat (73413) 500000))⟩,
    ⟨345, false, ((mkRat (320279) 500000))⟩,
    ⟨256, true, ((mkRat (96441) 1000000))⟩,
    ⟨46, true, ((mkRat (142991) 1000000))⟩,
    ⟨468, true, ((mkRat (93779) 1000000))⟩,
    ⟨689, true, ((mkRat (130127) 1000000))⟩,
    ⟨89, false, ((mkRat (161887) 250000))⟩,
    ⟨368, false, ((mkRat (608153) 1000000))⟩,
    ⟨679, true, ((mkRat (2603) 25000))⟩,
    ⟨48, true, ((mkRat (32977) 100000))⟩,
    ⟨78, true, ((mkRat (92609) 250000))⟩,
    ⟨357, true, ((mkRat (291437) 1000000))⟩,
    ⟨367, true, ((mkRat (7253) 25000))⟩,
    ⟨368, true, ((mkRat (316127) 1000000))⟩,
    ⟨458, true, ((mkRat (279779) 1000000))⟩,
    ⟨35, true, ((mkRat (70429) 500000))⟩,
    ⟨45, true, ((mkRat (18379) 125000))⟩,
    ⟨234, true, ((mkRat (165863) 1000000))⟩,
    ⟨46, true, ((mkRat (143021) 1000000))⟩,
    ⟨468, true, ((mkRat (23473) 250000))⟩,
    ⟨489, true, ((mkRat (183897) 1000000))⟩,
    ⟨589, true, ((mkRat (6137) 40000))⟩,
    ⟨356, true, ((mkRat (201) 1600))⟩,
    ⟨567, true, ((mkRat (21109) 200000))⟩,
    ⟨245, true, ((mkRat (113267) 1000000))⟩,
    ⟨479, true, ((mkRat (171197) 1000000))⟩,
    ⟨36, true, ((mkRat (359483) 1000000))⟩,
    ⟨48, true, ((mkRat (329913) 1000000))⟩,
    ⟨89, true, ((mkRat (13577) 40000))⟩,
    ⟨345, true, ((mkRat (2493) 8000))⟩,
    ⟨347, true, ((mkRat (357197) 1000000))⟩,
    ⟨348, true, ((mkRat (369897) 1000000))⟩,
    ⟨458, true, ((mkRat (69973) 250000))⟩,
    ⟨359, true, ((mkRat (26367) 250000))⟩,
    ⟨26, false, ((mkRat (819977) 1000000))⟩,
    ⟨467, true, ((mkRat (116637) 1000000))⟩,
    ⟨39, false, ((mkRat (32557) 62500))⟩,
    ⟨235, true, ((mkRat (6317) 62500))⟩,
    ⟨578, true, ((mkRat (185213) 1000000))⟩,
    ⟨678, true, ((mkRat (123737) 1000000))⟩,
    ⟨45, true, ((mkRat (147053) 1000000))⟩,
    ⟨345, false, ((mkRat (320059) 500000))⟩,
    ⟨256, true, ((mkRat (96473) 1000000))⟩,
    ⟨46, true, ((mkRat (71561) 500000))⟩,
    ⟨468, true, ((mkRat (18881) 200000))⟩,
    ⟨689, true, ((mkRat (130297) 1000000))⟩,
    ⟨89, false, ((mkRat (647543) 1000000))⟩,
    ⟨368, false, ((mkRat (152037) 250000))⟩,
    ⟨48, true, ((mkRat (330527) 1000000))⟩,
    ⟨78, true, ((mkRat (371213) 1000000))⟩,
    ⟨368, true, ((mkRat (316297) 1000000))⟩,
    ⟨458, true, ((mkRat (56081) 200000))⟩,
    ⟨35, true, ((mkRat (2819) 20000))⟩,
    ⟨45, true, ((mkRat (73571) 500000))⟩,
    ⟨234, true, ((mkRat (10389) 62500))⟩,
    ⟨46, true, ((mkRat (28627) 200000))⟩,
    ⟨468, true, ((mkRat (94479) 1000000))⟩,
    ⟨489, true, ((mkRat (369) 2000))⟩,
    ⟨589, true, ((mkRat (38443) 250000))⟩,
    ⟨356, true, ((mkRat (12563) 100000))⟩,
    ⟨245, true, ((mkRat (56643) 500000))⟩,
    ⟨36, true, ((mkRat (17979) 50000))⟩,
    ⟨48, true, ((mkRat (165307) 500000))⟩,
    ⟨89, true, ((mkRat (84943) 250000))⟩,
    ⟨345, true, ((mkRat (31163) 100000))⟩,
    ⟨348, true, ((mkRat (741) 2000))⟩,
    ⟨458, true, ((mkRat (280479) 1000000))⟩,
    ⟨359, true, ((mkRat (52739) 500000))⟩,
    ⟨26, false, ((mkRat (204977) 250000))⟩,
    ⟨39, false, ((mkRat (104113) 200000))⟩,
    ⟨235, true, ((mkRat (12639) 125000))⟩,
    ⟨578, true, ((mkRat (185471) 1000000))⟩,
    ⟨678, true, ((mkRat (123823) 1000000))⟩,
    ⟨45, true, ((mkRat (73577) 500000))⟩,
    ⟨345, false, ((mkRat (160007) 250000))⟩,
    ⟨256, true, ((mkRat (603) 6250))⟩,
    ⟨46, true, ((mkRat (143157) 1000000))⟩,
    ⟨468, true, ((mkRat (94591) 1000000))⟩,
    ⟨689, true, ((mkRat (4073) 31250))⟩,
    ⟨89, false, ((mkRat (32377) 50000))⟩,
    ⟨48, true, ((mkRat (82687) 250000))⟩,
    ⟨78, true, ((mkRat (371471) 1000000))⟩,
    ⟨368, true, ((mkRat (19771) 62500))⟩,
    ⟨458, true, ((mkRat (280591) 1000000))⟩,
    ⟨45, true, ((mkRat (73587) 500000))⟩,
    ⟨234, true, ((mkRat (33267) 200000))⟩,
    ⟨46, true, ((mkRat (3579) 25000))⟩,
    ⟨468, true, ((mkRat (94607) 1000000))⟩,
    ⟨489, true, ((mkRat (36937) 200000))⟩,
    ⟨589, true, ((mkRat (153883) 1000000))⟩,
    ⟨356, true, ((mkRat (125631) 1000000))⟩,
    ⟨48, true, ((mkRat (330767) 1000000))⟩,
    ⟨89, true, ((mkRat (339883) 1000000))⟩,
    ⟨348, true, ((mkRat (74137) 200000))⟩,
    ⟨458, true, ((mkRat (280607) 1000000))⟩,
    ⟨359, true, ((mkRat (2637) 25000))⟩,
    ⟨39, false, ((mkRat (260227) 500000))⟩,
    ⟨235, true, ((mkRat (25281) 250000))⟩,
    ⟨578, true, ((mkRat (185557) 1000000))⟩,
    ⟨678, true, ((mkRat (30963) 250000))⟩,
    ⟨45, true, ((mkRat (147177) 1000000))⟩,
    ⟨345, false, ((mkRat (16) 25))⟩,
    ⟨46, true, ((mkRat (71583) 500000))⟩,
    ⟨468, true, ((mkRat (1183) 12500))⟩,
    ⟨689, true, ((mkRat (65173) 500000))⟩,
    ⟨48, true, ((mkRat (165403) 500000))⟩,
    ⟨78, true, ((mkRat (371557) 1000000))⟩,
    ⟨368, true, ((mkRat (158173) 500000))⟩,
    ⟨458, true, ((mkRat (877) 3125))⟩,
    ⟨35, true, ((mkRat (141) 1000))⟩,
    ⟨45, true, ((mkRat (147183) 1000000))⟩,
    ⟨234, true, ((mkRat (16637) 100000))⟩,
    ⟨46, true, ((mkRat (143167) 1000000))⟩,
    ⟨468, true, ((mkRat (18929) 200000))⟩,
    ⟨489, true, ((mkRat (23093) 125000))⟩,
    ⟨589, true, ((mkRat (153919) 1000000))⟩,
    ⟨245, true, ((mkRat (11329) 100000))⟩,
    ⟨479, true, ((mkRat (171563) 1000000))⟩,
    ⟨36, true, ((mkRat (359631) 1000000))⟩,
    ⟨89, true, ((mkRat (339919) 1000000))⟩,
    ⟨348, true, ((mkRat (46343) 125000))⟩,
    ⟨458, true, ((mkRat (56129) 200000))⟩,
    ⟨26, false, ((mkRat (819889) 1000000))⟩,
    ⟨39, false, ((mkRat (260209) 500000))⟩,
    ⟨235, true, ((mkRat (12641) 125000))⟩,
    ⟨578, true, ((mkRat (92793) 500000))⟩,
    ⟨678, true, ((mkRat (61931) 500000))⟩,
    ⟨345, false, ((mkRat (79999) 125000))⟩,
    ⟨256, true, ((mkRat (96483) 1000000))⟩,
    ⟨46, true, ((mkRat (143169) 1000000))⟩,
    ⟨468, true, ((mkRat (1479) 15625))⟩,
    ⟨689, true, ((mkRat (130349) 1000000))⟩,
    ⟨679, true, ((mkRat (104333) 1000000))⟩,
    ⟨48, true, ((mkRat (13233) 40000))⟩,
    ⟨78, true, ((mkRat (185793) 500000))⟩,
    ⟨367, true, ((mkRat (290333) 1000000))⟩,
    ⟨368, true, ((mkRat (316349) 1000000))⟩,
    ⟨458, true, ((mkRat (17541) 62500))⟩,
    ⟨45, true, ((mkRat (29437) 200000))⟩,
    ⟨468, true, ((mkRat (94657) 1000000))⟩,
    ⟨489, true, ((mkRat (184763) 1000000))⟩,
    ⟨589, true, ((mkRat (153931) 1000000))⟩,
    ⟨245, true, ((mkRat (113291) 1000000))⟩,
    ⟨89, true, ((mkRat (339931) 1000000))⟩,
    ⟨348, true, ((mkRat (370763) 1000000))⟩,
    ⟨458, true, ((mkRat (280657) 1000000))⟩,
    ⟨359, true, ((mkRat (105481) 1000000))⟩,
    ⟨39, false, ((mkRat (260203) 500000))⟩,
    ⟨578, true, ((mkRat (37119) 200000))⟩,
    ⟨678, true, ((mkRat (24773) 200000))⟩,
    ⟨345, false, ((mkRat (639989) 1000000))⟩,
    ⟨46, true, ((mkRat (14317) 100000))⟩,
    ⟨468, true, ((mkRat (94661) 1000000))⟩,
    ⟨689, true, ((mkRat (2607) 20000))⟩,
    ⟨48, true, ((mkRat (330831) 1000000))⟩,
    ⟨78, true, ((mkRat (74319) 200000))⟩,
    ⟨357, true, ((mkRat (291481) 1000000))⟩,
    ⟨368, true, ((mkRat (6327) 20000))⟩,
    ⟨458, true, ((mkRat (280661) 1000000))⟩,
    ⟨45, true, ((mkRat (73593) 500000))⟩,
    ⟨489, true, ((mkRat (18477) 100000))⟩,
    ⟨589, true, ((mkRat (30787) 200000))⟩,
    ⟨567, true, ((mkRat (52863) 500000))⟩,
    ⟨479, true, ((mkRat (171571) 1000000))⟩,
    ⟨24, true, ((mkRat (353477) 1000000))⟩,
    ⟨67, true, ((mkRat (145863) 500000))⟩,
    ⟨89, true, ((mkRat (67987) 200000))⟩,
    ⟨347, true, ((mkRat (357571) 1000000))⟩,
    ⟨348, true, ((mkRat (37077) 100000))⟩,
    ⟨13, true, ((mkRat (353477) 1000000))⟩,
    ⟨39, false, ((mkRat (260201) 500000))⟩,
    ⟨578, true, ((mkRat (92799) 500000))⟩,
    ⟨678, true, ((mkRat (61933) 500000))⟩,
    ⟨345, false, ((mkRat (159997) 250000))⟩,
    ⟨468, true, ((mkRat (47331) 500000))⟩,
    ⟨689, true, ((mkRat (130351) 1000000))⟩,
    ⟨78, true, ((mkRat (185799) 500000))⟩,
    ⟨368, true, ((mkRat (316351) 1000000))⟩,
    ⟨458, true, ((mkRat (140331) 500000))⟩,
    ⟨489, true, ((mkRat (46193) 250000))⟩,
    ⟨589, true, ((mkRat (9621) 62500))⟩,
    ⟨348, true, ((mkRat (92693) 250000))⟩,
    ⟨358, true, ((mkRat (352417) 1000000))⟩,
    ⟨468, true, ((mkRat (94663) 1000000))⟩]
theorem bittt_node_rpmpmmpmpmmmpStage0Records_eq : bittt_node_rpmpmmpmpmmmpStage0Records = bittt_node_rpmpmmpmpmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmmmpStage0Area0_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area1_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area2_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area3_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area4_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area5_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area6_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area7_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area8_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area9_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area10_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area11_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area12_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area13_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area14_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area15_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area16_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area17_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area18_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area19_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area20_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area21_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area22_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area23_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area24_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records (288,8) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Area_checked :
    bittt_node_rpmpmmpmpmmmpStage0.area.check .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 8)] bittt_node_rpmpmmpmpmmmpStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpmpmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmpStage0Area0_checked, bittt_node_rpmpmmpmpmmmpStage0Area1_checked, bittt_node_rpmpmmpmpmmmpStage0Area2_checked, bittt_node_rpmpmmpmpmmmpStage0Area3_checked, bittt_node_rpmpmmpmpmmmpStage0Area4_checked, bittt_node_rpmpmmpmpmmmpStage0Area5_checked, bittt_node_rpmpmmpmpmmmpStage0Area6_checked, bittt_node_rpmpmmpmpmmmpStage0Area7_checked, bittt_node_rpmpmmpmpmmmpStage0Area8_checked, bittt_node_rpmpmmpmpmmmpStage0Area9_checked, bittt_node_rpmpmmpmpmmmpStage0Area10_checked, bittt_node_rpmpmmpmpmmmpStage0Area11_checked, bittt_node_rpmpmmpmpmmmpStage0Area12_checked, bittt_node_rpmpmmpmpmmmpStage0Area13_checked, bittt_node_rpmpmmpmpmmmpStage0Area14_checked, bittt_node_rpmpmmpmpmmmpStage0Area15_checked, bittt_node_rpmpmmpmpmmmpStage0Area16_checked, bittt_node_rpmpmmpmpmmmpStage0Area17_checked, bittt_node_rpmpmmpmpmmmpStage0Area18_checked, bittt_node_rpmpmmpmpmmmpStage0Area19_checked, bittt_node_rpmpmmpmpmmmpStage0Area20_checked, bittt_node_rpmpmmpmpmmmpStage0Area21_checked, bittt_node_rpmpmmpmpmmmpStage0Area22_checked, bittt_node_rpmpmmpmpmmmpStage0Area23_checked, bittt_node_rpmpmmpmpmmmpStage0Area24_checked]

theorem bittt_node_rpmpmmpmpmmmpStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmpStage0.coordinate.factors (8,2)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Factors_checked : bittt_node_rpmpmmpmpmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmpStage0Factors0_checked, bittt_node_rpmpmmpmpmmmpStage0Factors1_checked]

def bittt_node_rpmpmmpmpmmmpStage0CutData1 : List Cut := (bittt_node_rpmpmmpmpmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpmmmpStage0CutBox1 : Box := [((mkRat (353477) 1000000), 1), ((mkRat (353477) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (600253) 1000000)), ((mkRat (11441) 62500), (mkRat (644351) 1000000)), ((mkRat (217793) 1000000), (mkRat (611663) 1000000)), ((mkRat (397787) 1000000), (mkRat (902521) 1000000)), ((mkRat (739311) 1000000), 1), ((mkRat (243617) 500000), (mkRat (11027) 12500)), ((mkRat (501789) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (364491) 500000))]
theorem bittt_node_rpmpmmpmpmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0CutData1 = some bittt_node_rpmpmmpmpmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpStage0CutData2 : List Cut := (bittt_node_rpmpmmpmpmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpmmmpStage0CutBox2 : Box := [((mkRat (353477) 1000000), 1), ((mkRat (353477) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (599747) 1000000)), ((mkRat (11441) 62500), (mkRat (644351) 1000000)), ((mkRat (217793) 1000000), (mkRat (611611) 1000000)), ((mkRat (198921) 500000), (mkRat (225621) 250000)), ((mkRat (739311) 1000000), 1), ((mkRat (243617) 500000), (mkRat (11027) 12500)), ((mkRat (501789) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (728967) 1000000))]
theorem bittt_node_rpmpmmpmpmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpStage0CutBox1 bittt_node_rpmpmmpmpmmmpStage0CutData2 = some bittt_node_rpmpmmpmpmmmpStage0CutBox2 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0.coordinate.updates = some bittt_node_rpmpmmpmpmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpmmmpStage0CutData1 ++ (bittt_node_rpmpmmpmpmmmpStage0CutData2)
  have hUpdates : chunks = bittt_node_rpmpmmpmpmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpmmmpStage0CutBox2 = bittt_node_rpmpmmpmpmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpStage0Input updates = some bittt_node_rpmpmmpmpmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpmmmpStage0Cut1_checked (bittt_node_rpmpmmpmpmmmpStage0Cut2_checked)))

theorem bittt_node_rpmpmmpmpmmmpStage0Coordinate_checked :
    bittt_node_rpmpmmpmpmmmpStage0.coordinate.check .bittt bittt_node_rpmpmmpmpmmmpStage0Input bittt_node_rpmpmmpmpmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpmmmpStage0Factors_checked bittt_node_rpmpmmpmpmmmpStage0Cuts_checked

theorem bittt_node_rpmpmmpmpmmmpStage0_checked : bittt_node_rpmpmmpmpmmmpStage0.check .bittt bittt_node_rpmpmmpmpmmmpStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpmmmpStage0Signs_checked bittt_node_rpmpmmpmpmmmpStage0Area_checked (bittt_node_rpmpmmpmpmmmpStage0Records_eq ▸ bittt_node_rpmpmmpmpmmmpStage0Coordinate_checked)

def bittt_node_rpmpmmpmpmmmpStage1Input : Box := [((mkRat (353477) 1000000), 1), ((mkRat (353477) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (599747) 1000000)), ((mkRat (11441) 62500), (mkRat (644351) 1000000)), ((mkRat (217793) 1000000), (mkRat (611611) 1000000)), ((mkRat (198921) 500000), (mkRat (225621) 250000)), ((mkRat (739311) 1000000), 1), ((mkRat (243617) 500000), (mkRat (11027) 12500)), ((mkRat (501789) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (728967) 1000000))]

def bittt_node_rpmpmmpmpmmmpStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))

def bittt_node_rpmpmmpmpmmmpStage1SignData1 : List SignStep := (bittt_node_rpmpmmpmpmmmpStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmmpStage1Facts1 : List SFact := bittt_node_rpmpmmpmpmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpStage1Facts0
theorem bittt_node_rpmpmmpmpmmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpStage1Input bittt_node_rpmpmmpmpmmmpStage1Facts0 bittt_node_rpmpmmpmpmmmpStage1SignData1 = some bittt_node_rpmpmmpmpmmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpStage1SignData2 : List SignStep := (bittt_node_rpmpmmpmpmmmpStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmmpStage1Facts2 : List SFact := bittt_node_rpmpmmpmpmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpStage1Facts1
theorem bittt_node_rpmpmmpmpmmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpStage1Input bittt_node_rpmpmmpmpmmmpStage1Facts1 bittt_node_rpmpmmpmpmmmpStage1SignData2 = some bittt_node_rpmpmmpmpmmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpStage1SignData3 : List SignStep := (bittt_node_rpmpmmpmpmmmpStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmmpStage1Facts3 : List SFact := bittt_node_rpmpmmpmpmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpStage1Facts2
theorem bittt_node_rpmpmmpmpmmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpStage1Input bittt_node_rpmpmmpmpmmmpStage1Facts2 bittt_node_rpmpmmpmpmmmpStage1SignData3 = some bittt_node_rpmpmmpmpmmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpStage1SignData4 : List SignStep := (bittt_node_rpmpmmpmpmmmpStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmmpStage1Facts4 : List SFact := bittt_node_rpmpmmpmpmmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpStage1Facts3
theorem bittt_node_rpmpmmpmpmmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpStage1Input bittt_node_rpmpmmpmpmmmpStage1Facts3 bittt_node_rpmpmmpmpmmmpStage1SignData4 = some bittt_node_rpmpmmpmpmmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmpStage1SignData5 : List SignStep := (bittt_node_rpmpmmpmpmmmpStage1.signs.drop 32).take 8
def bittt_node_rpmpmmpmpmmmpStage1Facts5 : List SFact := bittt_node_rpmpmmpmpmmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmpStage1Facts4
theorem bittt_node_rpmpmmpmpmmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpStage1Input bittt_node_rpmpmmpmpmmmpStage1Facts4 bittt_node_rpmpmmpmpmmmpStage1SignData5 = some bittt_node_rpmpmmpmpmmmpStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmpStage1Input bittt_node_rpmpmmpmpmmmpStage1Facts0 bittt_node_rpmpmmpmpmmmpStage1.signs = some bittt_node_rpmpmmpmpmmmpStage1Facts5 := by
  let chunks := bittt_node_rpmpmmpmpmmmpStage1SignData1 ++ (bittt_node_rpmpmmpmpmmmpStage1SignData2 ++ (bittt_node_rpmpmmpmpmmmpStage1SignData3 ++ (bittt_node_rpmpmmpmpmmmpStage1SignData4 ++ (bittt_node_rpmpmmpmpmmmpStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmmpStage1Input bittt_node_rpmpmmpmpmmmpStage1Facts0 steps = some bittt_node_rpmpmmpmpmmmpStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmmpStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmpStage1Signs4_checked (bittt_node_rpmpmmpmpmmmpStage1Signs5_checked)))))

theorem bittt_node_rpmpmmpmpmmmpStage1Area_checked : bittt_node_rpmpmmpmpmmmpStage1.area.check .bittt bittt_node_rpmpmmpmpmmmpStage1Input bittt_node_rpmpmmpmpmmmpStage1Facts5 = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage1Factors_checked : bittt_node_rpmpmmpmpmmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmpStage1Input bittt_node_rpmpmmpmpmmmpStage1Facts5 bittt_node_rpmpmmpmpmmmpStage1.area.records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmpStage1Input bittt_node_rpmpmmpmpmmmpStage1.coordinate.updates = some bittt_node_rpmpmmpmpmmmpStage1.coordinate.final := by
  rfl

theorem bittt_node_rpmpmmpmpmmmpStage1Coordinate_checked :
    bittt_node_rpmpmmpmpmmmpStage1.coordinate.check .bittt bittt_node_rpmpmmpmpmmmpStage1Input bittt_node_rpmpmmpmpmmmpStage1Facts5 bittt_node_rpmpmmpmpmmmpStage1.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpmmmpStage1Factors_checked bittt_node_rpmpmmpmpmmmpStage1Cuts_checked

theorem bittt_node_rpmpmmpmpmmmpStage1_checked : bittt_node_rpmpmmpmpmmmpStage1.check .bittt bittt_node_rpmpmmpmpmmmpStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpmmmpStage1Signs_checked bittt_node_rpmpmmpmpmmmpStage1Area_checked (bittt_node_rpmpmmpmpmmmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
