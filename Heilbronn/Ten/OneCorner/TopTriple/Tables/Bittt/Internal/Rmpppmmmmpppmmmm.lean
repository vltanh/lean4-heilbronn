module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppmmmmpppmmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmpppmmmmStage0 : Stage :=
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
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 5, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (60681) 200000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (203477557) 250000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (2410616887) 2500000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19729) 25000))),
    (.cap (1, 5, 7) true .box, ((mkRat (4348145757) 6250000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (35430432419) 45350000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (56419581427297) 90700000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (2205514687) 2500000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (394577) 500000))),
    (.cap (2, 5, 7) false .box, ((mkRat (4851979243) 6250000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (193735511083) 250000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (8008089189) 12500000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [55, 9, 14], ⟨areaIndex (3, 4, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [63, 34, 38], ⟨areaIndex (4, 6, 7), false, ((mkRat (348103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 14, 6, 9, 55], ⟨areaIndex (0, 2, 5), true, ((mkRat (2941) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [15, 18, 14, 20, 57], ⟨areaIndex (0, 5, 7), true, ((mkRat (55589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [23, 24, 22, 26, 60], ⟨areaIndex (1, 2, 4), true, ((mkRat (26301) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 7⟩), [35, 22, 37, 72, 58], ⟨areaIndex (2, 4, 5), true, ((mkRat (779) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [40, 1, 27, 8, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (63819) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [35, 24, 73, 26, 67], ⟨areaIndex (1, 2, 4), true, ((mkRat (359) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [35, 27, 48, 75, 64], ⟨areaIndex (1, 4, 7), true, ((mkRat (23831) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [75, 9, 24, 5, 22, 8, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (118639) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [22, 15, 37, 1, 23, 14, 54], ⟨areaIndex (1, 5, 7), true, ((mkRat (155031) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [74, 21, 41, 4, 28, 11, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (1329) 12500))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 7), [14, 23, 71, 75, 15, 22, 52], ⟨areaIndex (4, 5, 7), true, ((mkRat (4433) 31250))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [22, 43, 78, 32, 23, 42, 65], ⟨areaIndex (1, 3, 6), true, ((mkRat (112851) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 2 4 5 7), [77, 43, 80, 32, 35, 42, 65], ⟨areaIndex (3, 4, 6), true, ((mkRat (22869) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [74, 17, 8, 29, 1, 42, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (49229) 500000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [39, 36, 35, 42, 33, 83, 61], ⟨areaIndex (5, 6, 7), true, ((mkRat (127543) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [81, 10, 53], ⟨areaIndex (0, 1, 6), false, ((mkRat (794149) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [83, 14, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (142229) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [32, 34, 82], ⟨areaIndex (2, 3, 4), true, ((mkRat (60069) 200000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [36, 38, 84], ⟨areaIndex (2, 5, 7), true, ((mkRat (313543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [52, 22, 70, 2, 8, 74, 87], ⟨areaIndex (3, 4, 5), true, ((mkRat (26221) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [52, 22, 70, 2, 86, 25, 34], ⟨areaIndex (4, 5, 6), true, ((mkRat (22161) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 7, true⟩, [52, 22, 70, 2, 15, 76, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (206677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [53, 81, 10, 3, 1, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (97329) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [53, 81, 10, 3, 16, 28, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (11399) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [85, 29, 17, 2, 16, 28, 93], ⟨areaIndex (4, 5, 9), true, ((mkRat (117239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [55, 89, 14, 9, 55], ⟨areaIndex (0, 3, 5), false, ((mkRat (688583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [95, 42, 17, 10, 8, 89], ⟨areaIndex (3, 4, 6), true, ((mkRat (141519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [95, 42, 17, 10, 16, 41, 94], ⟨areaIndex (4, 6, 9), true, ((mkRat (60697) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [92, 90, 17, 14, 13, 41, 44], ⟨areaIndex (3, 5, 9), true, ((mkRat (119469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [59, 46, 30, 79, 27, 40, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (114919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [62, 42, 36, 32, 75, 74, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (101449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 7, true⟩, [62, 42, 36, 32, 35, 39, 91], ⟨areaIndex (4, 6, 7), true, ((mkRat (290347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [63, 101, 38, 34, 22, 24, 78], ⟨areaIndex (1, 5, 6), true, ((mkRat (99539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [66, 50, 47, 98, 74, 24, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (24289) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [69, 51, 49, 97, 87, 32, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (120697) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [55, 96, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (23651) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [90, 14, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (59361) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [94, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (303239) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [32, 34, 96], ⟨areaIndex (2, 3, 4), true, ((mkRat (327519) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 99], ⟨areaIndex (3, 4, 8), true, ((mkRat (300919) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [49, 97, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (153697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [109, 1, 27, 8, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (130143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [35, 24, 77, 76, 67], ⟨areaIndex (1, 2, 4), true, ((mkRat (118397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [35, 27, 48, 112, 64], ⟨areaIndex (1, 4, 7), true, ((mkRat (95739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 14, 77, 9, 68], ⟨areaIndex (0, 2, 5), true, ((mkRat (95337) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [112, 9, 24, 5, 22, 8, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (119621) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [22, 15, 88, 1, 23, 14, 54], ⟨areaIndex (1, 5, 7), true, ((mkRat (158243) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [42, 1, 102, 8, 81, 14, 105], ⟨areaIndex (1, 3, 5), true, ((mkRat (33879) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [111, 21, 41, 4, 103, 11, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (53883) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [22, 43, 116, 32, 23, 42, 65], ⟨areaIndex (1, 3, 6), true, ((mkRat (28309) 250000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [39, 36, 35, 42, 33, 90, 61], ⟨areaIndex (5, 6, 7), true, ((mkRat (129013) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [119, 10, 53], ⟨areaIndex (0, 1, 6), false, ((mkRat (198441) 250000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [36, 38, 120], ⟨areaIndex (2, 5, 7), true, ((mkRat (315013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [52, 22, 114, 2, 13, 118, 104], ⟨areaIndex (3, 5, 9), true, ((mkRat (124893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [52, 22, 114, 2, 106, 100, 34], ⟨areaIndex (4, 5, 6), true, ((mkRat (112759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [121, 102, 17, 2, 8, 111, 96], ⟨areaIndex (3, 4, 5), true, ((mkRat (220249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [121, 102, 17, 2, 107, 103, 97], ⟨areaIndex (4, 5, 9), true, ((mkRat (62919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [55, 125, 14, 9, 55], ⟨areaIndex (0, 3, 5), false, ((mkRat (339051) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [127, 42, 17, 10, 0, 117], ⟨areaIndex (1, 3, 6), true, ((mkRat (56883) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [127, 42, 17, 10, 8, 125], ⟨areaIndex (3, 4, 6), true, ((mkRat (18143) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [127, 42, 17, 10, 107, 41, 126], ⟨areaIndex (4, 6, 9), true, ((mkRat (126337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [59, 46, 30, 118, 27, 109, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (58751) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [62, 42, 36, 32, 112, 111, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (2047) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [63, 110, 38, 34, 22, 24, 116], ⟨areaIndex (1, 5, 6), true, ((mkRat (99877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [66, 50, 47, 123, 111, 24, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (97457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [69, 51, 49, 130, 108, 32, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (124327) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [53, 128, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (396617) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [55, 129, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (753207) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [124, 14, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (298759) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [126, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (155919) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [32, 34, 129], ⟨areaIndex (2, 3, 4), true, ((mkRat (41393) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 131], ⟨areaIndex (3, 4, 8), true, ((mkRat (151751) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [49, 130, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (312337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [141, 1, 27, 8, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (65219) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [35, 24, 115, 113, 67], ⟨areaIndex (1, 2, 4), true, ((mkRat (118621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [35, 27, 48, 144, 64], ⟨areaIndex (1, 4, 7), true, ((mkRat (19153) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 14, 115, 9, 68], ⟨areaIndex (0, 2, 5), true, ((mkRat (95779) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [144, 9, 24, 5, 22, 8, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (119683) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [22, 15, 122, 1, 23, 14, 54], ⟨areaIndex (1, 5, 7), true, ((mkRat (7919) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [42, 1, 133, 8, 128, 14, 137], ⟨areaIndex (1, 3, 5), true, ((mkRat (68329) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [143, 21, 41, 4, 134, 11, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (53941) 500000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [39, 36, 35, 42, 33, 124, 61], ⟨areaIndex (5, 6, 7), true, ((mkRat (64623) 500000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [36, 38, 151], ⟨areaIndex (2, 5, 7), true, ((mkRat (157623) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [52, 22, 146, 2, 13, 150, 135], ⟨areaIndex (3, 5, 9), true, ((mkRat (5013) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [52, 22, 146, 2, 138, 132, 34], ⟨areaIndex (4, 5, 6), true, ((mkRat (113031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [136, 133, 17, 2, 8, 143, 129], ⟨areaIndex (3, 4, 5), true, ((mkRat (221259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [136, 133, 17, 2, 139, 134, 130], ⟨areaIndex (4, 5, 9), true, ((mkRat (25567) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [55, 155, 14, 9, 55], ⟨areaIndex (0, 3, 5), false, ((mkRat (169273) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [157, 42, 17, 10, 0, 149], ⟨areaIndex (1, 3, 6), true, ((mkRat (28523) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [157, 42, 17, 10, 8, 155], ⟨areaIndex (3, 4, 6), true, ((mkRat (145499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [157, 42, 17, 10, 139, 41, 156], ⟨areaIndex (4, 6, 9), true, ((mkRat (63921) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [59, 46, 30, 150, 27, 141, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (58903) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [62, 42, 36, 32, 144, 143, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (102427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [63, 142, 38, 34, 22, 24, 148], ⟨areaIndex (1, 5, 6), true, ((mkRat (24973) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [66, 50, 47, 153, 143, 24, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (24373) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [69, 51, 49, 160, 140, 32, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (124811) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [53, 158, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (198227) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [55, 159, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (188213) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [154, 14, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (299031) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [156, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (62767) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [32, 34, 159], ⟨areaIndex (2, 3, 4), true, ((mkRat (331499) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 161], ⟨areaIndex (3, 4, 8), true, ((mkRat (151903) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [49, 160, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (156921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [171, 1, 27, 8, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (16309) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [35, 24, 147, 145, 67], ⟨areaIndex (1, 2, 4), true, ((mkRat (23727) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [35, 27, 48, 174, 64], ⟨areaIndex (1, 4, 7), true, ((mkRat (95767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 14, 147, 9, 68], ⟨areaIndex (0, 2, 5), true, ((mkRat (95807) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [174, 9, 24, 5, 22, 8, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (119687) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [22, 15, 152, 1, 23, 14, 54], ⟨areaIndex (1, 5, 7), true, ((mkRat (158401) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [42, 1, 163, 8, 158, 14, 167], ⟨areaIndex (1, 3, 5), true, ((mkRat (136779) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [173, 21, 41, 4, 164, 11, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (21579) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [52, 22, 176, 2, 13, 180, 165], ⟨areaIndex (3, 5, 9), true, ((mkRat (6269) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [52, 22, 176, 2, 168, 162, 34], ⟨areaIndex (4, 5, 6), true, ((mkRat (14133) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [166, 163, 17, 2, 8, 173, 159], ⟨areaIndex (3, 4, 5), true, ((mkRat (221377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [166, 163, 17, 2, 169, 164, 160], ⟨areaIndex (4, 5, 9), true, ((mkRat (128307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [55, 183, 14, 9, 55], ⟨areaIndex (0, 3, 5), false, ((mkRat (338487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [185, 42, 17, 10, 0, 179], ⟨areaIndex (1, 3, 6), true, ((mkRat (114129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [185, 42, 17, 10, 8, 183], ⟨areaIndex (3, 4, 6), true, ((mkRat (7277) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [185, 42, 17, 10, 169, 41, 184], ⟨areaIndex (4, 6, 9), true, ((mkRat (128187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [59, 46, 30, 180, 27, 171, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (58921) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [62, 42, 36, 32, 174, 173, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (51217) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [63, 172, 38, 34, 22, 24, 178], ⟨areaIndex (1, 5, 6), true, ((mkRat (49947) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [66, 50, 47, 181, 173, 24, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (12187) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [69, 51, 49, 188, 170, 32, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (62429) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [53, 186, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (792871) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [55, 187, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (752811) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [182, 14, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (37383) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [184, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (314307) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 189], ⟨areaIndex (3, 4, 8), true, ((mkRat (151921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [198, 1, 27, 8, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (130477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [35, 24, 177, 175, 67], ⟨areaIndex (1, 2, 4), true, ((mkRat (29659) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 14, 177, 9, 68], ⟨areaIndex (0, 2, 5), true, ((mkRat (95809) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [42, 1, 191, 8, 186, 14, 195], ⟨areaIndex (1, 3, 5), true, ((mkRat (136793) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [199, 21, 41, 4, 192, 11, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (107897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [52, 22, 201, 2, 13, 203, 193], ⟨areaIndex (3, 5, 9), true, ((mkRat (62693) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [52, 22, 201, 2, 196, 190, 34], ⟨areaIndex (4, 5, 6), true, ((mkRat (113067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [194, 191, 17, 2, 8, 199, 187], ⟨areaIndex (3, 4, 5), true, ((mkRat (13837) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [194, 191, 17, 2, 197, 192, 188], ⟨areaIndex (4, 5, 9), true, ((mkRat (128411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [55, 206, 14, 9, 55], ⟨areaIndex (0, 3, 5), false, ((mkRat (676959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [208, 42, 17, 10, 0, 202], ⟨areaIndex (1, 3, 6), true, ((mkRat (114133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [208, 42, 17, 10, 8, 206], ⟨areaIndex (3, 4, 6), true, ((mkRat (72773) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [208, 42, 17, 10, 197, 41, 207], ⟨areaIndex (4, 6, 9), true, ((mkRat (128267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [59, 46, 30, 203, 27, 198, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (117847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [62, 42, 36, 32, 200, 199, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (20487) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [66, 50, 47, 204, 199, 24, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (97497) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [53, 209, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (792867) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [55, 210, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (150561) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [205, 14, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (299067) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [207, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (314411) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 212], ⟨areaIndex (3, 4, 8), true, ((mkRat (303847) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [42, 1, 191, 8, 209, 14, 216], ⟨areaIndex (1, 3, 5), true, ((mkRat (27359) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [52, 22, 201, 2, 217, 213, 34], ⟨areaIndex (4, 5, 6), true, ((mkRat (28267) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [215, 191, 17, 2, 8, 199, 210], ⟨areaIndex (3, 4, 5), true, ((mkRat (221393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [215, 191, 17, 2, 218, 214, 211], ⟨areaIndex (4, 5, 9), true, ((mkRat (25687) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [55, 222, 14, 9, 55], ⟨areaIndex (0, 3, 5), false, ((mkRat (338479) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [224, 42, 17, 10, 0, 220], ⟨areaIndex (1, 3, 6), true, ((mkRat (57067) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [224, 42, 17, 10, 218, 41, 223], ⟨areaIndex (4, 6, 9), true, ((mkRat (25657) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [53, 225, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (396433) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [221, 14, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (74767) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [223, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (62887) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [227, 191, 17, 2, 229, 214, 226], ⟨areaIndex (4, 5, 9), true, ((mkRat (3211) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [224, 42, 17, 10, 229, 41, 230], ⟨areaIndex (4, 6, 9), true, ((mkRat (128289) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [230, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (7861) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [227, 191, 17, 2, 232, 214, 231], ⟨areaIndex (4, 5, 9), true, ((mkRat (128441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [224, 42, 17, 10, 232, 41, 233], ⟨areaIndex (4, 6, 9), true, ((mkRat (12829) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [49, 234, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (31429) 100000))⟩⟩]⟩,
   ⟨[⟨.endpoint 7 (0, 2, 7) true, [((mkRat (-279) 1000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 35 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 27 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 22 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 228 (0, 4, 6) false, [((mkRat (-74767) 250000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 235 (4, 6, 7) true, [((mkRat (-31429) 100000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (2, 7, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (-1, [1, 5]), (1, [1, 9]), (-1, [4, 11]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 12 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 33 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 45 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 39 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 219 (3, 4, 8) false, [((mkRat (-1303847) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 48 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 46 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 212 (4, 8, 9) false, [((mkRat (-117847) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 41 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 9 (0, 3, 5) true, [((mkRat (-279) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 10 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 14 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩],
    [⟨0, 1, true, ((mkRat (316269) 1000000))⟩,
    ⟨1, 3, false, ((mkRat (304629) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (81331) 100000))⟩,
    ⟨2, 0, false, ((mkRat (48969) 50000))⟩,
    ⟨3, 4, false, ((mkRat (24351) 40000))⟩,
    ⟨3, 5, false, ((mkRat (768873) 1000000))⟩,
    ⟨4, 6, true, ((mkRat (155199) 500000))⟩,
    ⟨5, 7, false, ((mkRat (15631) 25000))⟩,
    ⟨6, 1, false, ((mkRat (48969) 50000))⟩,
    ⟨7, 4, false, ((mkRat (582417) 1000000))⟩,
    ⟨8, 2, true, ((mkRat (47479) 500000))⟩,
    ⟨9, 11, true, ((mkRat (367321) 500000))⟩,
    ⟨10, 3, true, ((mkRat (47479) 500000))⟩,
    ⟨11, 1, false, ((mkRat (962747) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (815037) 1000000))⟩,
    ⟨12, 10, false, ((mkRat (881861) 1000000))⟩,
    ⟨13, 9, true, ((mkRat (40323) 100000))⟩,
    ⟨14, 10, true, ((mkRat (107671) 250000))⟩,
    ⟨15, 9, false, ((mkRat (110227) 125000))⟩,
    ⟨2, 0, false, ((mkRat (978927) 1000000))⟩,
    ⟨3, 4, false, ((mkRat (582383) 1000000))⟩,
    ⟨3, 5, false, ((mkRat (76033) 100000))⟩,
    ⟨16, 12, false, ((mkRat (881809) 1000000))⟩,
    ⟨17, 13, false, ((mkRat (2657) 3125))⟩,
    ⟨18, 12, true, ((mkRat (13899) 40000))⟩,
    ⟨18, 13, true, ((mkRat (157953) 500000))⟩,
    ⟨19, 5, true, ((mkRat (290393) 1000000))⟩,
    ⟨20, 7, true, ((mkRat (61237) 500000))⟩,
    ⟨21, 4, true, ((mkRat (4823) 40000))⟩,
    ⟨4, 6, true, ((mkRat (310697) 1000000))⟩,
    ⟨5, 7, false, ((mkRat (624563) 1000000))⟩,
    ⟨22, 2, false, ((mkRat (401129) 1000000))⟩,
    ⟨7, 4, false, ((mkRat (22827) 40000))⟩,
    ⟨23, 10, false, ((mkRat (881809) 1000000))⟩,
    ⟨8, 2, true, ((mkRat (48299) 500000))⟩,
    ⟨0, 1, true, ((mkRat (39549) 125000))⟩,
    ⟨9, 11, true, ((mkRat (735603) 1000000))⟩,
    ⟨10, 3, true, ((mkRat (95001) 1000000))⟩,
    ⟨11, 1, false, ((mkRat (960877) 1000000))⟩,
    ⟨1, 3, false, ((mkRat (9519) 31250))⟩,
    ⟨1, 8, true, ((mkRat (163033) 200000))⟩,
    ⟨12, 10, false, ((mkRat (440781) 500000))⟩,
    ⟨13, 9, true, ((mkRat (80977) 200000))⟩,
    ⟨14, 10, true, ((mkRat (431337) 1000000))⟩,
    ⟨15, 9, false, ((mkRat (220441) 250000))⟩,
    ⟨2, 0, false, ((mkRat (1223) 1250))⟩,
    ⟨3, 5, false, ((mkRat (18971) 25000))⟩,
    ⟨16, 12, false, ((mkRat (440777) 500000))⟩,
    ⟨17, 13, false, ((mkRat (34007) 40000))⟩,
    ⟨18, 12, true, ((mkRat (69607) 200000))⟩,
    ⟨18, 13, true, ((mkRat (317597) 1000000))⟩,
    ⟨19, 5, true, ((mkRat (290647) 1000000))⟩,
    ⟨20, 7, true, ((mkRat (30753) 250000))⟩,
    ⟨21, 4, true, ((mkRat (120611) 1000000))⟩,
    ⟨4, 6, true, ((mkRat (155377) 500000))⟩,
    ⟨5, 7, false, ((mkRat (624531) 1000000))⟩,
    ⟨22, 2, false, ((mkRat (4011) 10000))⟩,
    ⟨7, 4, false, ((mkRat (569021) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (1223) 1250)), ((mkRat (39549) 125000), (mkRat (960877) 1000000)), ((mkRat (48299) 500000), (mkRat (4011) 10000)), ((mkRat (95001) 1000000), (mkRat (9519) 31250)), ((mkRat (120611) 1000000), (mkRat (569021) 1000000)), ((mkRat (290647) 1000000), (mkRat (18971) 25000)), ((mkRat (155377) 500000), (mkRat (907) 1000)), ((mkRat (30753) 250000), (mkRat (624531) 1000000)), ((mkRat (163033) 200000), 1), ((mkRat (80977) 200000), (mkRat (220441) 250000)), ((mkRat (431337) 1000000), (mkRat (440781) 500000)), ((mkRat (735603) 1000000), 1), ((mkRat (69607) 200000), (mkRat (440777) 500000)), ((mkRat (317597) 1000000), (mkRat (34007) 40000))]⟩⟩

def bittt_node_rmpppmmmmpppmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (179971547) 5000000000)),
    .box (0, 4, 6) false ((mkRat (-3766151911) 31250000000)),
    .box (0, 4, 9) false ((mkRat (-111331117) 1250000000)),
    .box (1, 5, 8) true ((mkRat (52142700647) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (67580086147) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (3111691257) 40000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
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
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 5, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (39549) 125000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (274319291) 312500000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (1175152571) 1250000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (1223) 1250))),
    (.cap (0, 1, 4) false .box, ((mkRat (11641737) 39062500))),
    (.cap (0, 1, 8) false .box, ((mkRat (539075163) 625000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (960877) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (495411546701) 500000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (373594609311) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (192307104023) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (811678979397) 1000000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (29619535709) 31250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (392583) 500000))),
    (.cap (1, 5, 7) true .box, ((mkRat (169024408851) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (7724079301) 10000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (29863842691) 50000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (219705653431) 250000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (786561) 1000000))),
    (.cap (2, 5, 7) false .box, ((mkRat (48162775409) 62500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (192864751479) 250000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (638935731687) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [57, 9, 14], ⟨areaIndex (3, 4, 5), false, ((mkRat (77353) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [66, 34, 38], ⟨areaIndex (4, 6, 7), false, ((mkRat (692823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 14, 6, 9, 57], ⟨areaIndex (0, 2, 5), true, ((mkRat (4891) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [20, 2, 21, 0, 52], ⟨areaIndex (1, 3, 5), true, ((mkRat (24063) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [23, 1, 27, 0, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (6557) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [22, 24, 21, 26, 63], ⟨areaIndex (1, 2, 4), true, ((mkRat (21651) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 7⟩), [35, 21, 37, 76, 61], ⟨areaIndex (2, 4, 5), true, ((mkRat (2499) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [75, 9, 74, 8, 53], ⟨areaIndex (3, 4, 5), true, ((mkRat (58137) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [78, 10, 42, 8, 58], ⟨areaIndex (3, 4, 6), true, ((mkRat (123731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [40, 1, 27, 8, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (26509) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [35, 24, 77, 26, 70], ⟨areaIndex (1, 2, 4), true, ((mkRat (28891) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [35, 27, 48, 81, 67], ⟨areaIndex (1, 4, 7), true, ((mkRat (95719) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [81, 9, 24, 5, 21, 8, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (125233) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [20, 14, 31, 1, 21, 8, 56], ⟨areaIndex (1, 3, 5), true, ((mkRat (17371) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [21, 15, 37, 1, 22, 14, 56], ⟨areaIndex (1, 5, 7), true, ((mkRat (161343) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [80, 19, 41, 4, 28, 11, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (6683) 62500))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [21, 43, 85, 32, 22, 42, 68], ⟨areaIndex (1, 3, 6), true, ((mkRat (2289) 20000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [80, 17, 8, 29, 1, 42, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (52439) 500000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [39, 36, 35, 42, 33, 88, 64], ⟨areaIndex (5, 6, 7), true, ((mkRat (129779) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [88, 14, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (145439) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [32, 34, 79], ⟨areaIndex (2, 3, 4), true, ((mkRat (309731) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [36, 38, 89], ⟨areaIndex (2, 5, 7), true, ((mkRat (315779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [52, 21, 73, 2, 8, 80, 91], ⟨areaIndex (3, 4, 5), true, ((mkRat (111899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [52, 21, 73, 2, 90, 25, 34], ⟨areaIndex (4, 5, 6), true, ((mkRat (56287) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 7, true⟩, [52, 21, 73, 2, 15, 82, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (107043) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 84, 9, 2, 16, 28, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (59709) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [53, 87, 10, 3, 1, 57], ⟨areaIndex (0, 4, 6), false, ((mkRat (7719) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [57, 93, 14, 9, 57], ⟨areaIndex (0, 3, 5), false, ((mkRat (337013) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [98, 42, 17, 10, 0, 84], ⟨areaIndex (1, 3, 6), true, ((mkRat (11493) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [98, 42, 17, 10, 8, 93], ⟨areaIndex (3, 4, 6), true, ((mkRat (75999) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [98, 42, 17, 10, 16, 41, 96], ⟨areaIndex (4, 6, 9), true, ((mkRat (30577) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [97, 94, 17, 14, 13, 41, 44], ⟨areaIndex (3, 5, 9), true, ((mkRat (60063) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [62, 46, 30, 86, 27, 40, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (115031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [65, 42, 36, 32, 81, 80, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (10267) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 7, true⟩, [65, 42, 36, 32, 35, 39, 95], ⟨areaIndex (4, 6, 7), true, ((mkRat (298919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [66, 105, 38, 34, 21, 24, 85], ⟨areaIndex (1, 5, 6), true, ((mkRat (12529) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [69, 50, 47, 102, 80, 24, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (97767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [72, 51, 49, 101, 91, 32, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (30523) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [53, 99, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (77047) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [94, 14, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (149287) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [96, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (152709) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [32, 34, 100], ⟨areaIndex (2, 3, 4), true, ((mkRat (168999) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 103], ⟨areaIndex (3, 4, 8), true, ((mkRat (301031) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [49, 101, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (77077) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [113, 1, 27, 8, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (135069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [35, 24, 83, 82, 70], ⟨areaIndex (1, 2, 4), true, ((mkRat (3743) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [35, 27, 48, 116, 67], ⟨areaIndex (1, 4, 7), true, ((mkRat (96217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 14, 83, 9, 71], ⟨areaIndex (0, 2, 5), true, ((mkRat (98391) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [116, 9, 24, 5, 21, 8, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (63217) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [21, 15, 92, 1, 22, 14, 56], ⟨areaIndex (1, 5, 7), true, ((mkRat (82451) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [115, 19, 41, 4, 107, 11, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (21711) 200000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [39, 36, 35, 42, 33, 94, 64], ⟨areaIndex (5, 6, 7), true, ((mkRat (65353) 500000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [36, 38, 122], ⟨areaIndex (2, 5, 7), true, ((mkRat (158353) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [52, 21, 118, 2, 13, 121, 108], ⟨areaIndex (3, 5, 9), true, ((mkRat (25351) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [52, 21, 118, 2, 110, 104, 34], ⟨areaIndex (4, 5, 6), true, ((mkRat (28587) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [109, 106, 17, 2, 8, 115, 100], ⟨areaIndex (3, 4, 5), true, ((mkRat (116869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [109, 106, 17, 2, 111, 107, 101], ⟨areaIndex (4, 5, 9), true, ((mkRat (63871) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [57, 126, 14, 9, 57], ⟨areaIndex (0, 3, 5), false, ((mkRat (332043) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [57, 100, 110, 10, 53, 54], ⟨areaIndex (0, 1, 6), false, ((mkRat (23889) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [128, 42, 17, 10, 8, 126], ⟨areaIndex (3, 4, 6), true, ((mkRat (31133) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [128, 42, 17, 10, 111, 41, 127], ⟨areaIndex (4, 6, 9), true, ((mkRat (31903) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [62, 46, 30, 121, 27, 113, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (2941) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [65, 42, 36, 32, 116, 115, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (103719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [66, 114, 38, 34, 21, 24, 120], ⟨areaIndex (1, 5, 6), true, ((mkRat (1572) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [69, 50, 47, 124, 115, 24, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (98071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [72, 51, 49, 131, 112, 32, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (62943) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [125, 14, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (75087) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [127, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (156871) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [32, 34, 130], ⟨areaIndex (2, 3, 4), true, ((mkRat (68333) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 132], ⟨areaIndex (3, 4, 8), true, ((mkRat (7591) 25000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [49, 131, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (78403) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [140, 1, 27, 8, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (16921) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [35, 24, 119, 117, 70], ⟨areaIndex (1, 2, 4), true, ((mkRat (60027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [35, 27, 48, 143, 67], ⟨areaIndex (1, 4, 7), true, ((mkRat (77) 800))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 14, 119, 9, 71], ⟨areaIndex (0, 2, 5), true, ((mkRat (24733) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [143, 9, 24, 5, 21, 8, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (63257) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [21, 15, 123, 1, 22, 14, 56], ⟨areaIndex (1, 5, 7), true, ((mkRat (2578) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [142, 19, 41, 4, 135, 11, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (108673) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [39, 36, 35, 42, 33, 125, 64], ⟨areaIndex (5, 6, 7), true, ((mkRat (130919) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [36, 38, 149], ⟨areaIndex (2, 5, 7), true, ((mkRat (316919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [52, 21, 145, 2, 13, 148, 136], ⟨areaIndex (3, 5, 9), true, ((mkRat (5089) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [52, 21, 145, 2, 137, 133, 34], ⟨areaIndex (4, 5, 6), true, ((mkRat (114639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [129, 134, 17, 2, 8, 142, 130], ⟨areaIndex (3, 4, 5), true, ((mkRat (4711) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [129, 134, 17, 2, 138, 135, 131], ⟨areaIndex (4, 5, 9), true, ((mkRat (130049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [57, 153, 14, 9, 57], ⟨areaIndex (0, 3, 5), false, ((mkRat (331137) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [57, 130, 137, 10, 53, 54], ⟨areaIndex (0, 1, 6), false, ((mkRat (760827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [155, 42, 17, 10, 8, 153], ⟨areaIndex (3, 4, 6), true, ((mkRat (31269) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [155, 42, 17, 10, 138, 41, 154], ⟨areaIndex (4, 6, 9), true, ((mkRat (323) 2500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [62, 46, 30, 148, 27, 140, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (117949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [65, 42, 36, 32, 143, 142, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (103809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [66, 141, 38, 34, 21, 24, 147], ⟨areaIndex (1, 5, 6), true, ((mkRat (50309) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [69, 50, 47, 151, 142, 24, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (98107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [72, 51, 49, 158, 139, 32, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (126379) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [152, 14, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (300639) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [154, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (316049) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [32, 34, 157], ⟨areaIndex (2, 3, 4), true, ((mkRat (68469) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 159], ⟨areaIndex (3, 4, 8), true, ((mkRat (303949) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [49, 158, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (197) 625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [167, 1, 27, 8, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (33851) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [35, 24, 146, 144, 70], ⟨areaIndex (1, 2, 4), true, ((mkRat (120073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 14, 146, 9, 71], ⟨areaIndex (0, 2, 5), true, ((mkRat (98969) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [170, 9, 24, 5, 21, 8, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (126519) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [21, 15, 150, 1, 22, 14, 56], ⟨areaIndex (1, 5, 7), true, ((mkRat (165013) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [169, 19, 41, 4, 162, 11, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (108687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [52, 21, 171, 2, 13, 174, 163], ⟨areaIndex (3, 5, 9), true, ((mkRat (25457) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [52, 21, 171, 2, 164, 160, 34], ⟨areaIndex (4, 5, 6), true, ((mkRat (57339) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [156, 161, 17, 2, 8, 169, 157], ⟨areaIndex (3, 4, 5), true, ((mkRat (236147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [156, 161, 17, 2, 165, 162, 158], ⟨areaIndex (4, 5, 9), true, ((mkRat (13073) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [57, 177, 14, 9, 57], ⟨areaIndex (0, 3, 5), false, ((mkRat (661677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [57, 157, 164, 10, 53, 54], ⟨areaIndex (0, 1, 6), false, ((mkRat (152031) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [179, 42, 17, 10, 8, 177], ⟨areaIndex (3, 4, 6), true, ((mkRat (15657) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [179, 42, 17, 10, 165, 41, 178], ⟨areaIndex (4, 6, 9), true, ((mkRat (32413) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [62, 46, 30, 174, 27, 167, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (58993) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [65, 42, 36, 32, 170, 169, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (51909) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [66, 168, 38, 34, 21, 24, 173], ⟨areaIndex (1, 5, 6), true, ((mkRat (5031) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [69, 50, 47, 175, 169, 24, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (98111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [72, 51, 49, 182, 166, 32, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (12647) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [176, 14, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (150339) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [178, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (31673) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 183], ⟨areaIndex (3, 4, 8), true, ((mkRat (151993) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [190, 1, 27, 8, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (8463) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 14, 172, 9, 71], ⟨areaIndex (0, 2, 5), true, ((mkRat (98971) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [191, 19, 41, 4, 186, 11, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (6793) 62500))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [39, 36, 35, 42, 33, 176, 64], ⟨areaIndex (5, 6, 7), true, ((mkRat (130959) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [172, 192, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (31849) 100000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [36, 38, 194], ⟨areaIndex (2, 5, 7), true, ((mkRat (316959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [52, 21, 192, 2, 13, 193, 187], ⟨areaIndex (3, 5, 9), true, ((mkRat (63647) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [52, 21, 192, 2, 188, 184, 34], ⟨areaIndex (4, 5, 6), true, ((mkRat (114683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [180, 185, 17, 2, 8, 191, 181], ⟨areaIndex (3, 4, 5), true, ((mkRat (59067) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [180, 185, 17, 2, 189, 186, 182], ⟨areaIndex (4, 5, 9), true, ((mkRat (130907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [57, 199, 14, 9, 57], ⟨areaIndex (0, 3, 5), false, ((mkRat (165389) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [57, 181, 188, 10, 53, 54], ⟨areaIndex (0, 1, 6), false, ((mkRat (759933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [201, 42, 17, 10, 8, 199], ⟨areaIndex (3, 4, 6), true, ((mkRat (19577) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [201, 42, 17, 10, 189, 41, 200], ⟨areaIndex (4, 6, 9), true, ((mkRat (6489) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [62, 46, 30, 193, 27, 190, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (11799) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [69, 50, 47, 197, 191, 24, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (1533) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [198, 14, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (300683) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [200, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (316907) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 205], ⟨areaIndex (3, 4, 8), true, ((mkRat (30399) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [49, 204, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (15789) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [21, 15, 196, 1, 22, 14, 56], ⟨areaIndex (1, 5, 7), true, ((mkRat (165017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [202, 185, 17, 2, 8, 191, 203], ⟨areaIndex (3, 4, 5), true, ((mkRat (236303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [202, 185, 17, 2, 208, 206, 204], ⟨areaIndex (4, 5, 9), true, ((mkRat (130957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [57, 212, 14, 9, 57], ⟨areaIndex (0, 3, 5), false, ((mkRat (661521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [57, 203, 207, 10, 53, 54], ⟨areaIndex (0, 1, 6), false, ((mkRat (47493) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [214, 42, 17, 10, 8, 212], ⟨areaIndex (3, 4, 6), true, ((mkRat (156629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [214, 42, 17, 10, 208, 41, 213], ⟨areaIndex (4, 6, 9), true, ((mkRat (64907) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [66, 210, 38, 34, 21, 24, 211], ⟨areaIndex (1, 5, 6), true, ((mkRat (100621) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [213, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (316957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [215, 218, 17, 2, 8, 191, 216], ⟨areaIndex (3, 4, 5), true, ((mkRat (29539) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [215, 218, 17, 2, 219, 206, 217], ⟨areaIndex (4, 5, 9), true, ((mkRat (13097) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [57, 220, 14, 9, 57], ⟨areaIndex (0, 3, 5), false, ((mkRat (82689) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [57, 216, 207, 10, 53, 54], ⟨areaIndex (0, 1, 6), false, ((mkRat (6079) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [222, 42, 17, 10, 8, 220], ⟨areaIndex (3, 4, 6), true, ((mkRat (19579) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [222, 42, 17, 10, 219, 41, 221], ⟨areaIndex (4, 6, 9), true, ((mkRat (129823) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [221, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (31697) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [223, 218, 17, 2, 8, 191, 224], ⟨areaIndex (3, 4, 5), true, ((mkRat (118157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [223, 218, 17, 2, 226, 206, 225], ⟨areaIndex (4, 5, 9), true, ((mkRat (130973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [57, 227, 14, 9, 57], ⟨areaIndex (0, 3, 5), false, ((mkRat (66151) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [57, 224, 207, 10, 53, 54], ⟨areaIndex (0, 1, 6), false, ((mkRat (11873) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [229, 42, 17, 10, 226, 41, 228], ⟨areaIndex (4, 6, 9), true, ((mkRat (5193) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [228, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (316973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [230, 218, 17, 2, 232, 206, 231], ⟨areaIndex (4, 5, 9), true, ((mkRat (65487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [229, 42, 17, 10, 232, 41, 233], ⟨areaIndex (4, 6, 9), true, ((mkRat (64913) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [49, 234, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (157913) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 7 (0, 2, 7) true, [((mkRat (-279) 1000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 195 (0, 2, 4) true, [((mkRat (-31849) 100000), []), (1, [1])]⟩,
    ⟨.endpoint 12 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 33 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 35 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 45 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 39 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 209 (3, 4, 8) false, [((mkRat (-130399) 100000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 48 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 27 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 21 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 46 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 205 (4, 8, 9) false, [((mkRat (-11799) 100000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 41 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 9 (0, 3, 5) true, [((mkRat (-279) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 10 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 14 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 207 (0, 4, 6) false, [((mkRat (-300683) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 235 (4, 6, 7) true, [((mkRat (-157913) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (2, 7, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (-1, [1, 5]), (1, [1, 9]), (-1, [4, 11]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩],
    [⟨0, 2, true, ((mkRat (48393) 500000))⟩,
    ⟨1, 1, true, ((mkRat (316411) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (31849) 100000))⟩,
    ⟨3, 11, true, ((mkRat (735747) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (95053) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (480379) 500000))⟩,
    ⟨6, 3, false, ((mkRat (152163) 500000))⟩,
    ⟨6, 8, true, ((mkRat (815471) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (440763) 500000))⟩,
    ⟨8, 9, true, ((mkRat (405091) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (431617) 1000000))⟩,
    ⟨10, 9, false, ((mkRat (881751) 1000000))⟩,
    ⟨11, 0, false, ((mkRat (244551) 250000))⟩,
    ⟨12, 5, false, ((mkRat (151721) 200000))⟩,
    ⟨13, 12, false, ((mkRat (220381) 250000))⟩,
    ⟨14, 13, false, ((mkRat (106247) 125000))⟩,
    ⟨15, 12, true, ((mkRat (34833) 100000))⟩,
    ⟨15, 13, true, ((mkRat (317803) 1000000))⟩,
    ⟨16, 5, true, ((mkRat (290673) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (30769) 250000))⟩,
    ⟨18, 4, true, ((mkRat (120629) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (312381) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (622603) 1000000))⟩,
    ⟨21, 2, false, ((mkRat (200533) 500000))⟩,
    ⟨22, 4, false, ((mkRat (142191) 250000))⟩,
    ⟨0, 2, true, ((mkRat (48399) 500000))⟩,
    ⟨3, 11, true, ((mkRat (735779) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (2971) 31250))⟩,
    ⟨5, 1, false, ((mkRat (960491) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (81549) 100000))⟩,
    ⟨8, 9, true, ((mkRat (405109) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (431641) 1000000))⟩,
    ⟨11, 0, false, ((mkRat (978187) 1000000))⟩,
    ⟨12, 5, false, ((mkRat (758511) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (348349) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (158909) 500000))⟩,
    ⟨17, 7, true, ((mkRat (123237) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (312399) 1000000))⟩,
    ⟨21, 2, false, ((mkRat (401053) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (35537) 62500))⟩,
    ⟨0, 2, true, ((mkRat (3873) 40000))⟩,
    ⟨3, 11, true, ((mkRat (735793) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (960471) 1000000))⟩,
    ⟨8, 9, true, ((mkRat (25321) 62500))⟩,
    ⟨9, 10, true, ((mkRat (431651) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (158921) 500000))⟩,
    ⟨17, 7, true, ((mkRat (7703) 62500))⟩,
    ⟨22, 4, false, ((mkRat (284287) 500000))⟩],
    [((mkRat (347) 500), (mkRat (978187) 1000000)), ((mkRat (31849) 100000), (mkRat (960471) 1000000)), ((mkRat (3873) 40000), (mkRat (401053) 1000000)), ((mkRat (2971) 31250), (mkRat (152163) 500000)), ((mkRat (120629) 1000000), (mkRat (284287) 500000)), ((mkRat (290673) 1000000), (mkRat (758511) 1000000)), ((mkRat (312399) 1000000), (mkRat (907) 1000)), ((mkRat (7703) 62500), (mkRat (622603) 1000000)), ((mkRat (81549) 100000), 1), ((mkRat (25321) 62500), (mkRat (881751) 1000000)), ((mkRat (431651) 1000000), (mkRat (440763) 500000)), ((mkRat (735793) 1000000), 1), ((mkRat (348349) 1000000), (mkRat (220381) 250000)), ((mkRat (158921) 500000), (mkRat (106247) 125000))]⟩⟩

def bittt_node_rmpppmmmmpppmmmmStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (60681) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (309981) 1000000), (mkRat (907) 1000)), ((mkRat (30457) 250000), (mkRat (625609) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]

def bittt_node_rmpppmmmmpppmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))

def bittt_node_rmpppmmmmpppmmmmStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmmStage0Facts1 : List SFact := bittt_node_rmpppmmmmpppmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmStage0Facts0
theorem bittt_node_rmpppmmmmpppmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts0 bittt_node_rmpppmmmmpppmmmmStage0SignData1 = some bittt_node_rmpppmmmmpppmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmmStage0Facts2 : List SFact := bittt_node_rmpppmmmmpppmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmStage0Facts1
theorem bittt_node_rmpppmmmmpppmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts1 bittt_node_rmpppmmmmpppmmmmStage0SignData2 = some bittt_node_rmpppmmmmpppmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmmStage0Facts3 : List SFact := bittt_node_rmpppmmmmpppmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmStage0Facts2
theorem bittt_node_rmpppmmmmpppmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts2 bittt_node_rmpppmmmmpppmmmmStage0SignData3 = some bittt_node_rmpppmmmmpppmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmmStage0Facts4 : List SFact := bittt_node_rmpppmmmmpppmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmStage0Facts3
theorem bittt_node_rmpppmmmmpppmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts3 bittt_node_rmpppmmmmpppmmmmStage0SignData4 = some bittt_node_rmpppmmmmpppmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmmStage0.signs.drop 32).take 6
def bittt_node_rmpppmmmmpppmmmmStage0Facts5 : List SFact := bittt_node_rmpppmmmmpppmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmStage0Facts4
theorem bittt_node_rmpppmmmmpppmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts4 bittt_node_rmpppmmmmpppmmmmStage0SignData5 = some bittt_node_rmpppmmmmpppmmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts0 bittt_node_rmpppmmmmpppmmmmStage0.signs = some bittt_node_rmpppmmmmpppmmmmStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppmmmmStage0SignData1 ++ (bittt_node_rmpppmmmmpppmmmmStage0SignData2 ++ (bittt_node_rmpppmmmmpppmmmmStage0SignData3 ++ (bittt_node_rmpppmmmmpppmmmmStage0SignData4 ++ (bittt_node_rmpppmmmmpppmmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts0 steps = some bittt_node_rmpppmmmmpppmmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmStage0Signs4_checked (bittt_node_rmpppmmmmpppmmmmStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage0.area.seeds (64,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Seeds_checked : bittt_node_rmpppmmmmpppmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmStage0Seeds0_checked, bittt_node_rmpppmmmmpppmmmmStage0Seeds1_checked, bittt_node_rmpppmmmmpppmmmmStage0Seeds2_checked, bittt_node_rmpppmmmmpppmmmmStage0Seeds3_checked, bittt_node_rmpppmmmmpppmmmmStage0Seeds4_checked, bittt_node_rmpppmmmmpppmmmmStage0Seeds5_checked, bittt_node_rmpppmmmmpppmmmmStage0Seeds6_checked, bittt_node_rmpppmmmmpppmmmmStage0Seeds7_checked, bittt_node_rmpppmmmmpppmmmmStage0Seeds8_checked]

def bittt_node_rmpppmmmmpppmmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (60681) 200000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨257, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (203477557) 250000000))⟩,
    ⟨127, false, ((mkRat (2410616887) 2500000000))⟩,
    ⟨137, false, ((mkRat (19729) 25000))⟩,
    ⟨157, false, ((mkRat (4348145757) 6250000000))⟩,
    ⟨234, false, ((mkRat (35430432419) 45350000000))⟩,
    ⟨235, false, ((mkRat (56419581427297) 90700000000000))⟩,
    ⟨247, false, ((mkRat (2205514687) 2500000000))⟩,
    ⟨248, false, ((mkRat (394577) 500000))⟩,
    ⟨257, false, ((mkRat (4851979243) 6250000000))⟩,
    ⟨358, false, ((mkRat (193735511083) 250000000000))⟩,
    ⟨457, false, ((mkRat (8008089189) 12500000000))⟩,
    ⟨345, false, ((mkRat (619351) 1000000))⟩,
    ⟨467, false, ((mkRat (348103) 500000))⟩,
    ⟨25, true, ((mkRat (2941) 31250))⟩,
    ⟨57, true, ((mkRat (55589) 500000))⟩,
    ⟨124, true, ((mkRat (26301) 250000))⟩,
    ⟨245, true, ((mkRat (779) 8000))⟩,
    ⟨134, true, ((mkRat (63819) 500000))⟩,
    ⟨124, true, ((mkRat (359) 3125))⟩,
    ⟨147, true, ((mkRat (23831) 250000))⟩,
    ⟨245, true, ((mkRat (118639) 1000000))⟩,
    ⟨157, true, ((mkRat (155031) 1000000))⟩,
    ⟨139, true, ((mkRat (1329) 12500))⟩,
    ⟨457, true, ((mkRat (4433) 31250))⟩,
    ⟨136, true, ((mkRat (112851) 1000000))⟩,
    ⟨346, true, ((mkRat (22869) 200000))⟩,
    ⟨456, true, ((mkRat (49229) 500000))⟩,
    ⟨567, true, ((mkRat (127543) 1000000))⟩,
    ⟨16, false, ((mkRat (794149) 1000000))⟩,
    ⟨46, true, ((mkRat (142229) 500000))⟩,
    ⟨234, true, ((mkRat (60069) 200000))⟩,
    ⟨257, true, ((mkRat (313543) 1000000))⟩,
    ⟨345, true, ((mkRat (26221) 125000))⟩,
    ⟨456, true, ((mkRat (22161) 200000))⟩,
    ⟨457, true, ((mkRat (206677) 1000000))⟩,
    ⟨46, false, ((mkRat (97329) 125000))⟩,
    ⟨469, true, ((mkRat (11399) 100000))⟩,
    ⟨459, true, ((mkRat (117239) 1000000))⟩,
    ⟨35, false, ((mkRat (688583) 1000000))⟩,
    ⟨346, true, ((mkRat (141519) 1000000))⟩,
    ⟨469, true, ((mkRat (60697) 500000))⟩,
    ⟨359, true, ((mkRat (119469) 1000000))⟩,
    ⟨489, true, ((mkRat (114919) 1000000))⟩,
    ⟨146, true, ((mkRat (101449) 1000000))⟩,
    ⟨467, true, ((mkRat (290347) 1000000))⟩,
    ⟨156, true, ((mkRat (99539) 1000000))⟩,
    ⟨149, true, ((mkRat (24289) 250000))⟩,
    ⟨239, true, ((mkRat (120697) 1000000))⟩,
    ⟨46, false, ((mkRat (23651) 31250))⟩,
    ⟨46, true, ((mkRat (59361) 200000))⟩,
    ⟨49, true, ((mkRat (303239) 1000000))⟩,
    ⟨234, true, ((mkRat (327519) 1000000))⟩,
    ⟨348, true, ((mkRat (300919) 1000000))⟩,
    ⟨467, true, ((mkRat (153697) 500000))⟩,
    ⟨134, true, ((mkRat (130143) 1000000))⟩,
    ⟨124, true, ((mkRat (118397) 1000000))⟩,
    ⟨147, true, ((mkRat (95739) 1000000))⟩,
    ⟨25, true, ((mkRat (95337) 1000000))⟩,
    ⟨245, true, ((mkRat (119621) 1000000))⟩,
    ⟨157, true, ((mkRat (158243) 1000000))⟩,
    ⟨135, true, ((mkRat (33879) 250000))⟩,
    ⟨139, true, ((mkRat (53883) 500000))⟩,
    ⟨136, true, ((mkRat (28309) 250000))⟩,
    ⟨567, true, ((mkRat (129013) 1000000))⟩,
    ⟨16, false, ((mkRat (198441) 250000))⟩,
    ⟨257, true, ((mkRat (315013) 1000000))⟩,
    ⟨359, true, ((mkRat (124893) 1000000))⟩,
    ⟨456, true, ((mkRat (112759) 1000000))⟩,
    ⟨345, true, ((mkRat (220249) 1000000))⟩,
    ⟨459, true, ((mkRat (62919) 500000))⟩,
    ⟨35, false, ((mkRat (339051) 500000))⟩,
    ⟨136, true, ((mkRat (56883) 500000))⟩,
    ⟨346, true, ((mkRat (18143) 125000))⟩,
    ⟨469, true, ((mkRat (126337) 1000000))⟩,
    ⟨489, true, ((mkRat (58751) 500000))⟩,
    ⟨146, true, ((mkRat (2047) 20000))⟩,
    ⟨156, true, ((mkRat (99877) 1000000))⟩,
    ⟨149, true, ((mkRat (97457) 1000000))⟩,
    ⟨239, true, ((mkRat (124327) 1000000))⟩,
    ⟨16, false, ((mkRat (396617) 500000))⟩,
    ⟨46, false, ((mkRat (753207) 1000000))⟩,
    ⟨46, true, ((mkRat (298759) 1000000))⟩,
    ⟨49, true, ((mkRat (155919) 500000))⟩,
    ⟨234, true, ((mkRat (41393) 125000))⟩,
    ⟨348, true, ((mkRat (151751) 500000))⟩,
    ⟨467, true, ((mkRat (312337) 1000000))⟩,
    ⟨134, true, ((mkRat (65219) 500000))⟩,
    ⟨124, true, ((mkRat (118621) 1000000))⟩,
    ⟨147, true, ((mkRat (19153) 200000))⟩,
    ⟨25, true, ((mkRat (95779) 1000000))⟩,
    ⟨245, true, ((mkRat (119683) 1000000))⟩,
    ⟨157, true, ((mkRat (7919) 50000))⟩,
    ⟨135, true, ((mkRat (68329) 500000))⟩,
    ⟨139, true, ((mkRat (53941) 500000))⟩,
    ⟨567, true, ((mkRat (64623) 500000))⟩,
    ⟨257, true, ((mkRat (157623) 500000))⟩,
    ⟨359, true, ((mkRat (5013) 40000))⟩,
    ⟨456, true, ((mkRat (113031) 1000000))⟩,
    ⟨345, true, ((mkRat (221259) 1000000))⟩,
    ⟨459, true, ((mkRat (25567) 200000))⟩,
    ⟨35, false, ((mkRat (169273) 250000))⟩,
    ⟨136, true, ((mkRat (28523) 250000))⟩,
    ⟨346, true, ((mkRat (145499) 1000000))⟩,
    ⟨469, true, ((mkRat (63921) 500000))⟩,
    ⟨489, true, ((mkRat (58903) 500000))⟩,
    ⟨146, true, ((mkRat (102427) 1000000))⟩,
    ⟨156, true, ((mkRat (24973) 250000))⟩,
    ⟨149, true, ((mkRat (24373) 250000))⟩,
    ⟨239, true, ((mkRat (124811) 1000000))⟩,
    ⟨16, false, ((mkRat (198227) 250000))⟩,
    ⟨46, false, ((mkRat (188213) 250000))⟩,
    ⟨46, true, ((mkRat (299031) 1000000))⟩,
    ⟨49, true, ((mkRat (62767) 200000))⟩,
    ⟨234, true, ((mkRat (331499) 1000000))⟩,
    ⟨348, true, ((mkRat (151903) 500000))⟩,
    ⟨467, true, ((mkRat (156921) 500000))⟩,
    ⟨134, true, ((mkRat (16309) 125000))⟩,
    ⟨124, true, ((mkRat (23727) 200000))⟩,
    ⟨147, true, ((mkRat (95767) 1000000))⟩,
    ⟨25, true, ((mkRat (95807) 1000000))⟩,
    ⟨245, true, ((mkRat (119687) 1000000))⟩,
    ⟨157, true, ((mkRat (158401) 1000000))⟩,
    ⟨135, true, ((mkRat (136779) 1000000))⟩,
    ⟨139, true, ((mkRat (21579) 200000))⟩,
    ⟨359, true, ((mkRat (6269) 50000))⟩,
    ⟨456, true, ((mkRat (14133) 125000))⟩,
    ⟨345, true, ((mkRat (221377) 1000000))⟩,
    ⟨459, true, ((mkRat (128307) 1000000))⟩,
    ⟨35, false, ((mkRat (338487) 500000))⟩,
    ⟨136, true, ((mkRat (114129) 1000000))⟩,
    ⟨346, true, ((mkRat (7277) 50000))⟩,
    ⟨469, true, ((mkRat (128187) 1000000))⟩,
    ⟨489, true, ((mkRat (58921) 500000))⟩,
    ⟨146, true, ((mkRat (51217) 500000))⟩,
    ⟨156, true, ((mkRat (49947) 500000))⟩,
    ⟨149, true, ((mkRat (12187) 125000))⟩,
    ⟨239, true, ((mkRat (62429) 500000))⟩,
    ⟨16, false, ((mkRat (792871) 1000000))⟩,
    ⟨46, false, ((mkRat (752811) 1000000))⟩,
    ⟨46, true, ((mkRat (37383) 125000))⟩,
    ⟨49, true, ((mkRat (314307) 1000000))⟩,
    ⟨348, true, ((mkRat (151921) 500000))⟩,
    ⟨134, true, ((mkRat (130477) 1000000))⟩,
    ⟨124, true, ((mkRat (29659) 250000))⟩,
    ⟨25, true, ((mkRat (95809) 1000000))⟩,
    ⟨135, true, ((mkRat (136793) 1000000))⟩,
    ⟨139, true, ((mkRat (107897) 1000000))⟩,
    ⟨359, true, ((mkRat (62693) 500000))⟩,
    ⟨456, true, ((mkRat (113067) 1000000))⟩,
    ⟨345, true, ((mkRat (13837) 62500))⟩,
    ⟨459, true, ((mkRat (128411) 1000000))⟩,
    ⟨35, false, ((mkRat (676959) 1000000))⟩,
    ⟨136, true, ((mkRat (114133) 1000000))⟩,
    ⟨346, true, ((mkRat (72773) 500000))⟩,
    ⟨469, true, ((mkRat (128267) 1000000))⟩,
    ⟨489, true, ((mkRat (117847) 1000000))⟩,
    ⟨146, true, ((mkRat (20487) 200000))⟩,
    ⟨149, true, ((mkRat (97497) 1000000))⟩,
    ⟨16, false, ((mkRat (792867) 1000000))⟩,
    ⟨46, false, ((mkRat (150561) 200000))⟩,
    ⟨46, true, ((mkRat (299067) 1000000))⟩,
    ⟨49, true, ((mkRat (314411) 1000000))⟩,
    ⟨348, true, ((mkRat (303847) 1000000))⟩,
    ⟨135, true, ((mkRat (27359) 200000))⟩,
    ⟨456, true, ((mkRat (28267) 250000))⟩,
    ⟨345, true, ((mkRat (221393) 1000000))⟩,
    ⟨459, true, ((mkRat (25687) 200000))⟩,
    ⟨35, false, ((mkRat (338479) 500000))⟩,
    ⟨136, true, ((mkRat (57067) 500000))⟩,
    ⟨469, true, ((mkRat (25657) 200000))⟩,
    ⟨16, false, ((mkRat (396433) 500000))⟩,
    ⟨46, true, ((mkRat (74767) 250000))⟩,
    ⟨49, true, ((mkRat (62887) 200000))⟩,
    ⟨459, true, ((mkRat (3211) 25000))⟩,
    ⟨469, true, ((mkRat (128289) 1000000))⟩,
    ⟨49, true, ((mkRat (7861) 25000))⟩,
    ⟨459, true, ((mkRat (128441) 1000000))⟩,
    ⟨469, true, ((mkRat (12829) 100000))⟩,
    ⟨467, true, ((mkRat (31429) 100000))⟩]
theorem bittt_node_rmpppmmmmpppmmmmStage0Records_eq : bittt_node_rmpppmmmmpppmmmmStage0Records = bittt_node_rmpppmmmmpppmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmmStage0Area0_checked :
    bittt_node_rmpppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Area1_checked :
    bittt_node_rmpppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Area2_checked :
    bittt_node_rmpppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Area3_checked :
    bittt_node_rmpppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Area4_checked :
    bittt_node_rmpppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Area5_checked :
    bittt_node_rmpppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Area6_checked :
    bittt_node_rmpppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Area7_checked :
    bittt_node_rmpppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Area8_checked :
    bittt_node_rmpppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Area9_checked :
    bittt_node_rmpppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Area10_checked :
    bittt_node_rmpppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Area11_checked :
    bittt_node_rmpppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Area12_checked :
    bittt_node_rmpppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Area13_checked :
    bittt_node_rmpppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Area_checked :
    bittt_node_rmpppmmmmpppmmmmStage0.area.check .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12)] bittt_node_rmpppmmmmpppmmmmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmStage0Area0_checked, bittt_node_rmpppmmmmpppmmmmStage0Area1_checked, bittt_node_rmpppmmmmpppmmmmStage0Area2_checked, bittt_node_rmpppmmmmpppmmmmStage0Area3_checked, bittt_node_rmpppmmmmpppmmmmStage0Area4_checked, bittt_node_rmpppmmmmpppmmmmStage0Area5_checked, bittt_node_rmpppmmmmpppmmmmStage0Area6_checked, bittt_node_rmpppmmmmpppmmmmStage0Area7_checked, bittt_node_rmpppmmmmpppmmmmStage0Area8_checked, bittt_node_rmpppmmmmpppmmmmStage0Area9_checked, bittt_node_rmpppmmmmpppmmmmStage0Area10_checked, bittt_node_rmpppmmmmpppmmmmStage0Area11_checked, bittt_node_rmpppmmmmpppmmmmStage0Area12_checked, bittt_node_rmpppmmmmpppmmmmStage0Area13_checked]

theorem bittt_node_rmpppmmmmpppmmmmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Factors_checked : bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmStage0Factors0_checked, bittt_node_rmpppmmmmpppmmmmStage0Factors1_checked, bittt_node_rmpppmmmmpppmmmmStage0Factors2_checked]

def bittt_node_rmpppmmmmpppmmmmStage0CutData1 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmmmmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (48969) 50000)), ((mkRat (316269) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (304629) 1000000)), ((mkRat (59991) 500000), (mkRat (24351) 40000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (309981) 1000000), (mkRat (907) 1000)), ((mkRat (30457) 250000), (mkRat (625609) 1000000)), ((mkRat (81331) 100000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0CutData1 = some bittt_node_rmpppmmmmpppmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage0CutData2 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppmmmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (48969) 50000)), ((mkRat (316269) 1000000), (mkRat (48969) 50000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (304629) 1000000)), ((mkRat (59991) 500000), (mkRat (582417) 1000000)), ((mkRat (145079) 500000), (mkRat (768873) 1000000)), ((mkRat (155199) 500000), (mkRat (907) 1000)), ((mkRat (30457) 250000), (mkRat (15631) 25000)), ((mkRat (81331) 100000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage0CutBox1 bittt_node_rmpppmmmmpppmmmmStage0CutData2 = some bittt_node_rmpppmmmmpppmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage0CutData3 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppmmmmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (48969) 50000)), ((mkRat (316269) 1000000), (mkRat (962747) 1000000)), ((mkRat (47479) 500000), (mkRat (91249) 226750)), ((mkRat (47479) 500000), (mkRat (304629) 1000000)), ((mkRat (59991) 500000), (mkRat (582417) 1000000)), ((mkRat (145079) 500000), (mkRat (768873) 1000000)), ((mkRat (155199) 500000), (mkRat (907) 1000)), ((mkRat (30457) 250000), (mkRat (15631) 25000)), ((mkRat (815037) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (367321) 500000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage0CutBox2 bittt_node_rmpppmmmmpppmmmmStage0CutData3 = some bittt_node_rmpppmmmmpppmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage0CutData4 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppmmmmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (978927) 1000000)), ((mkRat (316269) 1000000), (mkRat (962747) 1000000)), ((mkRat (47479) 500000), (mkRat (91249) 226750)), ((mkRat (47479) 500000), (mkRat (304629) 1000000)), ((mkRat (59991) 500000), (mkRat (582417) 1000000)), ((mkRat (145079) 500000), (mkRat (768873) 1000000)), ((mkRat (155199) 500000), (mkRat (907) 1000)), ((mkRat (30457) 250000), (mkRat (15631) 25000)), ((mkRat (815037) 1000000), 1), ((mkRat (40323) 100000), (mkRat (110227) 125000)), ((mkRat (107671) 250000), (mkRat (881861) 1000000)), ((mkRat (367321) 500000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage0CutBox3 bittt_node_rmpppmmmmpppmmmmStage0CutData4 = some bittt_node_rmpppmmmmpppmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage0CutData5 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppmmmmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (978927) 1000000)), ((mkRat (316269) 1000000), (mkRat (962747) 1000000)), ((mkRat (47479) 500000), (mkRat (91249) 226750)), ((mkRat (47479) 500000), (mkRat (304629) 1000000)), ((mkRat (59991) 500000), (mkRat (582383) 1000000)), ((mkRat (145079) 500000), (mkRat (76033) 100000)), ((mkRat (155199) 500000), (mkRat (907) 1000)), ((mkRat (30457) 250000), (mkRat (15631) 25000)), ((mkRat (815037) 1000000), 1), ((mkRat (40323) 100000), (mkRat (110227) 125000)), ((mkRat (107671) 250000), (mkRat (881861) 1000000)), ((mkRat (367321) 500000), 1), ((mkRat (13899) 40000), (mkRat (881809) 1000000)), ((mkRat (313381) 1000000), (mkRat (2657) 3125))]
theorem bittt_node_rmpppmmmmpppmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage0CutBox4 bittt_node_rmpppmmmmpppmmmmStage0CutData5 = some bittt_node_rmpppmmmmpppmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage0CutData6 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmpppmmmmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (978927) 1000000)), ((mkRat (316269) 1000000), (mkRat (962747) 1000000)), ((mkRat (47479) 500000), (mkRat (91249) 226750)), ((mkRat (47479) 500000), (mkRat (304629) 1000000)), ((mkRat (4823) 40000), (mkRat (582383) 1000000)), ((mkRat (290393) 1000000), (mkRat (76033) 100000)), ((mkRat (310697) 1000000), (mkRat (907) 1000)), ((mkRat (61237) 500000), (mkRat (15631) 25000)), ((mkRat (815037) 1000000), 1), ((mkRat (40323) 100000), (mkRat (110227) 125000)), ((mkRat (107671) 250000), (mkRat (881861) 1000000)), ((mkRat (367321) 500000), 1), ((mkRat (13899) 40000), (mkRat (881809) 1000000)), ((mkRat (157953) 500000), (mkRat (2657) 3125))]
theorem bittt_node_rmpppmmmmpppmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage0CutBox5 bittt_node_rmpppmmmmpppmmmmStage0CutData6 = some bittt_node_rmpppmmmmpppmmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage0CutData7 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmpppmmmmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (978927) 1000000)), ((mkRat (316269) 1000000), (mkRat (962747) 1000000)), ((mkRat (48299) 500000), (mkRat (401129) 1000000)), ((mkRat (47479) 500000), (mkRat (304629) 1000000)), ((mkRat (4823) 40000), (mkRat (22827) 40000)), ((mkRat (290393) 1000000), (mkRat (76033) 100000)), ((mkRat (310697) 1000000), (mkRat (907) 1000)), ((mkRat (61237) 500000), (mkRat (624563) 1000000)), ((mkRat (815037) 1000000), 1), ((mkRat (40323) 100000), (mkRat (110227) 125000)), ((mkRat (107671) 250000), (mkRat (881809) 1000000)), ((mkRat (367321) 500000), 1), ((mkRat (13899) 40000), (mkRat (881809) 1000000)), ((mkRat (157953) 500000), (mkRat (2657) 3125))]
theorem bittt_node_rmpppmmmmpppmmmmStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage0CutBox6 bittt_node_rmpppmmmmpppmmmmStage0CutData7 = some bittt_node_rmpppmmmmpppmmmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage0CutData8 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmpppmmmmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (978927) 1000000)), ((mkRat (39549) 125000), (mkRat (960877) 1000000)), ((mkRat (48299) 500000), (mkRat (401129) 1000000)), ((mkRat (95001) 1000000), (mkRat (9519) 31250)), ((mkRat (4823) 40000), (mkRat (22827) 40000)), ((mkRat (290393) 1000000), (mkRat (76033) 100000)), ((mkRat (310697) 1000000), (mkRat (907) 1000)), ((mkRat (61237) 500000), (mkRat (624563) 1000000)), ((mkRat (815037) 1000000), 1), ((mkRat (40323) 100000), (mkRat (110227) 125000)), ((mkRat (107671) 250000), (mkRat (881809) 1000000)), ((mkRat (735603) 1000000), 1), ((mkRat (13899) 40000), (mkRat (881809) 1000000)), ((mkRat (157953) 500000), (mkRat (2657) 3125))]
theorem bittt_node_rmpppmmmmpppmmmmStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage0CutBox7 bittt_node_rmpppmmmmpppmmmmStage0CutData8 = some bittt_node_rmpppmmmmpppmmmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage0CutData9 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmpppmmmmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (978927) 1000000)), ((mkRat (39549) 125000), (mkRat (960877) 1000000)), ((mkRat (48299) 500000), (mkRat (401129) 1000000)), ((mkRat (95001) 1000000), (mkRat (9519) 31250)), ((mkRat (4823) 40000), (mkRat (22827) 40000)), ((mkRat (290393) 1000000), (mkRat (76033) 100000)), ((mkRat (310697) 1000000), (mkRat (907) 1000)), ((mkRat (61237) 500000), (mkRat (624563) 1000000)), ((mkRat (163033) 200000), 1), ((mkRat (80977) 200000), (mkRat (220441) 250000)), ((mkRat (431337) 1000000), (mkRat (440781) 500000)), ((mkRat (735603) 1000000), 1), ((mkRat (13899) 40000), (mkRat (881809) 1000000)), ((mkRat (157953) 500000), (mkRat (2657) 3125))]
theorem bittt_node_rmpppmmmmpppmmmmStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage0CutBox8 bittt_node_rmpppmmmmpppmmmmStage0CutData9 = some bittt_node_rmpppmmmmpppmmmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage0CutData10 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmpppmmmmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (1223) 1250)), ((mkRat (39549) 125000), (mkRat (960877) 1000000)), ((mkRat (48299) 500000), (mkRat (401129) 1000000)), ((mkRat (95001) 1000000), (mkRat (9519) 31250)), ((mkRat (4823) 40000), (mkRat (22827) 40000)), ((mkRat (290393) 1000000), (mkRat (18971) 25000)), ((mkRat (310697) 1000000), (mkRat (907) 1000)), ((mkRat (61237) 500000), (mkRat (624563) 1000000)), ((mkRat (163033) 200000), 1), ((mkRat (80977) 200000), (mkRat (220441) 250000)), ((mkRat (431337) 1000000), (mkRat (440781) 500000)), ((mkRat (735603) 1000000), 1), ((mkRat (69607) 200000), (mkRat (440777) 500000)), ((mkRat (157953) 500000), (mkRat (34007) 40000))]
theorem bittt_node_rmpppmmmmpppmmmmStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage0CutBox9 bittt_node_rmpppmmmmpppmmmmStage0CutData10 = some bittt_node_rmpppmmmmpppmmmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage0CutData11 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmpppmmmmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (1223) 1250)), ((mkRat (39549) 125000), (mkRat (960877) 1000000)), ((mkRat (48299) 500000), (mkRat (401129) 1000000)), ((mkRat (95001) 1000000), (mkRat (9519) 31250)), ((mkRat (120611) 1000000), (mkRat (22827) 40000)), ((mkRat (290647) 1000000), (mkRat (18971) 25000)), ((mkRat (155377) 500000), (mkRat (907) 1000)), ((mkRat (30753) 250000), (mkRat (624563) 1000000)), ((mkRat (163033) 200000), 1), ((mkRat (80977) 200000), (mkRat (220441) 250000)), ((mkRat (431337) 1000000), (mkRat (440781) 500000)), ((mkRat (735603) 1000000), 1), ((mkRat (69607) 200000), (mkRat (440777) 500000)), ((mkRat (317597) 1000000), (mkRat (34007) 40000))]
theorem bittt_node_rmpppmmmmpppmmmmStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage0CutBox10 bittt_node_rmpppmmmmpppmmmmStage0CutData11 = some bittt_node_rmpppmmmmpppmmmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage0CutData12 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.updates.drop 55).take 3
def bittt_node_rmpppmmmmpppmmmmStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (1223) 1250)), ((mkRat (39549) 125000), (mkRat (960877) 1000000)), ((mkRat (48299) 500000), (mkRat (4011) 10000)), ((mkRat (95001) 1000000), (mkRat (9519) 31250)), ((mkRat (120611) 1000000), (mkRat (569021) 1000000)), ((mkRat (290647) 1000000), (mkRat (18971) 25000)), ((mkRat (155377) 500000), (mkRat (907) 1000)), ((mkRat (30753) 250000), (mkRat (624531) 1000000)), ((mkRat (163033) 200000), 1), ((mkRat (80977) 200000), (mkRat (220441) 250000)), ((mkRat (431337) 1000000), (mkRat (440781) 500000)), ((mkRat (735603) 1000000), 1), ((mkRat (69607) 200000), (mkRat (440777) 500000)), ((mkRat (317597) 1000000), (mkRat (34007) 40000))]
theorem bittt_node_rmpppmmmmpppmmmmStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage0CutBox11 bittt_node_rmpppmmmmpppmmmmStage0CutData12 = some bittt_node_rmpppmmmmpppmmmmStage0CutBox12 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0.coordinate.updates = some bittt_node_rmpppmmmmpppmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmmmmStage0CutData1 ++ (bittt_node_rmpppmmmmpppmmmmStage0CutData2 ++ (bittt_node_rmpppmmmmpppmmmmStage0CutData3 ++ (bittt_node_rmpppmmmmpppmmmmStage0CutData4 ++ (bittt_node_rmpppmmmmpppmmmmStage0CutData5 ++ (bittt_node_rmpppmmmmpppmmmmStage0CutData6 ++ (bittt_node_rmpppmmmmpppmmmmStage0CutData7 ++ (bittt_node_rmpppmmmmpppmmmmStage0CutData8 ++ (bittt_node_rmpppmmmmpppmmmmStage0CutData9 ++ (bittt_node_rmpppmmmmpppmmmmStage0CutData10 ++ (bittt_node_rmpppmmmmpppmmmmStage0CutData11 ++ (bittt_node_rmpppmmmmpppmmmmStage0CutData12)))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmmmmStage0CutBox12 = bittt_node_rmpppmmmmpppmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage0Input updates = some bittt_node_rmpppmmmmpppmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage0Cut11_checked (bittt_node_rmpppmmmmpppmmmmStage0Cut12_checked)))))))))))))

theorem bittt_node_rmpppmmmmpppmmmmStage0Coordinate_checked :
    bittt_node_rmpppmmmmpppmmmmStage0.coordinate.check .bittt bittt_node_rmpppmmmmpppmmmmStage0Input bittt_node_rmpppmmmmpppmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmmmStage0Factors_checked bittt_node_rmpppmmmmpppmmmmStage0Cuts_checked

theorem bittt_node_rmpppmmmmpppmmmmStage0_checked : bittt_node_rmpppmmmmpppmmmmStage0.check .bittt bittt_node_rmpppmmmmpppmmmmStage0Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmmmStage0Signs_checked bittt_node_rmpppmmmmpppmmmmStage0Area_checked (bittt_node_rmpppmmmmpppmmmmStage0Records_eq ▸ bittt_node_rmpppmmmmpppmmmmStage0Coordinate_checked)

def bittt_node_rmpppmmmmpppmmmmStage1Input : Box := [((mkRat (347) 500), (mkRat (1223) 1250)), ((mkRat (39549) 125000), (mkRat (960877) 1000000)), ((mkRat (48299) 500000), (mkRat (4011) 10000)), ((mkRat (95001) 1000000), (mkRat (9519) 31250)), ((mkRat (120611) 1000000), (mkRat (569021) 1000000)), ((mkRat (290647) 1000000), (mkRat (18971) 25000)), ((mkRat (155377) 500000), (mkRat (907) 1000)), ((mkRat (30753) 250000), (mkRat (624531) 1000000)), ((mkRat (163033) 200000), 1), ((mkRat (80977) 200000), (mkRat (220441) 250000)), ((mkRat (431337) 1000000), (mkRat (440781) 500000)), ((mkRat (735603) 1000000), 1), ((mkRat (69607) 200000), (mkRat (440777) 500000)), ((mkRat (317597) 1000000), (mkRat (34007) 40000))]

def bittt_node_rmpppmmmmpppmmmmStage1Facts0 : List SFact := (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))

def bittt_node_rmpppmmmmpppmmmmStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmmStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmmStage1Facts1 : List SFact := bittt_node_rmpppmmmmpppmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmStage1Facts0
theorem bittt_node_rmpppmmmmpppmmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts0 bittt_node_rmpppmmmmpppmmmmStage1SignData1 = some bittt_node_rmpppmmmmpppmmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmmStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmmStage1Facts2 : List SFact := bittt_node_rmpppmmmmpppmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmStage1Facts1
theorem bittt_node_rmpppmmmmpppmmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts1 bittt_node_rmpppmmmmpppmmmmStage1SignData2 = some bittt_node_rmpppmmmmpppmmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmmStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmmStage1Facts3 : List SFact := bittt_node_rmpppmmmmpppmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmStage1Facts2
theorem bittt_node_rmpppmmmmpppmmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts2 bittt_node_rmpppmmmmpppmmmmStage1SignData3 = some bittt_node_rmpppmmmmpppmmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmmStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmmStage1Facts4 : List SFact := bittt_node_rmpppmmmmpppmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmStage1Facts3
theorem bittt_node_rmpppmmmmpppmmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts3 bittt_node_rmpppmmmmpppmmmmStage1SignData4 = some bittt_node_rmpppmmmmpppmmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmmStage1.signs.drop 32).take 6
def bittt_node_rmpppmmmmpppmmmmStage1Facts5 : List SFact := bittt_node_rmpppmmmmpppmmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmStage1Facts4
theorem bittt_node_rmpppmmmmpppmmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts4 bittt_node_rmpppmmmmpppmmmmStage1SignData5 = some bittt_node_rmpppmmmmpppmmmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts0 bittt_node_rmpppmmmmpppmmmmStage1.signs = some bittt_node_rmpppmmmmpppmmmmStage1Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppmmmmStage1SignData1 ++ (bittt_node_rmpppmmmmpppmmmmStage1SignData2 ++ (bittt_node_rmpppmmmmpppmmmmStage1SignData3 ++ (bittt_node_rmpppmmmmpppmmmmStage1SignData4 ++ (bittt_node_rmpppmmmmpppmmmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts0 steps = some bittt_node_rmpppmmmmpppmmmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmStage1Signs4_checked (bittt_node_rmpppmmmmpppmmmmStage1Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppmmmmStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage1.area.seeds (64,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Seeds_checked : bittt_node_rmpppmmmmpppmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmStage1Seeds0_checked, bittt_node_rmpppmmmmpppmmmmStage1Seeds1_checked, bittt_node_rmpppmmmmpppmmmmStage1Seeds2_checked, bittt_node_rmpppmmmmpppmmmmStage1Seeds3_checked, bittt_node_rmpppmmmmpppmmmmStage1Seeds4_checked, bittt_node_rmpppmmmmpppmmmmStage1Seeds5_checked, bittt_node_rmpppmmmmpppmmmmStage1Seeds6_checked, bittt_node_rmpppmmmmpppmmmmStage1Seeds7_checked, bittt_node_rmpppmmmmpppmmmmStage1Seeds8_checked]

def bittt_node_rmpppmmmmpppmmmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (39549) 125000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (274319291) 312500000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨257, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (1175152571) 1250000000))⟩,
    ⟨13, false, ((mkRat (1223) 1250))⟩,
    ⟨14, false, ((mkRat (11641737) 39062500))⟩,
    ⟨18, false, ((mkRat (539075163) 625000000))⟩,
    ⟨24, false, ((mkRat (960877) 1000000))⟩,
    ⟨34, false, ((mkRat (495411546701) 500000000000))⟩,
    ⟨35, false, ((mkRat (373594609311) 500000000000))⟩,
    ⟨47, false, ((mkRat (192307104023) 200000000000))⟩,
    ⟨48, false, ((mkRat (811678979397) 1000000000000))⟩,
    ⟨127, false, ((mkRat (29619535709) 31250000000))⟩,
    ⟨137, false, ((mkRat (392583) 500000))⟩,
    ⟨157, false, ((mkRat (169024408851) 250000000000))⟩,
    ⟨234, false, ((mkRat (7724079301) 10000000000))⟩,
    ⟨235, false, ((mkRat (29863842691) 50000000000))⟩,
    ⟨247, false, ((mkRat (219705653431) 250000000000))⟩,
    ⟨248, false, ((mkRat (786561) 1000000))⟩,
    ⟨257, false, ((mkRat (48162775409) 62500000000))⟩,
    ⟨358, false, ((mkRat (192864751479) 250000000000))⟩,
    ⟨457, false, ((mkRat (638935731687) 1000000000000))⟩,
    ⟨345, false, ((mkRat (77353) 125000))⟩,
    ⟨467, false, ((mkRat (692823) 1000000))⟩,
    ⟨25, true, ((mkRat (4891) 50000))⟩,
    ⟨135, true, ((mkRat (24063) 250000))⟩,
    ⟨134, true, ((mkRat (6557) 62500))⟩,
    ⟨124, true, ((mkRat (21651) 200000))⟩,
    ⟨245, true, ((mkRat (2499) 25000))⟩,
    ⟨345, true, ((mkRat (58137) 500000))⟩,
    ⟨346, true, ((mkRat (123731) 1000000))⟩,
    ⟨134, true, ((mkRat (26509) 200000))⟩,
    ⟨124, true, ((mkRat (28891) 250000))⟩,
    ⟨147, true, ((mkRat (95719) 1000000))⟩,
    ⟨245, true, ((mkRat (125233) 1000000))⟩,
    ⟨135, true, ((mkRat (17371) 125000))⟩,
    ⟨157, true, ((mkRat (161343) 1000000))⟩,
    ⟨139, true, ((mkRat (6683) 62500))⟩,
    ⟨136, true, ((mkRat (2289) 20000))⟩,
    ⟨456, true, ((mkRat (52439) 500000))⟩,
    ⟨567, true, ((mkRat (129779) 1000000))⟩,
    ⟨46, true, ((mkRat (145439) 500000))⟩,
    ⟨234, true, ((mkRat (309731) 1000000))⟩,
    ⟨257, true, ((mkRat (315779) 1000000))⟩,
    ⟨345, true, ((mkRat (111899) 500000))⟩,
    ⟨456, true, ((mkRat (56287) 500000))⟩,
    ⟨457, true, ((mkRat (107043) 500000))⟩,
    ⟨459, true, ((mkRat (59709) 500000))⟩,
    ⟨46, false, ((mkRat (7719) 10000))⟩,
    ⟨35, false, ((mkRat (337013) 500000))⟩,
    ⟨136, true, ((mkRat (11493) 100000))⟩,
    ⟨346, true, ((mkRat (75999) 500000))⟩,
    ⟨469, true, ((mkRat (30577) 250000))⟩,
    ⟨359, true, ((mkRat (60063) 500000))⟩,
    ⟨489, true, ((mkRat (115031) 1000000))⟩,
    ⟨146, true, ((mkRat (10267) 100000))⟩,
    ⟨467, true, ((mkRat (298919) 1000000))⟩,
    ⟨156, true, ((mkRat (12529) 125000))⟩,
    ⟨149, true, ((mkRat (97767) 1000000))⟩,
    ⟨239, true, ((mkRat (30523) 250000))⟩,
    ⟨16, false, ((mkRat (77047) 100000))⟩,
    ⟨46, true, ((mkRat (149287) 500000))⟩,
    ⟨49, true, ((mkRat (152709) 500000))⟩,
    ⟨234, true, ((mkRat (168999) 500000))⟩,
    ⟨348, true, ((mkRat (301031) 1000000))⟩,
    ⟨467, true, ((mkRat (77077) 250000))⟩,
    ⟨134, true, ((mkRat (135069) 1000000))⟩,
    ⟨124, true, ((mkRat (3743) 31250))⟩,
    ⟨147, true, ((mkRat (96217) 1000000))⟩,
    ⟨25, true, ((mkRat (98391) 1000000))⟩,
    ⟨245, true, ((mkRat (63217) 500000))⟩,
    ⟨157, true, ((mkRat (82451) 500000))⟩,
    ⟨139, true, ((mkRat (21711) 200000))⟩,
    ⟨567, true, ((mkRat (65353) 500000))⟩,
    ⟨257, true, ((mkRat (158353) 500000))⟩,
    ⟨359, true, ((mkRat (25351) 200000))⟩,
    ⟨456, true, ((mkRat (28587) 250000))⟩,
    ⟨345, true, ((mkRat (116869) 500000))⟩,
    ⟨459, true, ((mkRat (63871) 500000))⟩,
    ⟨35, false, ((mkRat (332043) 500000))⟩,
    ⟨16, false, ((mkRat (23889) 31250))⟩,
    ⟨346, true, ((mkRat (31133) 200000))⟩,
    ⟨469, true, ((mkRat (31903) 250000))⟩,
    ⟨489, true, ((mkRat (2941) 25000))⟩,
    ⟨146, true, ((mkRat (103719) 1000000))⟩,
    ⟨156, true, ((mkRat (1572) 15625))⟩,
    ⟨149, true, ((mkRat (98071) 1000000))⟩,
    ⟨239, true, ((mkRat (62943) 500000))⟩,
    ⟨46, true, ((mkRat (75087) 250000))⟩,
    ⟨49, true, ((mkRat (156871) 500000))⟩,
    ⟨234, true, ((mkRat (68333) 200000))⟩,
    ⟨348, true, ((mkRat (7591) 25000))⟩,
    ⟨467, true, ((mkRat (78403) 250000))⟩,
    ⟨134, true, ((mkRat (16921) 125000))⟩,
    ⟨124, true, ((mkRat (60027) 500000))⟩,
    ⟨147, true, ((mkRat (77) 800))⟩,
    ⟨25, true, ((mkRat (24733) 250000))⟩,
    ⟨245, true, ((mkRat (63257) 500000))⟩,
    ⟨157, true, ((mkRat (2578) 15625))⟩,
    ⟨139, true, ((mkRat (108673) 1000000))⟩,
    ⟨567, true, ((mkRat (130919) 1000000))⟩,
    ⟨257, true, ((mkRat (316919) 1000000))⟩,
    ⟨359, true, ((mkRat (5089) 40000))⟩,
    ⟨456, true, ((mkRat (114639) 1000000))⟩,
    ⟨345, true, ((mkRat (4711) 20000))⟩,
    ⟨459, true, ((mkRat (130049) 1000000))⟩,
    ⟨35, false, ((mkRat (331137) 500000))⟩,
    ⟨16, false, ((mkRat (760827) 1000000))⟩,
    ⟨346, true, ((mkRat (31269) 200000))⟩,
    ⟨469, true, ((mkRat (323) 2500))⟩,
    ⟨489, true, ((mkRat (117949) 1000000))⟩,
    ⟨146, true, ((mkRat (103809) 1000000))⟩,
    ⟨156, true, ((mkRat (50309) 500000))⟩,
    ⟨149, true, ((mkRat (98107) 1000000))⟩,
    ⟨239, true, ((mkRat (126379) 1000000))⟩,
    ⟨46, true, ((mkRat (300639) 1000000))⟩,
    ⟨49, true, ((mkRat (316049) 1000000))⟩,
    ⟨234, true, ((mkRat (68469) 200000))⟩,
    ⟨348, true, ((mkRat (303949) 1000000))⟩,
    ⟨467, true, ((mkRat (197) 625))⟩,
    ⟨134, true, ((mkRat (33851) 250000))⟩,
    ⟨124, true, ((mkRat (120073) 1000000))⟩,
    ⟨25, true, ((mkRat (98969) 1000000))⟩,
    ⟨245, true, ((mkRat (126519) 1000000))⟩,
    ⟨157, true, ((mkRat (165013) 1000000))⟩,
    ⟨139, true, ((mkRat (108687) 1000000))⟩,
    ⟨359, true, ((mkRat (25457) 200000))⟩,
    ⟨456, true, ((mkRat (57339) 500000))⟩,
    ⟨345, true, ((mkRat (236147) 1000000))⟩,
    ⟨459, true, ((mkRat (13073) 100000))⟩,
    ⟨35, false, ((mkRat (661677) 1000000))⟩,
    ⟨16, false, ((mkRat (152031) 200000))⟩,
    ⟨346, true, ((mkRat (15657) 100000))⟩,
    ⟨469, true, ((mkRat (32413) 250000))⟩,
    ⟨489, true, ((mkRat (58993) 500000))⟩,
    ⟨146, true, ((mkRat (51909) 500000))⟩,
    ⟨156, true, ((mkRat (5031) 50000))⟩,
    ⟨149, true, ((mkRat (98111) 1000000))⟩,
    ⟨239, true, ((mkRat (12647) 100000))⟩,
    ⟨46, true, ((mkRat (150339) 500000))⟩,
    ⟨49, true, ((mkRat (31673) 100000))⟩,
    ⟨348, true, ((mkRat (151993) 500000))⟩,
    ⟨134, true, ((mkRat (8463) 62500))⟩,
    ⟨25, true, ((mkRat (98971) 1000000))⟩,
    ⟨139, true, ((mkRat (6793) 62500))⟩,
    ⟨567, true, ((mkRat (130959) 1000000))⟩,
    ⟨24, true, ((mkRat (31849) 100000))⟩,
    ⟨257, true, ((mkRat (316959) 1000000))⟩,
    ⟨359, true, ((mkRat (63647) 500000))⟩,
    ⟨456, true, ((mkRat (114683) 1000000))⟩,
    ⟨345, true, ((mkRat (59067) 250000))⟩,
    ⟨459, true, ((mkRat (130907) 1000000))⟩,
    ⟨35, false, ((mkRat (165389) 250000))⟩,
    ⟨16, false, ((mkRat (759933) 1000000))⟩,
    ⟨346, true, ((mkRat (19577) 125000))⟩,
    ⟨469, true, ((mkRat (6489) 50000))⟩,
    ⟨489, true, ((mkRat (11799) 100000))⟩,
    ⟨149, true, ((mkRat (1533) 15625))⟩,
    ⟨46, true, ((mkRat (300683) 1000000))⟩,
    ⟨49, true, ((mkRat (316907) 1000000))⟩,
    ⟨348, true, ((mkRat (30399) 100000))⟩,
    ⟨467, true, ((mkRat (15789) 50000))⟩,
    ⟨157, true, ((mkRat (165017) 1000000))⟩,
    ⟨345, true, ((mkRat (236303) 1000000))⟩,
    ⟨459, true, ((mkRat (130957) 1000000))⟩,
    ⟨35, false, ((mkRat (661521) 1000000))⟩,
    ⟨16, false, ((mkRat (47493) 62500))⟩,
    ⟨346, true, ((mkRat (156629) 1000000))⟩,
    ⟨469, true, ((mkRat (64907) 500000))⟩,
    ⟨156, true, ((mkRat (100621) 1000000))⟩,
    ⟨49, true, ((mkRat (316957) 1000000))⟩,
    ⟨345, true, ((mkRat (29539) 125000))⟩,
    ⟨459, true, ((mkRat (13097) 100000))⟩,
    ⟨35, false, ((mkRat (82689) 125000))⟩,
    ⟨16, false, ((mkRat (6079) 8000))⟩,
    ⟨346, true, ((mkRat (19579) 125000))⟩,
    ⟨469, true, ((mkRat (129823) 1000000))⟩,
    ⟨49, true, ((mkRat (31697) 100000))⟩,
    ⟨345, true, ((mkRat (118157) 500000))⟩,
    ⟨459, true, ((mkRat (130973) 1000000))⟩,
    ⟨35, false, ((mkRat (66151) 100000))⟩,
    ⟨16, false, ((mkRat (11873) 15625))⟩,
    ⟨469, true, ((mkRat (5193) 40000))⟩,
    ⟨49, true, ((mkRat (316973) 1000000))⟩,
    ⟨459, true, ((mkRat (65487) 500000))⟩,
    ⟨469, true, ((mkRat (64913) 500000))⟩,
    ⟨467, true, ((mkRat (157913) 500000))⟩]
theorem bittt_node_rmpppmmmmpppmmmmStage1Records_eq : bittt_node_rmpppmmmmpppmmmmStage1Records = bittt_node_rmpppmmmmpppmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmmStage1Area0_checked :
    bittt_node_rmpppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Area1_checked :
    bittt_node_rmpppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Area2_checked :
    bittt_node_rmpppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Area3_checked :
    bittt_node_rmpppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Area4_checked :
    bittt_node_rmpppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Area5_checked :
    bittt_node_rmpppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Area6_checked :
    bittt_node_rmpppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Area7_checked :
    bittt_node_rmpppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Area8_checked :
    bittt_node_rmpppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Area9_checked :
    bittt_node_rmpppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Area10_checked :
    bittt_node_rmpppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Area11_checked :
    bittt_node_rmpppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Area12_checked :
    bittt_node_rmpppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Area13_checked :
    bittt_node_rmpppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records (156,9) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Area_checked :
    bittt_node_rmpppmmmmpppmmmmStage1.area.check .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 9)] bittt_node_rmpppmmmmpppmmmmStage1Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmStage1Area0_checked, bittt_node_rmpppmmmmpppmmmmStage1Area1_checked, bittt_node_rmpppmmmmpppmmmmStage1Area2_checked, bittt_node_rmpppmmmmpppmmmmStage1Area3_checked, bittt_node_rmpppmmmmpppmmmmStage1Area4_checked, bittt_node_rmpppmmmmpppmmmmStage1Area5_checked, bittt_node_rmpppmmmmpppmmmmStage1Area6_checked, bittt_node_rmpppmmmmpppmmmmStage1Area7_checked, bittt_node_rmpppmmmmpppmmmmStage1Area8_checked, bittt_node_rmpppmmmmpppmmmmStage1Area9_checked, bittt_node_rmpppmmmmpppmmmmStage1Area10_checked, bittt_node_rmpppmmmmpppmmmmStage1Area11_checked, bittt_node_rmpppmmmmpppmmmmStage1Area12_checked, bittt_node_rmpppmmmmpppmmmmStage1Area13_checked]

theorem bittt_node_rmpppmmmmpppmmmmStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmStage1.coordinate.factors (16,7)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Factors_checked : bittt_node_rmpppmmmmpppmmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmStage1Factors0_checked, bittt_node_rmpppmmmmpppmmmmStage1Factors1_checked, bittt_node_rmpppmmmmpppmmmmStage1Factors2_checked]

def bittt_node_rmpppmmmmpppmmmmStage1CutData1 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmmmmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (1223) 1250)), ((mkRat (31849) 100000), (mkRat (960877) 1000000)), ((mkRat (48393) 500000), (mkRat (4011) 10000)), ((mkRat (95053) 1000000), (mkRat (9519) 31250)), ((mkRat (120611) 1000000), (mkRat (569021) 1000000)), ((mkRat (290647) 1000000), (mkRat (18971) 25000)), ((mkRat (155377) 500000), (mkRat (907) 1000)), ((mkRat (30753) 250000), (mkRat (624531) 1000000)), ((mkRat (163033) 200000), 1), ((mkRat (80977) 200000), (mkRat (220441) 250000)), ((mkRat (431337) 1000000), (mkRat (440781) 500000)), ((mkRat (735747) 1000000), 1), ((mkRat (69607) 200000), (mkRat (440777) 500000)), ((mkRat (317597) 1000000), (mkRat (34007) 40000))]
theorem bittt_node_rmpppmmmmpppmmmmStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1CutData1 = some bittt_node_rmpppmmmmpppmmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage1CutData2 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppmmmmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (1223) 1250)), ((mkRat (31849) 100000), (mkRat (480379) 500000)), ((mkRat (48393) 500000), (mkRat (4011) 10000)), ((mkRat (95053) 1000000), (mkRat (152163) 500000)), ((mkRat (120611) 1000000), (mkRat (569021) 1000000)), ((mkRat (290647) 1000000), (mkRat (18971) 25000)), ((mkRat (155377) 500000), (mkRat (907) 1000)), ((mkRat (30753) 250000), (mkRat (624531) 1000000)), ((mkRat (815471) 1000000), 1), ((mkRat (405091) 1000000), (mkRat (220441) 250000)), ((mkRat (431337) 1000000), (mkRat (440763) 500000)), ((mkRat (735747) 1000000), 1), ((mkRat (69607) 200000), (mkRat (440777) 500000)), ((mkRat (317597) 1000000), (mkRat (34007) 40000))]
theorem bittt_node_rmpppmmmmpppmmmmStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage1CutBox1 bittt_node_rmpppmmmmpppmmmmStage1CutData2 = some bittt_node_rmpppmmmmpppmmmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage1CutData3 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppmmmmStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (244551) 250000)), ((mkRat (31849) 100000), (mkRat (480379) 500000)), ((mkRat (48393) 500000), (mkRat (4011) 10000)), ((mkRat (95053) 1000000), (mkRat (152163) 500000)), ((mkRat (120611) 1000000), (mkRat (569021) 1000000)), ((mkRat (290647) 1000000), (mkRat (151721) 200000)), ((mkRat (155377) 500000), (mkRat (907) 1000)), ((mkRat (30753) 250000), (mkRat (624531) 1000000)), ((mkRat (815471) 1000000), 1), ((mkRat (405091) 1000000), (mkRat (881751) 1000000)), ((mkRat (431617) 1000000), (mkRat (440763) 500000)), ((mkRat (735747) 1000000), 1), ((mkRat (69607) 200000), (mkRat (220381) 250000)), ((mkRat (317597) 1000000), (mkRat (34007) 40000))]
theorem bittt_node_rmpppmmmmpppmmmmStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage1CutBox2 bittt_node_rmpppmmmmpppmmmmStage1CutData3 = some bittt_node_rmpppmmmmpppmmmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage1CutData4 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppmmmmStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (244551) 250000)), ((mkRat (31849) 100000), (mkRat (480379) 500000)), ((mkRat (48393) 500000), (mkRat (4011) 10000)), ((mkRat (95053) 1000000), (mkRat (152163) 500000)), ((mkRat (120611) 1000000), (mkRat (569021) 1000000)), ((mkRat (290673) 1000000), (mkRat (151721) 200000)), ((mkRat (155377) 500000), (mkRat (907) 1000)), ((mkRat (30769) 250000), (mkRat (624531) 1000000)), ((mkRat (815471) 1000000), 1), ((mkRat (405091) 1000000), (mkRat (881751) 1000000)), ((mkRat (431617) 1000000), (mkRat (440763) 500000)), ((mkRat (735747) 1000000), 1), ((mkRat (34833) 100000), (mkRat (220381) 250000)), ((mkRat (317803) 1000000), (mkRat (106247) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage1CutBox3 bittt_node_rmpppmmmmpppmmmmStage1CutData4 = some bittt_node_rmpppmmmmpppmmmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage1CutData5 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppmmmmStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (244551) 250000)), ((mkRat (31849) 100000), (mkRat (480379) 500000)), ((mkRat (48393) 500000), (mkRat (200533) 500000)), ((mkRat (95053) 1000000), (mkRat (152163) 500000)), ((mkRat (120629) 1000000), (mkRat (142191) 250000)), ((mkRat (290673) 1000000), (mkRat (151721) 200000)), ((mkRat (312381) 1000000), (mkRat (907) 1000)), ((mkRat (30769) 250000), (mkRat (622603) 1000000)), ((mkRat (815471) 1000000), 1), ((mkRat (405091) 1000000), (mkRat (881751) 1000000)), ((mkRat (431617) 1000000), (mkRat (440763) 500000)), ((mkRat (735747) 1000000), 1), ((mkRat (34833) 100000), (mkRat (220381) 250000)), ((mkRat (317803) 1000000), (mkRat (106247) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage1CutBox4 bittt_node_rmpppmmmmpppmmmmStage1CutData5 = some bittt_node_rmpppmmmmpppmmmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage1CutData6 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmpppmmmmStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (244551) 250000)), ((mkRat (31849) 100000), (mkRat (960491) 1000000)), ((mkRat (48399) 500000), (mkRat (200533) 500000)), ((mkRat (2971) 31250), (mkRat (152163) 500000)), ((mkRat (120629) 1000000), (mkRat (142191) 250000)), ((mkRat (290673) 1000000), (mkRat (151721) 200000)), ((mkRat (312381) 1000000), (mkRat (907) 1000)), ((mkRat (30769) 250000), (mkRat (622603) 1000000)), ((mkRat (81549) 100000), 1), ((mkRat (405091) 1000000), (mkRat (881751) 1000000)), ((mkRat (431617) 1000000), (mkRat (440763) 500000)), ((mkRat (735779) 1000000), 1), ((mkRat (34833) 100000), (mkRat (220381) 250000)), ((mkRat (317803) 1000000), (mkRat (106247) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmStage1Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage1CutBox5 bittt_node_rmpppmmmmpppmmmmStage1CutData6 = some bittt_node_rmpppmmmmpppmmmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage1CutData7 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmpppmmmmStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (978187) 1000000)), ((mkRat (31849) 100000), (mkRat (960491) 1000000)), ((mkRat (48399) 500000), (mkRat (200533) 500000)), ((mkRat (2971) 31250), (mkRat (152163) 500000)), ((mkRat (120629) 1000000), (mkRat (142191) 250000)), ((mkRat (290673) 1000000), (mkRat (758511) 1000000)), ((mkRat (312381) 1000000), (mkRat (907) 1000)), ((mkRat (30769) 250000), (mkRat (622603) 1000000)), ((mkRat (81549) 100000), 1), ((mkRat (405109) 1000000), (mkRat (881751) 1000000)), ((mkRat (431641) 1000000), (mkRat (440763) 500000)), ((mkRat (735779) 1000000), 1), ((mkRat (348349) 1000000), (mkRat (220381) 250000)), ((mkRat (317803) 1000000), (mkRat (106247) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmStage1Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage1CutBox6 bittt_node_rmpppmmmmpppmmmmStage1CutData7 = some bittt_node_rmpppmmmmpppmmmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage1CutData8 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmpppmmmmStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (978187) 1000000)), ((mkRat (31849) 100000), (mkRat (960491) 1000000)), ((mkRat (48399) 500000), (mkRat (401053) 1000000)), ((mkRat (2971) 31250), (mkRat (152163) 500000)), ((mkRat (120629) 1000000), (mkRat (35537) 62500)), ((mkRat (290673) 1000000), (mkRat (758511) 1000000)), ((mkRat (312399) 1000000), (mkRat (907) 1000)), ((mkRat (123237) 1000000), (mkRat (622603) 1000000)), ((mkRat (81549) 100000), 1), ((mkRat (405109) 1000000), (mkRat (881751) 1000000)), ((mkRat (431641) 1000000), (mkRat (440763) 500000)), ((mkRat (735779) 1000000), 1), ((mkRat (348349) 1000000), (mkRat (220381) 250000)), ((mkRat (158909) 500000), (mkRat (106247) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmStage1Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage1CutBox7 bittt_node_rmpppmmmmpppmmmmStage1CutData8 = some bittt_node_rmpppmmmmpppmmmmStage1CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage1CutData9 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmpppmmmmStage1CutBox9 : Box := [((mkRat (347) 500), (mkRat (978187) 1000000)), ((mkRat (31849) 100000), (mkRat (960471) 1000000)), ((mkRat (3873) 40000), (mkRat (401053) 1000000)), ((mkRat (2971) 31250), (mkRat (152163) 500000)), ((mkRat (120629) 1000000), (mkRat (35537) 62500)), ((mkRat (290673) 1000000), (mkRat (758511) 1000000)), ((mkRat (312399) 1000000), (mkRat (907) 1000)), ((mkRat (123237) 1000000), (mkRat (622603) 1000000)), ((mkRat (81549) 100000), 1), ((mkRat (25321) 62500), (mkRat (881751) 1000000)), ((mkRat (431651) 1000000), (mkRat (440763) 500000)), ((mkRat (735793) 1000000), 1), ((mkRat (348349) 1000000), (mkRat (220381) 250000)), ((mkRat (158909) 500000), (mkRat (106247) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmStage1Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage1CutBox8 bittt_node_rmpppmmmmpppmmmmStage1CutData9 = some bittt_node_rmpppmmmmpppmmmmStage1CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmStage1CutData10 : List Cut := (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.updates.drop 45).take 3
def bittt_node_rmpppmmmmpppmmmmStage1CutBox10 : Box := [((mkRat (347) 500), (mkRat (978187) 1000000)), ((mkRat (31849) 100000), (mkRat (960471) 1000000)), ((mkRat (3873) 40000), (mkRat (401053) 1000000)), ((mkRat (2971) 31250), (mkRat (152163) 500000)), ((mkRat (120629) 1000000), (mkRat (284287) 500000)), ((mkRat (290673) 1000000), (mkRat (758511) 1000000)), ((mkRat (312399) 1000000), (mkRat (907) 1000)), ((mkRat (7703) 62500), (mkRat (622603) 1000000)), ((mkRat (81549) 100000), 1), ((mkRat (25321) 62500), (mkRat (881751) 1000000)), ((mkRat (431651) 1000000), (mkRat (440763) 500000)), ((mkRat (735793) 1000000), 1), ((mkRat (348349) 1000000), (mkRat (220381) 250000)), ((mkRat (158921) 500000), (mkRat (106247) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmStage1Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage1CutBox9 bittt_node_rmpppmmmmpppmmmmStage1CutData10 = some bittt_node_rmpppmmmmpppmmmmStage1CutBox10 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1.coordinate.updates = some bittt_node_rmpppmmmmpppmmmmStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmmmmStage1CutData1 ++ (bittt_node_rmpppmmmmpppmmmmStage1CutData2 ++ (bittt_node_rmpppmmmmpppmmmmStage1CutData3 ++ (bittt_node_rmpppmmmmpppmmmmStage1CutData4 ++ (bittt_node_rmpppmmmmpppmmmmStage1CutData5 ++ (bittt_node_rmpppmmmmpppmmmmStage1CutData6 ++ (bittt_node_rmpppmmmmpppmmmmStage1CutData7 ++ (bittt_node_rmpppmmmmpppmmmmStage1CutData8 ++ (bittt_node_rmpppmmmmpppmmmmStage1CutData9 ++ (bittt_node_rmpppmmmmpppmmmmStage1CutData10)))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmmmmStage1CutBox10 = bittt_node_rmpppmmmmpppmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage1Input updates = some bittt_node_rmpppmmmmpppmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage1Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage1Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmStage1Cut9_checked (bittt_node_rmpppmmmmpppmmmmStage1Cut10_checked)))))))))))

theorem bittt_node_rmpppmmmmpppmmmmStage1Coordinate_checked :
    bittt_node_rmpppmmmmpppmmmmStage1.coordinate.check .bittt bittt_node_rmpppmmmmpppmmmmStage1Input bittt_node_rmpppmmmmpppmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmmmStage1Factors_checked bittt_node_rmpppmmmmpppmmmmStage1Cuts_checked

theorem bittt_node_rmpppmmmmpppmmmmStage1_checked : bittt_node_rmpppmmmmpppmmmmStage1.check .bittt bittt_node_rmpppmmmmpppmmmmStage1Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmmmStage1Signs_checked bittt_node_rmpppmmmmpppmmmmStage1Area_checked (bittt_node_rmpppmmmmpppmmmmStage1Records_eq ▸ bittt_node_rmpppmmmmpppmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
