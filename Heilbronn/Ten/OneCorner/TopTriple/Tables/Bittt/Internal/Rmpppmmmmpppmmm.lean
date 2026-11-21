module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppmmmmpppmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmpppmmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-2444547363) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-576305917) 226750000000)),
    .box (1, 5, 8) true ((mkRat (19320109311) 250000000000)),
    .box (1, 6, 8) true ((mkRat (20577371101) 250000000000)),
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
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (60681) 200000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (387929837) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (203477557) 250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19729) 25000))),
    (.cap (2, 3, 4) true .box, ((mkRat (35430432419) 45350000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (56419581427297) 90700000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (2205514687) 2500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (193735511083) 250000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [46, 7, 11], ⟨areaIndex (3, 4, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 11, 5, 7, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (2941) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [20, 1, 23, 0, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (102577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [58, 7, 19, 6, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (53279) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [59, 8, 34, 6, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (28307) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 1, 23, 6, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (63819) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [16, 11, 27, 1, 18, 6, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [61, 15, 33, 3, 24, 9, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (1329) 12500))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [61, 13, 6, 25, 1, 34, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (49229) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [60, 46, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (785123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [64, 11, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (142229) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [28, 30, 60], ⟨areaIndex (2, 3, 4), true, ((mkRat (74807) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [42, 18, 57, 2, 6, 61, 67], ⟨areaIndex (3, 4, 5), true, ((mkRat (3276) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [42, 18, 57, 2, 66, 22, 30], ⟨areaIndex (4, 5, 6), true, ((mkRat (22161) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 62, 7, 2, 12, 24, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 68, 11, 7, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (688687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [71, 34, 13, 8, 0, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (89) 800))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [71, 34, 13, 8, 6, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (141483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [71, 34, 13, 8, 12, 33, 70], ⟨areaIndex (4, 6, 9), true, ((mkRat (60689) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [65, 69, 13, 11, 10, 33, 35], ⟨areaIndex (3, 5, 9), true, ((mkRat (477) 4000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [50, 36, 26, 63, 23, 32, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (114919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [51, 73, 30, 28, 18, 62, 21], ⟨areaIndex (1, 5, 6), true, ((mkRat (12173) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 4, 7, false⟩, [51, 73, 30, 28, 53, 54], ⟨areaIndex (4, 6, 7), false, ((mkRat (378689) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [52, 34, 31, 28, 17, 61, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (49089) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [55, 40, 37, 75, 61, 21, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (24289) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [78, 41, 39, 74, 67, 28, 29], ⟨areaIndex (2, 3, 9), true, ((mkRat (118323) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [43, 72, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (3183) 4000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 73, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (189217) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [69, 11, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (59361) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [70, 11, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [28, 30, 73], ⟨areaIndex (2, 3, 4), true, ((mkRat (327483) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 37, 76], ⟨areaIndex (3, 4, 8), true, ((mkRat (300919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [87, 1, 23, 6, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (130143) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 77, 6, 72, 11, 83], ⟨areaIndex (1, 3, 5), true, ((mkRat (132927) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [88, 15, 33, 3, 80, 9, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (53883) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [88, 57, 6, 18, 1, 27, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (58067) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [42, 18, 57, 2, 10, 90, 81], ⟨areaIndex (3, 5, 9), true, ((mkRat (1948) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [42, 18, 57, 2, 84, 79, 30], ⟨areaIndex (4, 5, 6), true, ((mkRat (112441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [82, 77, 13, 2, 6, 88, 73], ⟨areaIndex (3, 4, 5), true, ((mkRat (109051) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [82, 77, 13, 2, 85, 80, 74], ⟨areaIndex (4, 5, 9), true, ((mkRat (31299) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 94, 11, 7, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (680249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [96, 34, 13, 8, 0, 89], ⟨areaIndex (1, 3, 6), true, ((mkRat (113053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [96, 34, 13, 8, 6, 94], ⟨areaIndex (3, 4, 6), true, ((mkRat (18049) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [96, 34, 13, 8, 85, 33, 95], ⟨areaIndex (4, 6, 9), true, ((mkRat (126131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [50, 36, 26, 90, 23, 87, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (58751) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [51, 98, 30, 28, 18, 89, 21], ⟨areaIndex (1, 5, 6), true, ((mkRat (12219) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [52, 34, 31, 28, 17, 88, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (98553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [55, 40, 37, 92, 88, 21, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (97457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [78, 41, 39, 99, 86, 28, 29], ⟨areaIndex (2, 3, 9), true, ((mkRat (1903) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [43, 97, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (793947) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 98, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (753959) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [93, 11, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (298441) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [95, 11, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (77799) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [28, 30, 98], ⟨areaIndex (2, 3, 4), true, ((mkRat (41299) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 37, 100], ⟨areaIndex (3, 4, 8), true, ((mkRat (151751) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [110, 1, 23, 6, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (65219) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [27, 11, 91, 7, 56], ⟨areaIndex (0, 2, 5), true, ((mkRat (1472) 15625))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 101, 6, 97, 11, 106], ⟨areaIndex (1, 3, 5), true, ((mkRat (134071) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [111, 15, 33, 3, 103, 9, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (53941) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [111, 112, 6, 18, 1, 27, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (58087) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [42, 18, 112, 2, 10, 114, 104], ⟨areaIndex (3, 5, 9), true, ((mkRat (125089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [42, 18, 112, 2, 107, 102, 30], ⟨areaIndex (4, 5, 6), true, ((mkRat (112629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [105, 101, 13, 2, 6, 111, 98], ⟨areaIndex (3, 4, 5), true, ((mkRat (43839) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [105, 101, 13, 2, 108, 103, 99], ⟨areaIndex (4, 5, 9), true, ((mkRat (127131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 118, 11, 7, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (169789) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [120, 34, 13, 8, 0, 113], ⟨areaIndex (1, 3, 6), true, ((mkRat (113391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [120, 34, 13, 8, 6, 118], ⟨areaIndex (3, 4, 6), true, ((mkRat (72387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [120, 34, 13, 8, 108, 33, 119], ⟨areaIndex (4, 6, 9), true, ((mkRat (1993) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [50, 36, 26, 114, 23, 110, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (58903) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [51, 122, 30, 28, 18, 113, 21], ⟨areaIndex (1, 5, 6), true, ((mkRat (3059) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [52, 34, 31, 28, 17, 111, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (98597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [55, 40, 37, 116, 111, 21, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (24373) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [78, 41, 39, 123, 109, 28, 29], ⟨areaIndex (2, 3, 9), true, ((mkRat (122149) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [43, 121, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (793609) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 122, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (753577) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [117, 11, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (298629) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [119, 11, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (313131) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [28, 30, 122], ⟨areaIndex (2, 3, 4), true, ((mkRat (165387) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 37, 124], ⟨areaIndex (3, 4, 8), true, ((mkRat (151903) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [134, 1, 23, 6, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (16309) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [27, 11, 115, 7, 56], ⟨areaIndex (0, 2, 5), true, ((mkRat (47113) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 125, 6, 121, 11, 130], ⟨areaIndex (1, 3, 5), true, ((mkRat (33583) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [135, 15, 33, 3, 127, 9, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (21579) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [135, 136, 6, 18, 1, 27, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (5809) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [42, 18, 136, 2, 10, 138, 128], ⟨areaIndex (3, 5, 9), true, ((mkRat (125133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [42, 18, 136, 2, 131, 126, 30], ⟨areaIndex (4, 5, 6), true, ((mkRat (2253) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [129, 125, 13, 2, 6, 135, 122], ⟨areaIndex (3, 4, 5), true, ((mkRat (8777) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [129, 125, 13, 2, 132, 127, 123], ⟨areaIndex (4, 5, 9), true, ((mkRat (31903) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 142, 11, 7, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (339463) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [144, 34, 13, 8, 0, 137], ⟨areaIndex (1, 3, 6), true, ((mkRat (22693) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [144, 34, 13, 8, 6, 142], ⟨areaIndex (3, 4, 6), true, ((mkRat (28971) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [144, 34, 13, 8, 132, 33, 143], ⟨areaIndex (4, 6, 9), true, ((mkRat (63947) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [50, 36, 26, 138, 23, 134, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (58921) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [51, 146, 30, 28, 18, 137, 21], ⟨areaIndex (1, 5, 6), true, ((mkRat (306) 3125))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [52, 34, 31, 28, 17, 135, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (49301) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [55, 40, 37, 140, 135, 21, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (12187) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [78, 41, 39, 147, 133, 28, 29], ⟨areaIndex (2, 3, 9), true, ((mkRat (30549) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [43, 145, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (158707) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 146, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (94187) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [141, 11, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (5973) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [143, 11, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (78403) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 37, 148], ⟨areaIndex (3, 4, 8), true, ((mkRat (151921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [157, 1, 23, 6, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (130477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [27, 11, 139, 7, 56], ⟨areaIndex (0, 2, 5), true, ((mkRat (94229) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 149, 6, 145, 11, 154], ⟨areaIndex (1, 3, 5), true, ((mkRat (134391) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [158, 15, 33, 3, 151, 9, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (107897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [42, 18, 159, 2, 10, 161, 152], ⟨areaIndex (3, 5, 9), true, ((mkRat (125139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [42, 18, 159, 2, 155, 150, 30], ⟨areaIndex (4, 5, 6), true, ((mkRat (112653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [153, 149, 13, 2, 6, 158, 146], ⟨areaIndex (3, 4, 5), true, ((mkRat (8779) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [153, 149, 13, 2, 156, 151, 147], ⟨areaIndex (4, 5, 9), true, ((mkRat (63863) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 164, 11, 7, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (169719) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [166, 34, 13, 8, 0, 160], ⟨areaIndex (1, 3, 6), true, ((mkRat (56741) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [166, 34, 13, 8, 6, 164], ⟨areaIndex (3, 4, 6), true, ((mkRat (18109) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [166, 34, 13, 8, 156, 33, 165], ⟨areaIndex (4, 6, 9), true, ((mkRat (127979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [51, 168, 30, 28, 18, 160, 21], ⟨areaIndex (1, 5, 6), true, ((mkRat (97927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [55, 40, 37, 162, 158, 21, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (97497) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [43, 167, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (396759) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 168, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (753479) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [163, 11, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (298653) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [165, 11, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (156863) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 170, 6, 167, 11, 173], ⟨areaIndex (1, 3, 5), true, ((mkRat (33601) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [172, 170, 13, 2, 6, 158, 168], ⟨areaIndex (3, 4, 5), true, ((mkRat (43897) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [172, 170, 13, 2, 175, 171, 169], ⟨areaIndex (4, 5, 9), true, ((mkRat (63877) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 177, 11, 7, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (339433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [179, 34, 13, 8, 0, 176], ⟨areaIndex (1, 3, 6), true, ((mkRat (22697) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [179, 34, 13, 8, 6, 177], ⟨areaIndex (3, 4, 6), true, ((mkRat (36219) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [179, 34, 13, 8, 175, 33, 178], ⟨areaIndex (4, 6, 9), true, ((mkRat (127999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [51, 181, 30, 28, 18, 176, 21], ⟨areaIndex (1, 5, 6), true, ((mkRat (12241) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [43, 180, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (158703) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [46, 181, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (30139) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [178, 11, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (156877) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 183, 6, 180, 11, 185], ⟨areaIndex (1, 3, 5), true, ((mkRat (134407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [184, 183, 13, 2, 6, 158, 181], ⟨areaIndex (3, 4, 5), true, ((mkRat (219487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [184, 183, 13, 2, 186, 171, 182], ⟨areaIndex (4, 5, 9), true, ((mkRat (1597) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 188, 11, 7, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (42429) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [190, 34, 13, 8, 0, 187], ⟨areaIndex (1, 3, 6), true, ((mkRat (56743) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [190, 34, 13, 8, 186, 33, 189], ⟨areaIndex (4, 6, 9), true, ((mkRat (128003) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [43, 191, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (396757) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [189, 11, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (1961) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [193, 183, 13, 2, 194, 171, 192], ⟨areaIndex (4, 5, 9), true, ((mkRat (127761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [190, 34, 13, 8, 194, 33, 195], ⟨areaIndex (4, 6, 9), true, ((mkRat (32001) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 196, 41], ⟨areaIndex (4, 6, 7), true, ((mkRat (78501) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 174 (0, 4, 6) false, [((mkRat (-298653) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 197 (4, 6, 7) true, [((mkRat (-78501) 250000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 8 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩],
    [⟨0, 6, true, ((mkRat (309861) 1000000))⟩,
    ⟨1, 7, false, ((mkRat (1001) 1600))⟩,
    ⟨2, 7, true, ((mkRat (121817) 1000000))⟩,
    ⟨0, 6, true, ((mkRat (309981) 1000000))⟩,
    ⟨1, 7, false, ((mkRat (625609) 1000000))⟩,
    ⟨2, 7, true, ((mkRat (30457) 250000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (60681) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (309981) 1000000), (mkRat (907) 1000)), ((mkRat (30457) 250000), (mkRat (625609) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]⟩⟩

def bittt_node_rmpppmmmmpppmmmStage1 : Stage :=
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
   ⟨[], #[]⟩,
   ⟨[],
    [],
    [((mkRat (347) 500), 1), ((mkRat (60681) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (309981) 1000000), (mkRat (907) 1000)), ((mkRat (30457) 250000), (mkRat (625609) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]⟩⟩

def bittt_node_rmpppmmmmpppmmmStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (60681) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (11837) 40000), (mkRat (907) 1000)), ((mkRat (120521) 1000000), (mkRat (314101) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]

def bittt_node_rmpppmmmmpppmmmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))

def bittt_node_rmpppmmmmpppmmmStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmStage0Facts1 : List SFact := bittt_node_rmpppmmmmpppmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmStage0Facts0
theorem bittt_node_rmpppmmmmpppmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts0 bittt_node_rmpppmmmmpppmmmStage0SignData1 = some bittt_node_rmpppmmmmpppmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmStage0Facts2 : List SFact := bittt_node_rmpppmmmmpppmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmStage0Facts1
theorem bittt_node_rmpppmmmmpppmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts1 bittt_node_rmpppmmmmpppmmmStage0SignData2 = some bittt_node_rmpppmmmmpppmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmStage0Facts3 : List SFact := bittt_node_rmpppmmmmpppmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmStage0Facts2
theorem bittt_node_rmpppmmmmpppmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts2 bittt_node_rmpppmmmmpppmmmStage0SignData3 = some bittt_node_rmpppmmmmpppmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmStage0Facts4 : List SFact := bittt_node_rmpppmmmmpppmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmStage0Facts3
theorem bittt_node_rmpppmmmmpppmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts3 bittt_node_rmpppmmmmpppmmmStage0SignData4 = some bittt_node_rmpppmmmmpppmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmStage0.signs.drop 32).take 6
def bittt_node_rmpppmmmmpppmmmStage0Facts5 : List SFact := bittt_node_rmpppmmmmpppmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmStage0Facts4
theorem bittt_node_rmpppmmmmpppmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts4 bittt_node_rmpppmmmmpppmmmStage0SignData5 = some bittt_node_rmpppmmmmpppmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts0 bittt_node_rmpppmmmmpppmmmStage0.signs = some bittt_node_rmpppmmmmpppmmmStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppmmmStage0SignData1 ++ (bittt_node_rmpppmmmmpppmmmStage0SignData2 ++ (bittt_node_rmpppmmmmpppmmmStage0SignData3 ++ (bittt_node_rmpppmmmmpppmmmStage0SignData4 ++ (bittt_node_rmpppmmmmpppmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts0 steps = some bittt_node_rmpppmmmmpppmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmStage0Signs4_checked (bittt_node_rmpppmmmmpppmmmStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Seeds_checked : bittt_node_rmpppmmmmpppmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmStage0Seeds0_checked, bittt_node_rmpppmmmmpppmmmStage0Seeds1_checked, bittt_node_rmpppmmmmpppmmmStage0Seeds2_checked, bittt_node_rmpppmmmmpppmmmStage0Seeds3_checked, bittt_node_rmpppmmmmpppmmmStage0Seeds4_checked, bittt_node_rmpppmmmmpppmmmStage0Seeds5_checked, bittt_node_rmpppmmmmpppmmmStage0Seeds6_checked]

def bittt_node_rmpppmmmmpppmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (60681) 200000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (387929837) 500000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (203477557) 250000000))⟩,
    ⟨137, false, ((mkRat (19729) 25000))⟩,
    ⟨234, false, ((mkRat (35430432419) 45350000000))⟩,
    ⟨235, false, ((mkRat (56419581427297) 90700000000000))⟩,
    ⟨247, false, ((mkRat (2205514687) 2500000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨358, false, ((mkRat (193735511083) 250000000000))⟩,
    ⟨345, false, ((mkRat (619351) 1000000))⟩,
    ⟨25, true, ((mkRat (2941) 31250))⟩,
    ⟨134, true, ((mkRat (102577) 1000000))⟩,
    ⟨345, true, ((mkRat (53279) 500000))⟩,
    ⟨346, true, ((mkRat (28307) 250000))⟩,
    ⟨134, true, ((mkRat (63819) 500000))⟩,
    ⟨135, true, ((mkRat (129833) 1000000))⟩,
    ⟨139, true, ((mkRat (1329) 12500))⟩,
    ⟨456, true, ((mkRat (49229) 500000))⟩,
    ⟨46, false, ((mkRat (785123) 1000000))⟩,
    ⟨46, true, ((mkRat (142229) 500000))⟩,
    ⟨234, true, ((mkRat (74807) 250000))⟩,
    ⟨345, true, ((mkRat (3276) 15625))⟩,
    ⟨456, true, ((mkRat (22161) 200000))⟩,
    ⟨459, true, ((mkRat (29287) 250000))⟩,
    ⟨35, false, ((mkRat (688687) 1000000))⟩,
    ⟨136, true, ((mkRat (89) 800))⟩,
    ⟨346, true, ((mkRat (141483) 1000000))⟩,
    ⟨469, true, ((mkRat (60689) 500000))⟩,
    ⟨359, true, ((mkRat (477) 4000))⟩,
    ⟨489, true, ((mkRat (114919) 1000000))⟩,
    ⟨156, true, ((mkRat (12173) 125000))⟩,
    ⟨467, false, ((mkRat (378689) 500000))⟩,
    ⟨146, true, ((mkRat (49089) 500000))⟩,
    ⟨149, true, ((mkRat (24289) 250000))⟩,
    ⟨239, true, ((mkRat (118323) 1000000))⟩,
    ⟨16, false, ((mkRat (3183) 4000))⟩,
    ⟨46, false, ((mkRat (189217) 250000))⟩,
    ⟨46, true, ((mkRat (59361) 200000))⟩,
    ⟨49, true, ((mkRat (75787) 250000))⟩,
    ⟨234, true, ((mkRat (327483) 1000000))⟩,
    ⟨348, true, ((mkRat (300919) 1000000))⟩,
    ⟨134, true, ((mkRat (130143) 1000000))⟩,
    ⟨135, true, ((mkRat (132927) 1000000))⟩,
    ⟨139, true, ((mkRat (53883) 500000))⟩,
    ⟨245, true, ((mkRat (58067) 500000))⟩,
    ⟨359, true, ((mkRat (1948) 15625))⟩,
    ⟨456, true, ((mkRat (112441) 1000000))⟩,
    ⟨345, true, ((mkRat (109051) 500000))⟩,
    ⟨459, true, ((mkRat (31299) 250000))⟩,
    ⟨35, false, ((mkRat (680249) 1000000))⟩,
    ⟨136, true, ((mkRat (113053) 1000000))⟩,
    ⟨346, true, ((mkRat (18049) 125000))⟩,
    ⟨469, true, ((mkRat (126131) 1000000))⟩,
    ⟨489, true, ((mkRat (58751) 500000))⟩,
    ⟨156, true, ((mkRat (12219) 125000))⟩,
    ⟨146, true, ((mkRat (98553) 1000000))⟩,
    ⟨149, true, ((mkRat (97457) 1000000))⟩,
    ⟨239, true, ((mkRat (1903) 15625))⟩,
    ⟨16, false, ((mkRat (793947) 1000000))⟩,
    ⟨46, false, ((mkRat (753959) 1000000))⟩,
    ⟨46, true, ((mkRat (298441) 1000000))⟩,
    ⟨49, true, ((mkRat (77799) 250000))⟩,
    ⟨234, true, ((mkRat (41299) 125000))⟩,
    ⟨348, true, ((mkRat (151751) 500000))⟩,
    ⟨134, true, ((mkRat (65219) 500000))⟩,
    ⟨25, true, ((mkRat (1472) 15625))⟩,
    ⟨135, true, ((mkRat (134071) 1000000))⟩,
    ⟨139, true, ((mkRat (53941) 500000))⟩,
    ⟨245, true, ((mkRat (58087) 500000))⟩,
    ⟨359, true, ((mkRat (125089) 1000000))⟩,
    ⟨456, true, ((mkRat (112629) 1000000))⟩,
    ⟨345, true, ((mkRat (43839) 200000))⟩,
    ⟨459, true, ((mkRat (127131) 1000000))⟩,
    ⟨35, false, ((mkRat (169789) 250000))⟩,
    ⟨136, true, ((mkRat (113391) 1000000))⟩,
    ⟨346, true, ((mkRat (72387) 500000))⟩,
    ⟨469, true, ((mkRat (1993) 15625))⟩,
    ⟨489, true, ((mkRat (58903) 500000))⟩,
    ⟨156, true, ((mkRat (3059) 31250))⟩,
    ⟨146, true, ((mkRat (98597) 1000000))⟩,
    ⟨149, true, ((mkRat (24373) 250000))⟩,
    ⟨239, true, ((mkRat (122149) 1000000))⟩,
    ⟨16, false, ((mkRat (793609) 1000000))⟩,
    ⟨46, false, ((mkRat (753577) 1000000))⟩,
    ⟨46, true, ((mkRat (298629) 1000000))⟩,
    ⟨49, true, ((mkRat (313131) 1000000))⟩,
    ⟨234, true, ((mkRat (165387) 500000))⟩,
    ⟨348, true, ((mkRat (151903) 500000))⟩,
    ⟨134, true, ((mkRat (16309) 125000))⟩,
    ⟨25, true, ((mkRat (47113) 500000))⟩,
    ⟨135, true, ((mkRat (33583) 250000))⟩,
    ⟨139, true, ((mkRat (21579) 200000))⟩,
    ⟨245, true, ((mkRat (5809) 50000))⟩,
    ⟨359, true, ((mkRat (125133) 1000000))⟩,
    ⟨456, true, ((mkRat (2253) 20000))⟩,
    ⟨345, true, ((mkRat (8777) 40000))⟩,
    ⟨459, true, ((mkRat (31903) 250000))⟩,
    ⟨35, false, ((mkRat (339463) 500000))⟩,
    ⟨136, true, ((mkRat (22693) 200000))⟩,
    ⟨346, true, ((mkRat (28971) 200000))⟩,
    ⟨469, true, ((mkRat (63947) 500000))⟩,
    ⟨489, true, ((mkRat (58921) 500000))⟩,
    ⟨156, true, ((mkRat (306) 3125))⟩,
    ⟨146, true, ((mkRat (49301) 500000))⟩,
    ⟨149, true, ((mkRat (12187) 125000))⟩,
    ⟨239, true, ((mkRat (30549) 250000))⟩,
    ⟨16, false, ((mkRat (158707) 200000))⟩,
    ⟨46, false, ((mkRat (94187) 125000))⟩,
    ⟨46, true, ((mkRat (5973) 20000))⟩,
    ⟨49, true, ((mkRat (78403) 250000))⟩,
    ⟨348, true, ((mkRat (151921) 500000))⟩,
    ⟨134, true, ((mkRat (130477) 1000000))⟩,
    ⟨25, true, ((mkRat (94229) 1000000))⟩,
    ⟨135, true, ((mkRat (134391) 1000000))⟩,
    ⟨139, true, ((mkRat (107897) 1000000))⟩,
    ⟨359, true, ((mkRat (125139) 1000000))⟩,
    ⟨456, true, ((mkRat (112653) 1000000))⟩,
    ⟨345, true, ((mkRat (8779) 40000))⟩,
    ⟨459, true, ((mkRat (63863) 500000))⟩,
    ⟨35, false, ((mkRat (169719) 250000))⟩,
    ⟨136, true, ((mkRat (56741) 500000))⟩,
    ⟨346, true, ((mkRat (18109) 125000))⟩,
    ⟨469, true, ((mkRat (127979) 1000000))⟩,
    ⟨156, true, ((mkRat (97927) 1000000))⟩,
    ⟨149, true, ((mkRat (97497) 1000000))⟩,
    ⟨16, false, ((mkRat (396759) 500000))⟩,
    ⟨46, false, ((mkRat (753479) 1000000))⟩,
    ⟨46, true, ((mkRat (298653) 1000000))⟩,
    ⟨49, true, ((mkRat (156863) 500000))⟩,
    ⟨135, true, ((mkRat (33601) 250000))⟩,
    ⟨345, true, ((mkRat (43897) 200000))⟩,
    ⟨459, true, ((mkRat (63877) 500000))⟩,
    ⟨35, false, ((mkRat (339433) 500000))⟩,
    ⟨136, true, ((mkRat (22697) 200000))⟩,
    ⟨346, true, ((mkRat (36219) 250000))⟩,
    ⟨469, true, ((mkRat (127999) 1000000))⟩,
    ⟨156, true, ((mkRat (12241) 125000))⟩,
    ⟨16, false, ((mkRat (158703) 200000))⟩,
    ⟨46, false, ((mkRat (30139) 40000))⟩,
    ⟨49, true, ((mkRat (156877) 500000))⟩,
    ⟨135, true, ((mkRat (134407) 1000000))⟩,
    ⟨345, true, ((mkRat (219487) 1000000))⟩,
    ⟨459, true, ((mkRat (1597) 12500))⟩,
    ⟨35, false, ((mkRat (42429) 62500))⟩,
    ⟨136, true, ((mkRat (56743) 500000))⟩,
    ⟨469, true, ((mkRat (128003) 1000000))⟩,
    ⟨16, false, ((mkRat (396757) 500000))⟩,
    ⟨49, true, ((mkRat (1961) 6250))⟩,
    ⟨459, true, ((mkRat (127761) 1000000))⟩,
    ⟨469, true, ((mkRat (32001) 250000))⟩,
    ⟨467, true, ((mkRat (78501) 250000))⟩]
theorem bittt_node_rmpppmmmmpppmmmStage0Records_eq : bittt_node_rmpppmmmmpppmmmStage0Records = bittt_node_rmpppmmmmpppmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmStage0Area0_checked :
    bittt_node_rmpppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Area1_checked :
    bittt_node_rmpppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Area2_checked :
    bittt_node_rmpppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Area3_checked :
    bittt_node_rmpppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Area4_checked :
    bittt_node_rmpppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Area5_checked :
    bittt_node_rmpppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Area6_checked :
    bittt_node_rmpppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Area7_checked :
    bittt_node_rmpppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Area8_checked :
    bittt_node_rmpppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Area9_checked :
    bittt_node_rmpppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Area10_checked :
    bittt_node_rmpppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Area11_checked :
    bittt_node_rmpppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmStage0Records (132,10) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Area_checked :
    bittt_node_rmpppmmmmpppmmmStage0.area.check .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 10)] bittt_node_rmpppmmmmpppmmmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmStage0Area0_checked, bittt_node_rmpppmmmmpppmmmStage0Area1_checked, bittt_node_rmpppmmmmpppmmmStage0Area2_checked, bittt_node_rmpppmmmmpppmmmStage0Area3_checked, bittt_node_rmpppmmmmpppmmmStage0Area4_checked, bittt_node_rmpppmmmmpppmmmStage0Area5_checked, bittt_node_rmpppmmmmpppmmmStage0Area6_checked, bittt_node_rmpppmmmmpppmmmStage0Area7_checked, bittt_node_rmpppmmmmpppmmmStage0Area8_checked, bittt_node_rmpppmmmmpppmmmStage0Area9_checked, bittt_node_rmpppmmmmpppmmmStage0Area10_checked, bittt_node_rmpppmmmmpppmmmStage0Area11_checked]

theorem bittt_node_rmpppmmmmpppmmmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmStage0.coordinate.factors (0,3)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Factors_checked : bittt_node_rmpppmmmmpppmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmStage0Factors0_checked]

def bittt_node_rmpppmmmmpppmmmStage0CutData1 : List Cut := (bittt_node_rmpppmmmmpppmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmmmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (60681) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (309981) 1000000), (mkRat (907) 1000)), ((mkRat (121817) 1000000), (mkRat (625609) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0CutData1 = some bittt_node_rmpppmmmmpppmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmStage0CutData2 : List Cut := (bittt_node_rmpppmmmmpppmmmStage0.coordinate.updates.drop 5).take 1
def bittt_node_rmpppmmmmpppmmmStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (60681) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (309981) 1000000), (mkRat (907) 1000)), ((mkRat (30457) 250000), (mkRat (625609) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmStage0CutBox1 bittt_node_rmpppmmmmpppmmmStage0CutData2 = some bittt_node_rmpppmmmmpppmmmStage0CutBox2 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0.coordinate.updates = some bittt_node_rmpppmmmmpppmmmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmmmStage0CutData1 ++ (bittt_node_rmpppmmmmpppmmmStage0CutData2)
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmmmStage0CutBox2 = bittt_node_rmpppmmmmpppmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmStage0Input updates = some bittt_node_rmpppmmmmpppmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmStage0Cut1_checked (bittt_node_rmpppmmmmpppmmmStage0Cut2_checked)))

theorem bittt_node_rmpppmmmmpppmmmStage0Coordinate_checked :
    bittt_node_rmpppmmmmpppmmmStage0.coordinate.check .bittt bittt_node_rmpppmmmmpppmmmStage0Input bittt_node_rmpppmmmmpppmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmmStage0Factors_checked bittt_node_rmpppmmmmpppmmmStage0Cuts_checked

theorem bittt_node_rmpppmmmmpppmmmStage0_checked : bittt_node_rmpppmmmmpppmmmStage0.check .bittt bittt_node_rmpppmmmmpppmmmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmmStage0Signs_checked bittt_node_rmpppmmmmpppmmmStage0Area_checked (bittt_node_rmpppmmmmpppmmmStage0Records_eq ▸ bittt_node_rmpppmmmmpppmmmStage0Coordinate_checked)

def bittt_node_rmpppmmmmpppmmmStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (60681) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (309981) 1000000), (mkRat (907) 1000)), ((mkRat (30457) 250000), (mkRat (625609) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]

def bittt_node_rmpppmmmmpppmmmStage1Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))

def bittt_node_rmpppmmmmpppmmmStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmStage1Facts1 : List SFact := bittt_node_rmpppmmmmpppmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmStage1Facts0
theorem bittt_node_rmpppmmmmpppmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmStage1Input bittt_node_rmpppmmmmpppmmmStage1Facts0 bittt_node_rmpppmmmmpppmmmStage1SignData1 = some bittt_node_rmpppmmmmpppmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmStage1Facts2 : List SFact := bittt_node_rmpppmmmmpppmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmStage1Facts1
theorem bittt_node_rmpppmmmmpppmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmStage1Input bittt_node_rmpppmmmmpppmmmStage1Facts1 bittt_node_rmpppmmmmpppmmmStage1SignData2 = some bittt_node_rmpppmmmmpppmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmStage1Facts3 : List SFact := bittt_node_rmpppmmmmpppmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmStage1Facts2
theorem bittt_node_rmpppmmmmpppmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmStage1Input bittt_node_rmpppmmmmpppmmmStage1Facts2 bittt_node_rmpppmmmmpppmmmStage1SignData3 = some bittt_node_rmpppmmmmpppmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmStage1Facts4 : List SFact := bittt_node_rmpppmmmmpppmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmStage1Facts3
theorem bittt_node_rmpppmmmmpppmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmStage1Input bittt_node_rmpppmmmmpppmmmStage1Facts3 bittt_node_rmpppmmmmpppmmmStage1SignData4 = some bittt_node_rmpppmmmmpppmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmStage1.signs.drop 32).take 6
def bittt_node_rmpppmmmmpppmmmStage1Facts5 : List SFact := bittt_node_rmpppmmmmpppmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmStage1Facts4
theorem bittt_node_rmpppmmmmpppmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmStage1Input bittt_node_rmpppmmmmpppmmmStage1Facts4 bittt_node_rmpppmmmmpppmmmStage1SignData5 = some bittt_node_rmpppmmmmpppmmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmStage1Input bittt_node_rmpppmmmmpppmmmStage1Facts0 bittt_node_rmpppmmmmpppmmmStage1.signs = some bittt_node_rmpppmmmmpppmmmStage1Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppmmmStage1SignData1 ++ (bittt_node_rmpppmmmmpppmmmStage1SignData2 ++ (bittt_node_rmpppmmmmpppmmmStage1SignData3 ++ (bittt_node_rmpppmmmmpppmmmStage1SignData4 ++ (bittt_node_rmpppmmmmpppmmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmStage1Input bittt_node_rmpppmmmmpppmmmStage1Facts0 steps = some bittt_node_rmpppmmmmpppmmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmStage1Signs4_checked (bittt_node_rmpppmmmmpppmmmStage1Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppmmmStage1Area_checked : bittt_node_rmpppmmmmpppmmmStage1.area.check .bittt bittt_node_rmpppmmmmpppmmmStage1Input bittt_node_rmpppmmmmpppmmmStage1Facts5 = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage1Factors_checked : bittt_node_rmpppmmmmpppmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmStage1Input bittt_node_rmpppmmmmpppmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmStage1.area.records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmStage1Input bittt_node_rmpppmmmmpppmmmStage1.coordinate.updates = some bittt_node_rmpppmmmmpppmmmStage1.coordinate.final := by
  rfl

theorem bittt_node_rmpppmmmmpppmmmStage1Coordinate_checked :
    bittt_node_rmpppmmmmpppmmmStage1.coordinate.check .bittt bittt_node_rmpppmmmmpppmmmStage1Input bittt_node_rmpppmmmmpppmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmStage1.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmmStage1Factors_checked bittt_node_rmpppmmmmpppmmmStage1Cuts_checked

theorem bittt_node_rmpppmmmmpppmmmStage1_checked : bittt_node_rmpppmmmmpppmmmStage1.check .bittt bittt_node_rmpppmmmmpppmmmStage1Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmmStage1Signs_checked bittt_node_rmpppmmmmpppmmmStage1Area_checked (bittt_node_rmpppmmmmpppmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
