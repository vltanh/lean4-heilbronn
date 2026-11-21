module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmpStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (16795979453) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3360340687) 45350000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨5, 0, 1, 4, 6⟩ ((0, 4, 5), false),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((0, 5, 9), true),
    .plucker ⟨5, 1, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨5, 1, 6, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨5, 1, 6, 8, 9⟩ ((5, 8, 9), true),
    .plucker ⟨6, 0, 1, 4, 5⟩ ((0, 4, 6), false),
    .plucker ⟨6, 0, 4, 5, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 3, 5, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 3, 5, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true),
    .plucker ⟨8, 2, 3, 5, 9⟩ ((2, 8, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 2, 9) true .box, ((mkRat (181063) 200000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (805351) 1000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (394577) 500000))),
    (.cap (3, 4, 5) true .box, ((mkRat (822649) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (822649) 1000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 2, 9) 5), [49, 21, 8], ⟨areaIndex (0, 2, 5), false, ((mkRat (143863) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [60, 35, 40], ⟨areaIndex (4, 5, 6), false, ((mkRat (343763) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [60, 31, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (529763) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [60, 39, 43], ⟨areaIndex (4, 5, 9), false, ((mkRat (343763) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [60, 39, 34], ⟨areaIndex (5, 8, 9), false, ((mkRat (529763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 0, 12, 5, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [39, 31, 33, 36, 63], ⟨areaIndex (4, 5, 9), true, ((mkRat (69079) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [37, 67, 38, 33, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (47037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [33, 41, 67, 40, 65], ⟨areaIndex (4, 5, 6), true, ((mkRat (29217) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 7, 8, 9⟩), [32, 43, 67, 42, 60], ⟨areaIndex (5, 7, 9), true, ((mkRat (72117) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 7⟩), [26, 70, 28, 38, 64], ⟨areaIndex (3, 7, 9), true, ((mkRat (1919) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [68, 41, 36, 43, 64], ⟨areaIndex (6, 8, 9), true, ((mkRat (100929) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [66, 3, 5, 10, 0, 14, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.six 2 7 4 5 8 9), [43, 16, 68, 20, 67, 22, 60], ⟨areaIndex (2, 7, 9), true, ((mkRat (69463) 500000))⟩⟩,
    ⟨.relation (.six 5 6 2 4 8 9), [17, 41, 68, 19, 18, 40, 62], ⟨areaIndex (2, 8, 9), true, ((mkRat (126089) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [24, 5, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [18, 74, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (162463) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 71, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (1061) 3125))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [60, 69, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (238339) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [68, 60, 67], ⟨areaIndex (5, 8, 9), false, ((mkRat (483531) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [40, 41, 72], ⟨areaIndex (5, 8, 9), true, ((mkRat (286929) 1000000))⟩⟩,
    ⟨.support (.relation (.supportQuad (5, 4, 8, 7) [6, 9] false 2)) ⟨areaIndex (4, 5, 7), areaIndex (4, 5, 8), areaIndex (5, 7, 8), (mkRat (897) 1000)⟩, [32, 60], ⟨areaIndex (5, 7, 8), true, ((mkRat (140221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 73, 6, 3, 76, 15, 78], ⟨areaIndex (3, 5, 7), true, ((mkRat (3811) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 2, true⟩, [55, 68, 75, 18, 47, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (110099) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 5, false⟩, [57, 38, 71, 26, 56, 58], ⟨areaIndex (3, 5, 9), false, ((mkRat (1123) 1600))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 2, true⟩, [85, 41, 29, 27, 46, 61, 84], ⟨areaIndex (0, 2, 6), false, ((mkRat (796011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 1, 4, true⟩, [85, 41, 29, 27, 66, 11, 13], ⟨areaIndex (1, 4, 6), true, ((mkRat (97341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 0, 4, false⟩, [60, 81, 68, 67, 52, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (492187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 2, 7, false⟩, [60, 81, 68, 67, 77, 20, 22], ⟨areaIndex (2, 7, 9), true, ((mkRat (46493) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [60, 81, 68, 67, 78, 83, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (48907) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 4, 5, true⟩, [60, 81, 68, 67, 60], ⟨areaIndex (4, 5, 9), false, ((mkRat (8369) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [79, 72, 68, 36, 69, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (164229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [80, 72, 41, 40, 33, 92], ⟨areaIndex (4, 5, 6), true, ((mkRat (165067) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [86, 19, 7], ⟨areaIndex (0, 2, 5), false, ((mkRat (610011) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [18, 89, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (92993) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 90, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (95407) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [60, 93, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (14303) 31250))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [60, 68, 92], ⟨areaIndex (5, 8, 9), false, ((mkRat (22873) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 0, 13, 5, 88], ⟨areaIndex (1, 3, 4), true, ((mkRat (7037) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [68, 93, 33, 36, 97], ⟨areaIndex (4, 5, 9), true, ((mkRat (87471) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [37, 100, 38, 33, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (98233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 7⟩), [14, 32, 73, 83, 56], ⟨areaIndex (2, 5, 7), true, ((mkRat (46513) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [33, 41, 100, 40, 98], ⟨areaIndex (4, 5, 6), true, ((mkRat (44163) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [101, 41, 36, 81, 91], ⟨areaIndex (6, 8, 9), true, ((mkRat (53501) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [99, 3, 5, 10, 0, 14, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (102949) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 2 4 5 7), [105, 44, 102, 101, 95, 81, 59], ⟨areaIndex (2, 8, 9), true, ((mkRat (30497) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [105, 47, 3], ⟨areaIndex (0, 4, 5), false, ((mkRat (804051) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [96, 5, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (98409) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [96, 5, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (256941) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [60, 103, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (446111) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [101, 60, 100], ⟨areaIndex (5, 8, 9), false, ((mkRat (110647) 250000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [40, 41, 104], ⟨areaIndex (5, 8, 9), true, ((mkRat (146501) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 105, 6, 3, 109, 15, 96], ⟨areaIndex (3, 5, 7), true, ((mkRat (136719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [86, 19, 7, 3, 0, 9, 87], ⟨areaIndex (1, 4, 5), true, ((mkRat (93507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 2, true⟩, [55, 101, 106, 18, 47, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (437761) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 2, true⟩, [85, 41, 29, 27, 46, 94, 115], ⟨areaIndex (0, 2, 6), false, ((mkRat (155531) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 1, 4, true⟩, [85, 41, 29, 27, 99, 114, 13], ⟨areaIndex (1, 4, 6), true, ((mkRat (52027) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 0, 4, false⟩, [60, 112, 101, 100, 107, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (484879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 2, 7, false⟩, [60, 112, 101, 100, 95, 102, 22], ⟨areaIndex (2, 7, 9), true, ((mkRat (103601) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [60, 112, 101, 100, 96, 113, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (217151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 4, 5, true⟩, [60, 112, 101, 100, 60], ⟨areaIndex (4, 5, 9), false, ((mkRat (20283) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [110, 104, 101, 36, 103, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (7343) 40000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [111, 104, 41, 40, 33, 122], ⟨areaIndex (4, 5, 6), true, ((mkRat (92201) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [116, 19, 7], ⟨areaIndex (0, 2, 5), false, ((mkRat (118331) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [18, 119, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (196601) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 27, 123], ⟨areaIndex (3, 4, 5), true, ((mkRat (185201) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 120, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (403151) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [60, 123, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (438361) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [60, 101, 122], ⟨areaIndex (5, 8, 9), false, ((mkRat (86791) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 0, 13, 5, 118], ⟨areaIndex (1, 3, 4), true, ((mkRat (178577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [101, 123, 33, 36, 128], ⟨areaIndex (4, 5, 9), true, ((mkRat (188557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [37, 131, 38, 33, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (24943) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [126, 82, 113, 33, 59], ⟨areaIndex (3, 5, 8), true, ((mkRat (178473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [133, 41, 28, 40, 129], ⟨areaIndex (3, 5, 6), true, ((mkRat (2451) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [33, 41, 131, 40, 129], ⟨areaIndex (4, 5, 6), true, ((mkRat (94569) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [132, 41, 36, 112, 121], ⟨areaIndex (6, 8, 9), true, ((mkRat (112557) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [130, 3, 5, 10, 0, 14, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (20639) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [127, 3, 108, 14, 109, 137, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (50747) 500000))⟩⟩,
    ⟨.relation (.six 8 9 2 4 5 7), [137, 44, 138, 132, 125, 112, 59], ⟨areaIndex (2, 8, 9), true, ((mkRat (164021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [137, 47, 3], ⟨areaIndex (0, 4, 5), false, ((mkRat (160761) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [127, 5, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (415159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [127, 5, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (4351) 15625))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [134, 29, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (7101) 25000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [60, 135, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (3469) 8000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [132, 60, 131], ⟨areaIndex (5, 8, 9), false, ((mkRat (213717) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [40, 41, 136], ⟨areaIndex (5, 8, 9), true, ((mkRat (298557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 137, 6, 3, 142, 15, 127], ⟨areaIndex (3, 5, 7), true, ((mkRat (140983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [116, 19, 7, 3, 0, 9, 117], ⟨areaIndex (1, 4, 5), true, ((mkRat (94321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 2, true⟩, [55, 132, 139, 18, 47, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (873571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 2, true⟩, [85, 41, 29, 134, 46, 124, 149], ⟨areaIndex (0, 2, 6), false, ((mkRat (773789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 1, 4, true⟩, [85, 41, 29, 134, 130, 148, 13], ⟨areaIndex (1, 4, 6), true, ((mkRat (52257) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 0, 4, false⟩, [60, 146, 132, 131, 140, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (478387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 2, 7, false⟩, [60, 146, 132, 131, 125, 138, 22], ⟨areaIndex (2, 7, 9), true, ((mkRat (219403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [60, 146, 132, 131, 127, 147, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (229057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 4, 5, true⟩, [60, 146, 132, 131, 60], ⟨areaIndex (4, 5, 9), false, ((mkRat (158717) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [144, 136, 132, 36, 135, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (192361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 3, 5, true⟩, [145, 136, 41, 40, 133, 143], ⟨areaIndex (3, 5, 6), true, ((mkRat (12579) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [145, 136, 41, 40, 33, 156], ⟨areaIndex (4, 5, 6), true, ((mkRat (48213) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [150, 19, 7], ⟨areaIndex (0, 2, 5), false, ((mkRat (587789) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [18, 153, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (405403) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 157, 158], ⟨areaIndex (3, 4, 5), true, ((mkRat (96621) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 154, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (415057) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [157, 29, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (35829) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [60, 158, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (429911) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [60, 132, 156], ⟨areaIndex (5, 8, 9), false, ((mkRat (42363) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 0, 13, 5, 152], ⟨areaIndex (1, 3, 4), true, ((mkRat (181) 1000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [132, 158, 33, 36, 164], ⟨areaIndex (4, 5, 9), true, ((mkRat (38977) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [37, 167, 38, 33, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (100487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [161, 82, 147, 33, 59], ⟨areaIndex (3, 5, 8), true, ((mkRat (184811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [169, 41, 163, 40, 165], ⟨areaIndex (3, 5, 6), true, ((mkRat (12937) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [33, 41, 167, 40, 165], ⟨areaIndex (4, 5, 6), true, ((mkRat (195137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [168, 41, 36, 146, 155], ⟨areaIndex (6, 8, 9), true, ((mkRat (116909) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [166, 3, 5, 10, 0, 14, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (103421) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [162, 3, 141, 14, 142, 173, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (106933) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 2 4 5 7), [173, 44, 174, 168, 160, 146, 59], ⟨areaIndex (2, 8, 9), true, ((mkRat (171883) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [173, 47, 3], ⟨areaIndex (0, 4, 5), false, ((mkRat (803579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [162, 5, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (85413) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [162, 5, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (29037) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [170, 29, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (36187) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [60, 171, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (213813) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [168, 60, 167], ⟨areaIndex (5, 8, 9), false, ((mkRat (420391) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [40, 41, 172], ⟨areaIndex (5, 8, 9), true, ((mkRat (302909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 173, 6, 3, 178, 15, 162], ⟨areaIndex (3, 5, 7), true, ((mkRat (143363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [150, 19, 7, 3, 0, 9, 151], ⟨areaIndex (1, 4, 5), true, ((mkRat (94383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 2, true⟩, [55, 168, 175, 18, 47, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (174533) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 2, true⟩, [85, 41, 29, 170, 46, 159, 185], ⟨areaIndex (0, 2, 6), false, ((mkRat (77261) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 1, 4, true⟩, [85, 41, 29, 170, 166, 184, 13], ⟨areaIndex (1, 4, 6), true, ((mkRat (104843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 0, 4, false⟩, [60, 182, 168, 167, 176, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (47331) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 2, 7, false⟩, [60, 182, 168, 167, 160, 174, 22], ⟨areaIndex (2, 7, 9), true, ((mkRat (56791) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [60, 182, 168, 167, 162, 183, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (59091) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 4, 5, true⟩, [60, 182, 168, 167, 60], ⟨areaIndex (4, 5, 9), false, ((mkRat (312367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [180, 172, 168, 36, 171, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (39357) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 3, 5, true⟩, [181, 172, 41, 40, 169, 179], ⟨areaIndex (3, 5, 6), true, ((mkRat (104927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [181, 172, 41, 40, 33, 192], ⟨areaIndex (4, 5, 6), true, ((mkRat (197061) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [186, 19, 7], ⟨areaIndex (0, 2, 5), false, ((mkRat (58661) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [18, 189, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (103291) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 193, 194], ⟨areaIndex (3, 4, 5), true, ((mkRat (98747) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 190, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (105591) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [193, 29, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (290927) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [60, 194, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (212851) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [60, 168, 192], ⟨areaIndex (5, 8, 9), false, ((mkRat (418491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 0, 13, 5, 188], ⟨areaIndex (1, 3, 4), true, ((mkRat (91471) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [168, 194, 33, 36, 200], ⟨areaIndex (4, 5, 9), true, ((mkRat (198129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [37, 203, 38, 33, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (50427) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [197, 82, 183, 33, 59], ⟨areaIndex (3, 5, 8), true, ((mkRat (188269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [205, 41, 199, 40, 201], ⟨areaIndex (3, 5, 6), true, ((mkRat (10649) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [33, 41, 203, 40, 201], ⟨areaIndex (4, 5, 6), true, ((mkRat (39651) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [204, 41, 36, 182, 191], ⟨areaIndex (6, 8, 9), true, ((mkRat (120211) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [202, 3, 5, 10, 0, 14, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (103601) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [198, 3, 177, 14, 178, 209, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (110031) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 2 4 5 7), [209, 44, 210, 204, 196, 182, 59], ⟨areaIndex (2, 8, 9), true, ((mkRat (177333) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [209, 47, 3], ⟨areaIndex (0, 4, 5), false, ((mkRat (803399) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [198, 5, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (108593) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [198, 5, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (297677) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [206, 29, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (29249) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [60, 207, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (106127) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [204, 60, 203], ⟨areaIndex (5, 8, 9), false, ((mkRat (20839) 50000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [40, 41, 208], ⟨areaIndex (5, 8, 9), true, ((mkRat (306211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 209, 6, 3, 214, 15, 198], ⟨areaIndex (3, 5, 7), true, ((mkRat (28967) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [186, 19, 7, 3, 0, 9, 187], ⟨areaIndex (1, 4, 5), true, ((mkRat (3777) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 2, true⟩, [55, 204, 211, 18, 47, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (4361) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 2, true⟩, [85, 41, 29, 206, 46, 195, 221], ⟨areaIndex (0, 2, 6), false, ((mkRat (48257) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 1, 4, true⟩, [85, 41, 29, 206, 202, 220, 13], ⟨areaIndex (1, 4, 6), true, ((mkRat (52553) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 0, 4, false⟩, [60, 218, 204, 203, 212, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (469463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 2, 7, false⟩, [60, 218, 204, 203, 196, 210, 22], ⟨areaIndex (2, 7, 9), true, ((mkRat (232369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [60, 218, 204, 203, 198, 219, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (241209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 4, 5, true⟩, [60, 218, 204, 203, 60], ⟨areaIndex (4, 5, 9), false, ((mkRat (154349) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [216, 208, 204, 36, 207, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (9957) 50000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 3, 5, true⟩, [217, 208, 41, 40, 205, 215], ⟨areaIndex (3, 5, 6), true, ((mkRat (26819) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [217, 208, 41, 40, 33, 228], ⟨areaIndex (4, 5, 6), true, ((mkRat (99647) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [222, 19, 7], ⟨areaIndex (0, 2, 5), false, ((mkRat (9158) 15625))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [18, 225, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (418369) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 229, 230], ⟨areaIndex (3, 4, 5), true, ((mkRat (39957) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 226, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (427209) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [229, 29, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (73319) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [60, 230, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (423469) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [60, 204, 228], ⟨areaIndex (5, 8, 9), false, ((mkRat (415769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 0, 13, 5, 224], ⟨areaIndex (1, 3, 4), true, ((mkRat (184441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [204, 230, 33, 36, 236], ⟨areaIndex (4, 5, 9), true, ((mkRat (49969) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [37, 239, 38, 33, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (25263) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [233, 82, 219, 33, 59], ⟨areaIndex (3, 5, 8), true, ((mkRat (47573) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [241, 41, 235, 40, 237], ⟨areaIndex (3, 5, 6), true, ((mkRat (21633) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [33, 41, 239, 40, 237], ⟨areaIndex (4, 5, 6), true, ((mkRat (199943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [240, 41, 36, 218, 227], ⟨areaIndex (6, 8, 9), true, ((mkRat (61347) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [238, 3, 5, 10, 0, 14, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (103741) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [234, 3, 213, 14, 214, 245, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (13997) 125000))⟩⟩,
    ⟨.relation (.six 8 9 2 4 5 7), [245, 44, 246, 240, 232, 218, 59], ⟨areaIndex (2, 8, 9), true, ((mkRat (18121) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [245, 47, 3], ⟨areaIndex (0, 4, 5), false, ((mkRat (803259) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [234, 5, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (439217) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [234, 5, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (151261) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [242, 29, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (58833) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [60, 243, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (21141) 50000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [240, 60, 239], ⟨areaIndex (5, 8, 9), false, ((mkRat (82967) 200000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [40, 41, 244], ⟨areaIndex (5, 8, 9), true, ((mkRat (154347) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 245, 6, 3, 250, 15, 234], ⟨areaIndex (3, 5, 7), true, ((mkRat (145817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [222, 19, 7, 3, 0, 9, 223], ⟨areaIndex (1, 4, 5), true, ((mkRat (47229) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 2, true⟩, [55, 240, 247, 18, 47, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (871949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 2, true⟩, [85, 41, 29, 242, 46, 231, 257], ⟨areaIndex (0, 2, 6), false, ((mkRat (385931) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 1, 4, true⟩, [85, 41, 29, 242, 238, 256, 13], ⟨areaIndex (1, 4, 6), true, ((mkRat (105309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 0, 4, false⟩, [60, 254, 240, 239, 248, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (466571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 2, 7, false⟩, [60, 254, 240, 239, 232, 246, 22], ⟨areaIndex (2, 7, 9), true, ((mkRat (59001) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [60, 254, 240, 239, 234, 255, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (122297) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 4, 5, true⟩, [60, 254, 240, 239, 60], ⟨areaIndex (4, 5, 9), false, ((mkRat (306017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [252, 244, 240, 36, 243, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (200431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 3, 5, true⟩, [253, 244, 41, 40, 241, 251], ⟨areaIndex (3, 5, 6), true, ((mkRat (1697) 15625))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [253, 244, 41, 40, 33, 264], ⟨areaIndex (4, 5, 6), true, ((mkRat (100259) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [258, 19, 7], ⟨areaIndex (0, 2, 5), false, ((mkRat (292931) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [18, 261, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (105501) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 265, 266], ⟨areaIndex (3, 4, 5), true, ((mkRat (201063) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 262, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (215297) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [265, 29, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (18413) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [60, 266, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (84449) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [60, 240, 264], ⟨areaIndex (5, 8, 9), false, ((mkRat (10357) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 0, 13, 5, 260], ⟨areaIndex (1, 3, 4), true, ((mkRat (11599) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [240, 266, 33, 36, 272], ⟨areaIndex (4, 5, 9), true, ((mkRat (100421) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [37, 275, 38, 33, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (101161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [269, 82, 255, 33, 59], ⟨areaIndex (3, 5, 8), true, ((mkRat (47889) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [277, 41, 271, 40, 273], ⟨areaIndex (3, 5, 6), true, ((mkRat (6821) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [33, 41, 275, 40, 273], ⟨areaIndex (4, 5, 6), true, ((mkRat (200879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [276, 41, 36, 254, 263], ⟨areaIndex (6, 8, 9), true, ((mkRat (31139) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [274, 3, 5, 10, 0, 14, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (103847) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [270, 3, 249, 14, 250, 281, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (14161) 125000))⟩⟩,
    ⟨.relation (.six 8 9 2 4 5 7), [281, 44, 282, 276, 268, 254, 59], ⟨areaIndex (2, 8, 9), true, ((mkRat (7361) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [281, 47, 3], ⟨areaIndex (0, 4, 5), false, ((mkRat (803153) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [270, 5, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (221301) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [270, 5, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (305907) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [278, 29, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (9223) 31250))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [60, 279, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (105471) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [276, 60, 275], ⟨areaIndex (5, 8, 9), false, ((mkRat (1293) 3125))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [40, 41, 280], ⟨areaIndex (5, 8, 9), true, ((mkRat (77639) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 281, 6, 3, 286, 15, 270], ⟨areaIndex (3, 5, 7), true, ((mkRat (29301) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [258, 19, 7, 3, 0, 9, 259], ⟨areaIndex (1, 4, 5), true, ((mkRat (94483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 2, true⟩, [55, 276, 283, 18, 47, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (871811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 2, true⟩, [85, 41, 29, 278, 46, 267, 293], ⟨areaIndex (0, 2, 6), false, ((mkRat (771727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 1, 4, true⟩, [85, 41, 29, 278, 274, 292, 13], ⟨areaIndex (1, 4, 6), true, ((mkRat (13183) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 0, 4, false⟩, [60, 290, 276, 275, 284, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (116101) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 2, 7, false⟩, [60, 290, 276, 275, 268, 282, 22], ⟨areaIndex (2, 7, 9), true, ((mkRat (29827) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [60, 290, 276, 275, 270, 291, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (247037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 4, 5, true⟩, [60, 290, 276, 275, 60], ⟨areaIndex (4, 5, 9), false, ((mkRat (152023) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [288, 280, 276, 36, 279, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (3143) 15625))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 3, 5, true⟩, [289, 280, 41, 40, 277, 287], ⟨areaIndex (3, 5, 6), true, ((mkRat (6837) 62500))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [289, 280, 41, 40, 33, 300], ⟨areaIndex (4, 5, 6), true, ((mkRat (201201) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [294, 19, 7], ⟨areaIndex (0, 2, 5), false, ((mkRat (585727) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [18, 297, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (53077) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 301, 302], ⟨areaIndex (3, 4, 5), true, ((mkRat (403593) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 298, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (433037) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [301, 29, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (9231) 31250))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [60, 302, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (210781) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [60, 276, 300], ⟨areaIndex (5, 8, 9), false, ((mkRat (8269) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 0, 13, 5, 296], ⟨areaIndex (1, 3, 4), true, ((mkRat (3729) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [276, 302, 33, 36, 308], ⟨areaIndex (4, 5, 9), true, ((mkRat (201383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [37, 311, 38, 33, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (50611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [305, 82, 291, 33, 59], ⟨areaIndex (3, 5, 8), true, ((mkRat (96193) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [313, 41, 307, 40, 309], ⟨areaIndex (3, 5, 6), true, ((mkRat (109719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [33, 41, 311, 40, 309], ⟨areaIndex (4, 5, 6), true, ((mkRat (50351) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [312, 41, 36, 290, 299], ⟨areaIndex (6, 8, 9), true, ((mkRat (1968) 15625))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [310, 3, 5, 10, 0, 14, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (12991) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [306, 3, 285, 14, 286, 317, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (57107) 500000))⟩⟩,
    ⟨.relation (.six 8 9 2 4 5 7), [317, 44, 318, 312, 304, 290, 59], ⟨areaIndex (2, 8, 9), true, ((mkRat (186097) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [317, 47, 3], ⟨areaIndex (0, 4, 5), false, ((mkRat (12548) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [306, 5, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (89009) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [306, 5, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (6167) 20000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [314, 29, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (295719) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [60, 315, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (421359) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [312, 60, 311], ⟨areaIndex (5, 8, 9), false, ((mkRat (206579) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [40, 41, 316], ⟨areaIndex (5, 8, 9), true, ((mkRat (19497) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 317, 6, 3, 322, 15, 306], ⟨areaIndex (3, 5, 7), true, ((mkRat (36751) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [294, 19, 7, 3, 0, 9, 295], ⟨areaIndex (1, 4, 5), true, ((mkRat (47251) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 2, true⟩, [55, 312, 319, 18, 47, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (435867) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 2, true⟩, [85, 41, 29, 314, 46, 303, 329], ⟨areaIndex (0, 2, 6), false, ((mkRat (771653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 1, 4, true⟩, [85, 41, 29, 314, 310, 328, 13], ⟨areaIndex (1, 4, 6), true, ((mkRat (105581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 0, 4, false⟩, [60, 326, 312, 311, 320, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (462779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 2, 7, false⟩, [60, 326, 312, 311, 304, 318, 22], ⟨areaIndex (2, 7, 9), true, ((mkRat (15033) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [60, 326, 312, 311, 306, 327, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (62209) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 4, 5, true⟩, [60, 326, 312, 311, 60], ⟨areaIndex (4, 5, 9), false, ((mkRat (302589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [324, 316, 312, 36, 315, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (100779) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 3, 5, true⟩, [325, 316, 41, 40, 313, 323], ⟨areaIndex (3, 5, 6), true, ((mkRat (10987) 100000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [325, 316, 41, 40, 33, 336], ⟨areaIndex (4, 5, 6), true, ((mkRat (100793) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [18, 333, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (13329) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 337, 338], ⟨areaIndex (3, 4, 5), true, ((mkRat (50557) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 334, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (108709) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [337, 29, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (29587) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [60, 338, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (421177) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [60, 312, 336], ⟨areaIndex (5, 8, 9), false, ((mkRat (412983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 0, 13, 5, 332], ⟨areaIndex (1, 3, 4), true, ((mkRat (37421) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [312, 338, 33, 36, 343], ⟨areaIndex (4, 5, 9), true, ((mkRat (201689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [37, 346, 38, 33, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (101257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 4, 7, 8⟩), [317, 82, 318, 33, 59], ⟨areaIndex (2, 5, 8), true, ((mkRat (114067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [340, 82, 327, 33, 59], ⟨areaIndex (3, 5, 8), true, ((mkRat (96477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [349, 41, 342, 40, 344], ⟨areaIndex (3, 5, 6), true, ((mkRat (55039) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [33, 41, 346, 40, 344], ⟨areaIndex (4, 5, 6), true, ((mkRat (2017) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [347, 41, 36, 326, 335], ⟨areaIndex (6, 8, 9), true, ((mkRat (63499) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [345, 3, 5, 10, 0, 14, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (103989) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [341, 3, 321, 14, 322, 353, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (114887) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [353, 47, 3], ⟨areaIndex (0, 4, 5), false, ((mkRat (803011) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [341, 5, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (111711) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [341, 5, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (310149) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [350, 29, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (148039) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [60, 351, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (421063) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [347, 60, 346], ⟨areaIndex (5, 8, 9), false, ((mkRat (412817) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [40, 41, 352], ⟨areaIndex (5, 8, 9), true, ((mkRat (156499) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 353, 6, 3, 357, 15, 341], ⟨areaIndex (3, 5, 7), true, ((mkRat (147371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [330, 19, 7, 3, 0, 9, 331], ⟨areaIndex (1, 4, 5), true, ((mkRat (23629) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 0, 4, false⟩, [60, 361, 347, 346, 355, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (230781) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 2, 7, false⟩, [60, 361, 347, 346, 339, 354, 22], ⟨areaIndex (2, 7, 9), true, ((mkRat (48389) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [60, 361, 347, 346, 341, 362, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (125087) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 4, 5, true⟩, [60, 361, 347, 346, 60], ⟨areaIndex (4, 5, 9), false, ((mkRat (75377) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 2, 5, true⟩, [359, 352, 347, 36, 353, 19, 348], ⟨areaIndex (2, 5, 9), true, ((mkRat (100967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [359, 352, 347, 36, 351, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (50447) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 3, 5, true⟩, [360, 352, 41, 40, 349, 358], ⟨areaIndex (3, 5, 6), true, ((mkRat (110169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [360, 352, 41, 40, 33, 369], ⟨areaIndex (4, 5, 6), true, ((mkRat (50451) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [368, 3, 8], ⟨areaIndex (0, 2, 9), true, ((mkRat (286967) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [18, 365, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (85589) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 370, 371], ⟨areaIndex (3, 4, 5), true, ((mkRat (404973) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 366, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (218087) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [370, 29, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (296169) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [60, 371, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (420959) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [60, 347, 369], ⟨areaIndex (5, 8, 9), false, ((mkRat (206359) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 0, 13, 5, 364], ⟨areaIndex (1, 3, 4), true, ((mkRat (93799) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [37, 363, 32, 12, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (25613) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [347, 371, 33, 36, 377], ⟨areaIndex (4, 5, 9), true, ((mkRat (201863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [37, 381, 38, 33, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (25319) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [374, 82, 362, 33, 59], ⟨areaIndex (3, 5, 8), true, ((mkRat (24169) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [383, 41, 376, 40, 378], ⟨areaIndex (3, 5, 6), true, ((mkRat (55153) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [33, 41, 381, 40, 378], ⟨areaIndex (4, 5, 6), true, ((mkRat (201869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [382, 41, 36, 361, 367], ⟨areaIndex (6, 8, 9), true, ((mkRat (63891) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [379, 3, 5, 10, 0, 14, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (52017) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [375, 3, 356, 14, 357, 387, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (14423) 125000))⟩⟩,
    ⟨.relation (.six 8 9 2 4 5 7), [387, 44, 388, 382, 373, 361, 59], ⟨areaIndex (2, 8, 9), true, ((mkRat (47197) 250000))⟩⟩,
    ⟨.relation (.six 8 9 3 4 5 7), [374, 44, 362, 382, 375, 361, 59], ⟨areaIndex (3, 8, 9), true, ((mkRat (114939) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [387, 3, 6], ⟨areaIndex (0, 2, 4), true, ((mkRat (145017) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [387, 47, 3], ⟨areaIndex (0, 4, 5), false, ((mkRat (401483) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [375, 5, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (311487) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [18, 389, 382], ⟨areaIndex (2, 4, 8), true, ((mkRat (47883) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 384, 385], ⟨areaIndex (3, 4, 5), true, ((mkRat (16207) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 390, 382], ⟨areaIndex (3, 4, 8), true, ((mkRat (212077) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [60, 385, 40], ⟨areaIndex (4, 6, 8), false, ((mkRat (210447) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [382, 60, 381], ⟨areaIndex (5, 8, 9), false, ((mkRat (25789) 62500))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [382, 36, 386], ⟨areaIndex (4, 6, 8), true, ((mkRat (161029) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [397, 36, 386], ⟨areaIndex (4, 8, 9), false, ((mkRat (12507) 62500))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [40, 41, 386], ⟨areaIndex (5, 8, 9), true, ((mkRat (156891) 500000))⟩⟩,
    ⟨.relation (.contact 0), [391], ⟨areaIndex (0, 1, 3), true, ((mkRat (145017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 387, 6, 3, 393, 15, 375], ⟨areaIndex (3, 5, 7), true, ((mkRat (29529) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [56, 385, 384, 23, 402, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (141349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 7, false⟩, [60, 40, 399, 385, 375, 403, 30], ⟨areaIndex (3, 6, 7), true, ((mkRat (2534) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 0, 4, false⟩, [60, 401, 382, 381, 392, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (460651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [60, 401, 382, 381, 375, 403, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (10047) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [397, 386, 382, 36, 385, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (100959) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [398, 386, 41, 40, 33, 408], ⟨areaIndex (4, 5, 6), true, ((mkRat (25241) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 391 (0, 2, 4) true, [((mkRat (-145017) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 402 (0, 1, 3) false, [((mkRat (-145017) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 394 (2, 4, 8) false, [((mkRat (-47883) 125000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 375 (3, 4, 7) false, [((mkRat (-718087) 500000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 396 (3, 4, 8) false, [((mkRat (-712077) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 33 (4, 5, 8) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 4 (0, 2, 6) true, [((mkRat (-279) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 405 (3, 6, 7) false, [((mkRat (-2534) 15625), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 399 (4, 6, 8) true, [((mkRat (-161029) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 404 (0, 1, 6) false, [((mkRat (-141349) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 407 (3, 7, 9) true, [((mkRat (-10047) 40000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 382 (4, 8, 9) false, [((mkRat (-25319) 250000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 400 (4, 8, 9) false, [((mkRat (12507) 62500), []), (1, [3, 11]), (-1, [3, 13]), (-1, [10]), (1, [10, 13]), (-1, [11, 12]), (1, [12])]⟩,
    ⟨.endpoint 26 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 372 (0, 2, 9) true, [((mkRat (-286967) 1000000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 13 (1, 4, 9) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 38 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 7 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 409 (4, 5, 6) true, [((mkRat (-25241) 125000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 40 (5, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 11]), (1, [5, 6]), (-1, [5, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 406 (0, 4, 9) false, [((mkRat (460651) 1000000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.endpoint 395 (3, 4, 5) true, [((mkRat (23793) 40000), []), (-1, [2, 3]), (1, [2, 4]), (1, [3, 5]), (-1, [4]), (-1, [5])]⟩,
    ⟨.endpoint 32 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 383 (3, 5, 8) false, [((mkRat (-24169) 125000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 408 (4, 5, 9) true, [((mkRat (-100959) 500000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 401 (5, 8, 9) true, [((mkRat (-156891) 500000), []), (1, [4, 11]), (-1, [4, 13]), (-1, [5, 10]), (1, [5, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (2, 3, 9, 5) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 12]), (-1, [4, 13]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 15 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 30 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 379 (1, 3, 4) true, [((mkRat (406201) 500000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 37 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 380 (1, 4, 7) false, [((mkRat (-25613) 250000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 12 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 14 (2, 3, 5) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 397 (4, 6, 8) true, [((mkRat (210447) 500000), []), (-1, [3, 7]), (1, [3, 11]), (1, [6]), (-1, [6, 11]), (1, [7, 10]), (-1, [10])]⟩,
    ⟨.endpoint 41 (5, 6, 9) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 13]), (-1, [5, 6]), (1, [5, 12]), (1, [6, 13]), (-1, [7, 12])]⟩],
    [⟨0, 1, true, ((mkRat (145017) 500000))⟩,
    ⟨1, 0, true, ((mkRat (145017) 500000))⟩,
    ⟨2, 10, true, ((mkRat (14877) 31250))⟩,
    ⟨3, 2, false, ((mkRat (401263) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (691737) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (573897) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (140161) 250000))⟩,
    ⟨4, 11, true, ((mkRat (67849) 100000))⟩,
    ⟨5, 3, false, ((mkRat (130171) 1000000))⟩,
    ⟨5, 5, false, ((mkRat (60289) 500000))⟩,
    ⟨5, 10, true, ((mkRat (858159) 1000000))⟩,
    ⟨6, 1, true, ((mkRat (307607) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (279) 1000))⟩,
    ⟨7, 6, false, ((mkRat (12414) 15625))⟩,
    ⟨8, 7, false, ((mkRat (118379) 200000))⟩,
    ⟨9, 6, true, ((mkRat (141349) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (681719) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (435833) 500000))⟩,
    ⟨12, 13, true, ((mkRat (481529) 1000000))⟩,
    ⟨13, 12, true, ((mkRat (323869) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (64227) 125000))⟩,
    ⟨14, 1, true, ((mkRat (5144) 15625))⟩,
    ⟨15, 0, false, ((mkRat (946129) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (86747) 100000))⟩,
    ⟨17, 4, true, ((mkRat (179331) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (354477) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (748953) 1000000))⟩,
    ⟨20, 12, false, ((mkRat (573571) 1000000))⟩,
    ⟨21, 4, false, ((mkRat (395129) 500000))⟩,
    ⟨22, 8, true, ((mkRat (13584) 15625))⟩,
    ⟨23, 4, false, ((mkRat (786823) 1000000))⟩,
    ⟨24, 12, true, ((mkRat (82059) 250000))⟩,
    ⟨25, 12, false, ((mkRat (143269) 250000))⟩,
    ⟨26, 0, true, ((mkRat (5144) 15625))⟩,
    ⟨26, 1, false, ((mkRat (946129) 1000000))⟩,
    ⟨27, 4, false, ((mkRat (701977) 1000000))⟩,
    ⟨28, 2, true, ((mkRat (19659) 200000))⟩,
    ⟨29, 0, true, ((mkRat (178611) 250000))⟩,
    ⟨29, 3, true, ((mkRat (19659) 200000))⟩,
    ⟨30, 1, false, ((mkRat (183121) 200000))⟩,
    ⟨31, 2, false, ((mkRat (226497) 1000000))⟩,
    ⟨31, 8, true, ((mkRat (484329) 500000))⟩,
    ⟨31, 9, true, ((mkRat (376979) 500000))⟩,
    ⟨31, 10, false, ((mkRat (440679) 500000))⟩,
    ⟨4, 11, true, ((mkRat (21479) 31250))⟩,
    ⟨32, 0, false, ((mkRat (91927) 100000))⟩,
    ⟨33, 9, false, ((mkRat (220309) 250000))⟩,
    ⟨33, 11, true, ((mkRat (55343) 62500))⟩,
    ⟨34, 0, false, ((mkRat (919037) 1000000))⟩,
    ⟨35, 0, false, ((mkRat (22401) 25000))⟩,
    ⟨36, 1, true, ((mkRat (192821) 250000))⟩,
    ⟨36, 5, true, ((mkRat (25393) 250000))⟩,
    ⟨37, 2, true, ((mkRat (55259) 500000))⟩,
    ⟨37, 4, false, ((mkRat (549933) 1000000))⟩,
    ⟨5, 3, false, ((mkRat (54449) 500000))⟩,
    ⟨5, 5, false, ((mkRat (113737) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (174151) 200000))⟩,
    ⟨6, 7, true, ((mkRat (76179) 250000))⟩,
    ⟨8, 7, false, ((mkRat (588721) 1000000))⟩,
    ⟨38, 7, true, ((mkRat (351337) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (667567) 1000000))⟩,
    ⟨13, 12, true, ((mkRat (337201) 1000000))⟩,
    ⟨15, 0, false, ((mkRat (219409) 250000))⟩,
    ⟨16, 13, false, ((mkRat (216349) 250000))⟩,
    ⟨17, 4, true, ((mkRat (219127) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (189183) 500000))⟩,
    ⟨19, 6, false, ((mkRat (79657) 125000))⟩,
    ⟨39, 6, true, ((mkRat (94873) 250000))⟩,
    ⟨20, 12, false, ((mkRat (554891) 1000000))⟩,
    ⟨24, 12, true, ((mkRat (42643) 125000))⟩,
    ⟨25, 12, false, ((mkRat (482447) 1000000))⟩,
    ⟨26, 0, true, ((mkRat (192821) 250000))⟩,
    ⟨26, 1, false, ((mkRat (219409) 250000))⟩,
    ⟨29, 0, true, ((mkRat (85401) 100000))⟩,
    ⟨29, 3, true, ((mkRat (52983) 500000))⟩,
    ⟨31, 2, false, ((mkRat (161673) 1000000))⟩,
    ⟨31, 8, true, ((mkRat (247867) 250000))⟩,
    ⟨31, 9, true, ((mkRat (830081) 1000000))⟩,
    ⟨31, 10, false, ((mkRat (439667) 500000))⟩,
    ⟨33, 9, false, ((mkRat (879747) 1000000))⟩,
    ⟨33, 11, true, ((mkRat (956623) 1000000))⟩,
    ⟨36, 1, true, ((mkRat (32707) 40000))⟩,
    ⟨36, 5, true, ((mkRat (52983) 500000))⟩,
    ⟨37, 2, true, ((mkRat (120093) 1000000))⟩,
    ⟨37, 4, false, ((mkRat (97121) 250000))⟩],
    [((mkRat (85401) 100000), (mkRat (219409) 250000)), ((mkRat (32707) 40000), (mkRat (219409) 250000)), ((mkRat (120093) 1000000), (mkRat (161673) 1000000)), ((mkRat (52983) 500000), (mkRat (54449) 500000)), ((mkRat (219127) 1000000), (mkRat (97121) 250000)), ((mkRat (52983) 500000), (mkRat (113737) 1000000)), ((mkRat (94873) 250000), (mkRat (79657) 125000)), ((mkRat (351337) 1000000), (mkRat (588721) 1000000)), ((mkRat (247867) 250000), 1), ((mkRat (830081) 1000000), (mkRat (879747) 1000000)), ((mkRat (174151) 200000), (mkRat (439667) 500000)), ((mkRat (956623) 1000000), 1), ((mkRat (42643) 125000), (mkRat (482447) 1000000)), ((mkRat (667567) 1000000), (mkRat (216349) 250000))]⟩⟩

def bittt_node_rpmpmpEnd : CoordinateLeaf := ⟨bittt_node_rpmpmpStage0, 5⟩

def bittt_node_rpmpmpStage0Input : Box := [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]

def bittt_node_rpmpmpStage0Facts0 : List SFact := (Bracket.fact (9, 5, 6) true :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))

def bittt_node_rpmpmpStage0SignData1 : List SignStep := (bittt_node_rpmpmpStage0.signs.drop 0).take 8
def bittt_node_rpmpmpStage0Facts1 : List SFact := bittt_node_rpmpmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmpStage0Facts0
theorem bittt_node_rpmpmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts0 bittt_node_rpmpmpStage0SignData1 = some bittt_node_rpmpmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmpStage0SignData2 : List SignStep := (bittt_node_rpmpmpStage0.signs.drop 8).take 8
def bittt_node_rpmpmpStage0Facts2 : List SFact := bittt_node_rpmpmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmpStage0Facts1
theorem bittt_node_rpmpmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts1 bittt_node_rpmpmpStage0SignData2 = some bittt_node_rpmpmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmpStage0SignData3 : List SignStep := (bittt_node_rpmpmpStage0.signs.drop 16).take 8
def bittt_node_rpmpmpStage0Facts3 : List SFact := bittt_node_rpmpmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmpStage0Facts2
theorem bittt_node_rpmpmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts2 bittt_node_rpmpmpStage0SignData3 = some bittt_node_rpmpmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmpStage0SignData4 : List SignStep := (bittt_node_rpmpmpStage0.signs.drop 24).take 8
def bittt_node_rpmpmpStage0Facts4 : List SFact := bittt_node_rpmpmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmpStage0Facts3
theorem bittt_node_rpmpmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts3 bittt_node_rpmpmpStage0SignData4 = some bittt_node_rpmpmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmpStage0SignData5 : List SignStep := (bittt_node_rpmpmpStage0.signs.drop 32).take 6
def bittt_node_rpmpmpStage0Facts5 : List SFact := bittt_node_rpmpmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmpStage0Facts4
theorem bittt_node_rpmpmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts4 bittt_node_rpmpmpStage0SignData5 = some bittt_node_rpmpmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts0 bittt_node_rpmpmpStage0.signs = some bittt_node_rpmpmpStage0Facts5 := by
  let chunks := bittt_node_rpmpmpStage0SignData1 ++ (bittt_node_rpmpmpStage0SignData2 ++ (bittt_node_rpmpmpStage0SignData3 ++ (bittt_node_rpmpmpStage0SignData4 ++ (bittt_node_rpmpmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts0 steps = some bittt_node_rpmpmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmpStage0Signs4_checked (bittt_node_rpmpmpStage0Signs5_checked)))))

theorem bittt_node_rpmpmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmpStage0.area.seeds (56,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Seeds_checked : bittt_node_rpmpmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmpStage0Seeds0_checked, bittt_node_rpmpmpStage0Seeds1_checked, bittt_node_rpmpmpStage0Seeds2_checked, bittt_node_rpmpmpStage0Seeds3_checked, bittt_node_rpmpmpStage0Seeds4_checked, bittt_node_rpmpmpStage0Seeds5_checked, bittt_node_rpmpmpStage0Seeds6_checked, bittt_node_rpmpmpStage0Seeds7_checked]

def bittt_node_rpmpmpStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (279) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨249, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨257, true, ((mkRat (93) 1000))⟩,
    ⟨259, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨458, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (279) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨28, false, (1)⟩,
    ⟨29, false, ((mkRat (181063) 200000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨45, false, ((mkRat (805351) 1000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨248, false, ((mkRat (394577) 500000))⟩,
    ⟨345, false, ((mkRat (822649) 1000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨357, false, ((mkRat (17894203) 25000000))⟩,
    ⟨457, false, ((mkRat (822649) 1000000))⟩,
    ⟨458, false, ((mkRat (357881339) 500000000))⟩,
    ⟨25, false, ((mkRat (143863) 200000))⟩,
    ⟨456, false, ((mkRat (343763) 1000000))⟩,
    ⟨468, false, ((mkRat (529763) 1000000))⟩,
    ⟨459, false, ((mkRat (343763) 1000000))⟩,
    ⟨589, false, ((mkRat (529763) 1000000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨459, true, ((mkRat (69079) 500000))⟩,
    ⟨489, true, ((mkRat (47037) 500000))⟩,
    ⟨456, true, ((mkRat (29217) 200000))⟩,
    ⟨579, true, ((mkRat (72117) 250000))⟩,
    ⟨379, true, ((mkRat (1919) 12500))⟩,
    ⟨689, true, ((mkRat (100929) 1000000))⟩,
    ⟨245, true, ((mkRat (24571) 250000))⟩,
    ⟨279, true, ((mkRat (69463) 500000))⟩,
    ⟨289, true, ((mkRat (126089) 1000000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨247, true, ((mkRat (162463) 500000))⟩,
    ⟨347, true, ((mkRat (1061) 3125))⟩,
    ⟨468, false, ((mkRat (238339) 500000))⟩,
    ⟨589, false, ((mkRat (483531) 1000000))⟩,
    ⟨589, true, ((mkRat (286929) 1000000))⟩,
    ⟨578, true, ((mkRat (140221) 1000000))⟩,
    ⟨357, true, ((mkRat (3811) 31250))⟩,
    ⟨29, false, ((mkRat (110099) 125000))⟩,
    ⟨359, false, ((mkRat (1123) 1600))⟩,
    ⟨26, false, ((mkRat (796011) 1000000))⟩,
    ⟨146, true, ((mkRat (97341) 1000000))⟩,
    ⟨49, false, ((mkRat (492187) 1000000))⟩,
    ⟨279, true, ((mkRat (46493) 250000))⟩,
    ⟨379, true, ((mkRat (48907) 250000))⟩,
    ⟨459, false, ((mkRat (8369) 25000))⟩,
    ⟨459, true, ((mkRat (164229) 1000000))⟩,
    ⟨456, true, ((mkRat (165067) 1000000))⟩,
    ⟨25, false, ((mkRat (610011) 1000000))⟩,
    ⟨247, true, ((mkRat (92993) 250000))⟩,
    ⟨347, true, ((mkRat (95407) 250000))⟩,
    ⟨468, false, ((mkRat (14303) 31250))⟩,
    ⟨589, false, ((mkRat (22873) 50000))⟩,
    ⟨134, true, ((mkRat (7037) 40000))⟩,
    ⟨459, true, ((mkRat (87471) 500000))⟩,
    ⟨489, true, ((mkRat (98233) 1000000))⟩,
    ⟨257, true, ((mkRat (46513) 500000))⟩,
    ⟨456, true, ((mkRat (44163) 250000))⟩,
    ⟨689, true, ((mkRat (53501) 500000))⟩,
    ⟨245, true, ((mkRat (102949) 1000000))⟩,
    ⟨289, true, ((mkRat (30497) 200000))⟩,
    ⟨45, false, ((mkRat (804051) 1000000))⟩,
    ⟨47, true, ((mkRat (98409) 250000))⟩,
    ⟨37, true, ((mkRat (256941) 1000000))⟩,
    ⟨468, false, ((mkRat (446111) 1000000))⟩,
    ⟨589, false, ((mkRat (110647) 250000))⟩,
    ⟨589, true, ((mkRat (146501) 500000))⟩,
    ⟨357, true, ((mkRat (136719) 1000000))⟩,
    ⟨145, true, ((mkRat (93507) 1000000))⟩,
    ⟨29, false, ((mkRat (437761) 500000))⟩,
    ⟨26, false, ((mkRat (155531) 200000))⟩,
    ⟨146, true, ((mkRat (52027) 500000))⟩,
    ⟨49, false, ((mkRat (484879) 1000000))⟩,
    ⟨279, true, ((mkRat (103601) 500000))⟩,
    ⟨379, true, ((mkRat (217151) 1000000))⟩,
    ⟨459, false, ((mkRat (20283) 62500))⟩,
    ⟨459, true, ((mkRat (7343) 40000))⟩,
    ⟨456, true, ((mkRat (92201) 500000))⟩,
    ⟨25, false, ((mkRat (118331) 200000))⟩,
    ⟨247, true, ((mkRat (196601) 500000))⟩,
    ⟨345, true, ((mkRat (185201) 500000))⟩,
    ⟨347, true, ((mkRat (403151) 1000000))⟩,
    ⟨468, false, ((mkRat (438361) 1000000))⟩,
    ⟨589, false, ((mkRat (86791) 200000))⟩,
    ⟨134, true, ((mkRat (178577) 1000000))⟩,
    ⟨459, true, ((mkRat (188557) 1000000))⟩,
    ⟨489, true, ((mkRat (24943) 250000))⟩,
    ⟨358, true, ((mkRat (178473) 1000000))⟩,
    ⟨356, true, ((mkRat (2451) 25000))⟩,
    ⟨456, true, ((mkRat (94569) 500000))⟩,
    ⟨689, true, ((mkRat (112557) 1000000))⟩,
    ⟨245, true, ((mkRat (20639) 200000))⟩,
    ⟨257, true, ((mkRat (50747) 500000))⟩,
    ⟨289, true, ((mkRat (164021) 1000000))⟩,
    ⟨45, false, ((mkRat (160761) 200000))⟩,
    ⟨47, true, ((mkRat (415159) 1000000))⟩,
    ⟨37, true, ((mkRat (4351) 15625))⟩,
    ⟨359, true, ((mkRat (7101) 25000))⟩,
    ⟨468, false, ((mkRat (3469) 8000))⟩,
    ⟨589, false, ((mkRat (213717) 500000))⟩,
    ⟨589, true, ((mkRat (298557) 1000000))⟩,
    ⟨357, true, ((mkRat (140983) 1000000))⟩,
    ⟨145, true, ((mkRat (94321) 1000000))⟩,
    ⟨29, false, ((mkRat (873571) 1000000))⟩,
    ⟨26, false, ((mkRat (773789) 1000000))⟩,
    ⟨146, true, ((mkRat (52257) 500000))⟩,
    ⟨49, false, ((mkRat (478387) 1000000))⟩,
    ⟨279, true, ((mkRat (219403) 1000000))⟩,
    ⟨379, true, ((mkRat (229057) 1000000))⟩,
    ⟨459, false, ((mkRat (158717) 500000))⟩,
    ⟨459, true, ((mkRat (192361) 1000000))⟩,
    ⟨356, true, ((mkRat (12579) 125000))⟩,
    ⟨456, true, ((mkRat (48213) 250000))⟩,
    ⟨25, false, ((mkRat (587789) 1000000))⟩,
    ⟨247, true, ((mkRat (405403) 1000000))⟩,
    ⟨345, true, ((mkRat (96621) 250000))⟩,
    ⟨347, true, ((mkRat (415057) 1000000))⟩,
    ⟨359, true, ((mkRat (35829) 125000))⟩,
    ⟨468, false, ((mkRat (429911) 1000000))⟩,
    ⟨589, false, ((mkRat (42363) 100000))⟩,
    ⟨134, true, ((mkRat (181) 1000))⟩,
    ⟨459, true, ((mkRat (38977) 200000))⟩,
    ⟨489, true, ((mkRat (100487) 1000000))⟩,
    ⟨358, true, ((mkRat (184811) 1000000))⟩,
    ⟨356, true, ((mkRat (12937) 125000))⟩,
    ⟨456, true, ((mkRat (195137) 1000000))⟩,
    ⟨689, true, ((mkRat (116909) 1000000))⟩,
    ⟨245, true, ((mkRat (103421) 1000000))⟩,
    ⟨257, true, ((mkRat (106933) 1000000))⟩,
    ⟨289, true, ((mkRat (171883) 1000000))⟩,
    ⟨45, false, ((mkRat (803579) 1000000))⟩,
    ⟨47, true, ((mkRat (85413) 200000))⟩,
    ⟨37, true, ((mkRat (29037) 100000))⟩,
    ⟨359, true, ((mkRat (36187) 125000))⟩,
    ⟨468, false, ((mkRat (213813) 500000))⟩,
    ⟨589, false, ((mkRat (420391) 1000000))⟩,
    ⟨589, true, ((mkRat (302909) 1000000))⟩,
    ⟨357, true, ((mkRat (143363) 1000000))⟩,
    ⟨145, true, ((mkRat (94383) 1000000))⟩,
    ⟨29, false, ((mkRat (174533) 200000))⟩,
    ⟨26, false, ((mkRat (77261) 100000))⟩,
    ⟨146, true, ((mkRat (104843) 1000000))⟩,
    ⟨49, false, ((mkRat (47331) 100000))⟩,
    ⟨279, true, ((mkRat (56791) 250000))⟩,
    ⟨379, true, ((mkRat (59091) 250000))⟩,
    ⟨459, false, ((mkRat (312367) 1000000))⟩,
    ⟨459, true, ((mkRat (39357) 200000))⟩,
    ⟨356, true, ((mkRat (104927) 1000000))⟩,
    ⟨456, true, ((mkRat (197061) 1000000))⟩,
    ⟨25, false, ((mkRat (58661) 100000))⟩,
    ⟨247, true, ((mkRat (103291) 250000))⟩,
    ⟨345, true, ((mkRat (98747) 250000))⟩,
    ⟨347, true, ((mkRat (105591) 250000))⟩,
    ⟨359, true, ((mkRat (290927) 1000000))⟩,
    ⟨468, false, ((mkRat (212851) 500000))⟩,
    ⟨589, false, ((mkRat (418491) 1000000))⟩,
    ⟨134, true, ((mkRat (91471) 500000))⟩,
    ⟨459, true, ((mkRat (198129) 1000000))⟩,
    ⟨489, true, ((mkRat (50427) 500000))⟩,
    ⟨358, true, ((mkRat (188269) 1000000))⟩,
    ⟨356, true, ((mkRat (10649) 100000))⟩,
    ⟨456, true, ((mkRat (39651) 200000))⟩,
    ⟨689, true, ((mkRat (120211) 1000000))⟩,
    ⟨245, true, ((mkRat (103601) 1000000))⟩,
    ⟨257, true, ((mkRat (110031) 1000000))⟩,
    ⟨289, true, ((mkRat (177333) 1000000))⟩,
    ⟨45, false, ((mkRat (803399) 1000000))⟩,
    ⟨47, true, ((mkRat (108593) 250000))⟩,
    ⟨37, true, ((mkRat (297677) 1000000))⟩,
    ⟨359, true, ((mkRat (29249) 100000))⟩,
    ⟨468, false, ((mkRat (106127) 250000))⟩,
    ⟨589, false, ((mkRat (20839) 50000))⟩,
    ⟨589, true, ((mkRat (306211) 1000000))⟩,
    ⟨357, true, ((mkRat (28967) 200000))⟩,
    ⟨145, true, ((mkRat (3777) 40000))⟩,
    ⟨29, false, ((mkRat (4361) 5000))⟩,
    ⟨26, false, ((mkRat (48257) 62500))⟩,
    ⟨146, true, ((mkRat (52553) 500000))⟩,
    ⟨49, false, ((mkRat (469463) 1000000))⟩,
    ⟨279, true, ((mkRat (232369) 1000000))⟩,
    ⟨379, true, ((mkRat (241209) 1000000))⟩,
    ⟨459, false, ((mkRat (154349) 500000))⟩,
    ⟨459, true, ((mkRat (9957) 50000))⟩,
    ⟨356, true, ((mkRat (26819) 250000))⟩,
    ⟨456, true, ((mkRat (99647) 500000))⟩,
    ⟨25, false, ((mkRat (9158) 15625))⟩,
    ⟨247, true, ((mkRat (418369) 1000000))⟩,
    ⟨345, true, ((mkRat (39957) 100000))⟩,
    ⟨347, true, ((mkRat (427209) 1000000))⟩,
    ⟨359, true, ((mkRat (73319) 250000))⟩,
    ⟨468, false, ((mkRat (423469) 1000000))⟩,
    ⟨589, false, ((mkRat (415769) 1000000))⟩,
    ⟨134, true, ((mkRat (184441) 1000000))⟩,
    ⟨459, true, ((mkRat (49969) 250000))⟩,
    ⟨489, true, ((mkRat (25263) 250000))⟩,
    ⟨358, true, ((mkRat (47573) 250000))⟩,
    ⟨356, true, ((mkRat (21633) 200000))⟩,
    ⟨456, true, ((mkRat (199943) 1000000))⟩,
    ⟨689, true, ((mkRat (61347) 500000))⟩,
    ⟨245, true, ((mkRat (103741) 1000000))⟩,
    ⟨257, true, ((mkRat (13997) 125000))⟩,
    ⟨289, true, ((mkRat (18121) 100000))⟩,
    ⟨45, false, ((mkRat (803259) 1000000))⟩,
    ⟨47, true, ((mkRat (439217) 1000000))⟩,
    ⟨37, true, ((mkRat (151261) 500000))⟩,
    ⟨359, true, ((mkRat (58833) 200000))⟩,
    ⟨468, false, ((mkRat (21141) 50000))⟩,
    ⟨589, false, ((mkRat (82967) 200000))⟩,
    ⟨589, true, ((mkRat (154347) 500000))⟩,
    ⟨357, true, ((mkRat (145817) 1000000))⟩,
    ⟨145, true, ((mkRat (47229) 500000))⟩,
    ⟨29, false, ((mkRat (871949) 1000000))⟩,
    ⟨26, false, ((mkRat (385931) 500000))⟩,
    ⟨146, true, ((mkRat (105309) 1000000))⟩,
    ⟨49, false, ((mkRat (466571) 1000000))⟩,
    ⟨279, true, ((mkRat (59001) 250000))⟩,
    ⟨379, true, ((mkRat (122297) 500000))⟩,
    ⟨459, false, ((mkRat (306017) 1000000))⟩,
    ⟨459, true, ((mkRat (200431) 1000000))⟩,
    ⟨356, true, ((mkRat (1697) 15625))⟩,
    ⟨456, true, ((mkRat (100259) 500000))⟩,
    ⟨25, false, ((mkRat (292931) 500000))⟩,
    ⟨247, true, ((mkRat (105501) 250000))⟩,
    ⟨345, true, ((mkRat (201063) 500000))⟩,
    ⟨347, true, ((mkRat (215297) 500000))⟩,
    ⟨359, true, ((mkRat (18413) 62500))⟩,
    ⟨468, false, ((mkRat (84449) 200000))⟩,
    ⟨589, false, ((mkRat (10357) 25000))⟩,
    ⟨134, true, ((mkRat (11599) 62500))⟩,
    ⟨459, true, ((mkRat (100421) 500000))⟩,
    ⟨489, true, ((mkRat (101161) 1000000))⟩,
    ⟨358, true, ((mkRat (47889) 250000))⟩,
    ⟨356, true, ((mkRat (6821) 62500))⟩,
    ⟨456, true, ((mkRat (200879) 1000000))⟩,
    ⟨689, true, ((mkRat (31139) 250000))⟩,
    ⟨245, true, ((mkRat (103847) 1000000))⟩,
    ⟨257, true, ((mkRat (14161) 125000))⟩,
    ⟨289, true, ((mkRat (7361) 40000))⟩,
    ⟨45, false, ((mkRat (803153) 1000000))⟩,
    ⟨47, true, ((mkRat (221301) 500000))⟩,
    ⟨37, true, ((mkRat (305907) 1000000))⟩,
    ⟨359, true, ((mkRat (9223) 31250))⟩,
    ⟨468, false, ((mkRat (105471) 250000))⟩,
    ⟨589, false, ((mkRat (1293) 3125))⟩,
    ⟨589, true, ((mkRat (77639) 250000))⟩,
    ⟨357, true, ((mkRat (29301) 200000))⟩,
    ⟨145, true, ((mkRat (94483) 1000000))⟩,
    ⟨29, false, ((mkRat (871811) 1000000))⟩,
    ⟨26, false, ((mkRat (771727) 1000000))⟩,
    ⟨146, true, ((mkRat (13183) 125000))⟩,
    ⟨49, false, ((mkRat (116101) 250000))⟩,
    ⟨279, true, ((mkRat (29827) 125000))⟩,
    ⟨379, true, ((mkRat (247037) 1000000))⟩,
    ⟨459, false, ((mkRat (152023) 500000))⟩,
    ⟨459, true, ((mkRat (3143) 15625))⟩,
    ⟨356, true, ((mkRat (6837) 62500))⟩,
    ⟨456, true, ((mkRat (201201) 1000000))⟩,
    ⟨25, false, ((mkRat (585727) 1000000))⟩,
    ⟨247, true, ((mkRat (53077) 125000))⟩,
    ⟨345, true, ((mkRat (403593) 1000000))⟩,
    ⟨347, true, ((mkRat (433037) 1000000))⟩,
    ⟨359, true, ((mkRat (9231) 31250))⟩,
    ⟨468, false, ((mkRat (210781) 500000))⟩,
    ⟨589, false, ((mkRat (8269) 20000))⟩,
    ⟨134, true, ((mkRat (3729) 20000))⟩,
    ⟨459, true, ((mkRat (201383) 1000000))⟩,
    ⟨489, true, ((mkRat (50611) 500000))⟩,
    ⟨358, true, ((mkRat (96193) 500000))⟩,
    ⟨356, true, ((mkRat (109719) 1000000))⟩,
    ⟨456, true, ((mkRat (50351) 250000))⟩,
    ⟨689, true, ((mkRat (1968) 15625))⟩,
    ⟨245, true, ((mkRat (12991) 125000))⟩,
    ⟨257, true, ((mkRat (57107) 500000))⟩,
    ⟨289, true, ((mkRat (186097) 1000000))⟩,
    ⟨45, false, ((mkRat (12548) 15625))⟩,
    ⟨47, true, ((mkRat (89009) 200000))⟩,
    ⟨37, true, ((mkRat (6167) 20000))⟩,
    ⟨359, true, ((mkRat (295719) 1000000))⟩,
    ⟨468, false, ((mkRat (421359) 1000000))⟩,
    ⟨589, false, ((mkRat (206579) 500000))⟩,
    ⟨589, true, ((mkRat (19497) 62500))⟩,
    ⟨357, true, ((mkRat (36751) 250000))⟩,
    ⟨145, true, ((mkRat (47251) 500000))⟩,
    ⟨29, false, ((mkRat (435867) 500000))⟩,
    ⟨26, false, ((mkRat (771653) 1000000))⟩,
    ⟨146, true, ((mkRat (105581) 1000000))⟩,
    ⟨49, false, ((mkRat (462779) 1000000))⟩,
    ⟨279, true, ((mkRat (15033) 62500))⟩,
    ⟨379, true, ((mkRat (62209) 250000))⟩,
    ⟨459, false, ((mkRat (302589) 1000000))⟩,
    ⟨459, true, ((mkRat (100779) 500000))⟩,
    ⟨356, true, ((mkRat (10987) 100000))⟩,
    ⟨456, true, ((mkRat (100793) 500000))⟩,
    ⟨247, true, ((mkRat (13329) 31250))⟩,
    ⟨345, true, ((mkRat (50557) 125000))⟩,
    ⟨347, true, ((mkRat (108709) 250000))⟩,
    ⟨359, true, ((mkRat (29587) 100000))⟩,
    ⟨468, false, ((mkRat (421177) 1000000))⟩,
    ⟨589, false, ((mkRat (412983) 1000000))⟩,
    ⟨134, true, ((mkRat (37421) 200000))⟩,
    ⟨459, true, ((mkRat (201689) 1000000))⟩,
    ⟨489, true, ((mkRat (101257) 1000000))⟩,
    ⟨258, true, ((mkRat (114067) 1000000))⟩,
    ⟨358, true, ((mkRat (96477) 500000))⟩,
    ⟨356, true, ((mkRat (55039) 500000))⟩,
    ⟨456, true, ((mkRat (2017) 10000))⟩,
    ⟨689, true, ((mkRat (63499) 500000))⟩,
    ⟨245, true, ((mkRat (103989) 1000000))⟩,
    ⟨257, true, ((mkRat (114887) 1000000))⟩,
    ⟨45, false, ((mkRat (803011) 1000000))⟩,
    ⟨47, true, ((mkRat (111711) 250000))⟩,
    ⟨37, true, ((mkRat (310149) 1000000))⟩,
    ⟨359, true, ((mkRat (148039) 500000))⟩,
    ⟨468, false, ((mkRat (421063) 1000000))⟩,
    ⟨589, false, ((mkRat (412817) 1000000))⟩,
    ⟨589, true, ((mkRat (156499) 500000))⟩,
    ⟨357, true, ((mkRat (147371) 1000000))⟩,
    ⟨145, true, ((mkRat (23629) 250000))⟩,
    ⟨49, false, ((mkRat (230781) 500000))⟩,
    ⟨279, true, ((mkRat (48389) 200000))⟩,
    ⟨379, true, ((mkRat (125087) 500000))⟩,
    ⟨459, false, ((mkRat (75377) 250000))⟩,
    ⟨259, true, ((mkRat (100967) 1000000))⟩,
    ⟨459, true, ((mkRat (50447) 250000))⟩,
    ⟨356, true, ((mkRat (110169) 1000000))⟩,
    ⟨456, true, ((mkRat (50451) 250000))⟩,
    ⟨29, true, ((mkRat (286967) 1000000))⟩,
    ⟨247, true, ((mkRat (85589) 200000))⟩,
    ⟨345, true, ((mkRat (404973) 1000000))⟩,
    ⟨347, true, ((mkRat (218087) 500000))⟩,
    ⟨359, true, ((mkRat (296169) 1000000))⟩,
    ⟨468, false, ((mkRat (420959) 1000000))⟩,
    ⟨589, false, ((mkRat (206359) 500000))⟩,
    ⟨134, true, ((mkRat (93799) 500000))⟩,
    ⟨147, true, ((mkRat (25613) 250000))⟩,
    ⟨459, true, ((mkRat (201863) 1000000))⟩,
    ⟨489, true, ((mkRat (25319) 250000))⟩,
    ⟨358, true, ((mkRat (24169) 125000))⟩,
    ⟨356, true, ((mkRat (55153) 500000))⟩,
    ⟨456, true, ((mkRat (201869) 1000000))⟩,
    ⟨689, true, ((mkRat (63891) 500000))⟩,
    ⟨245, true, ((mkRat (52017) 500000))⟩,
    ⟨257, true, ((mkRat (14423) 125000))⟩,
    ⟨289, true, ((mkRat (47197) 250000))⟩,
    ⟨389, true, ((mkRat (114939) 500000))⟩,
    ⟨24, true, ((mkRat (145017) 500000))⟩,
    ⟨45, false, ((mkRat (401483) 500000))⟩,
    ⟨37, true, ((mkRat (311487) 1000000))⟩,
    ⟨248, true, ((mkRat (47883) 125000))⟩,
    ⟨345, true, ((mkRat (16207) 40000))⟩,
    ⟨348, true, ((mkRat (212077) 500000))⟩,
    ⟨468, false, ((mkRat (210447) 500000))⟩,
    ⟨589, false, ((mkRat (25789) 62500))⟩,
    ⟨468, true, ((mkRat (161029) 500000))⟩,
    ⟨489, false, ((mkRat (12507) 62500))⟩,
    ⟨589, true, ((mkRat (156891) 500000))⟩,
    ⟨13, true, ((mkRat (145017) 500000))⟩,
    ⟨357, true, ((mkRat (29529) 200000))⟩,
    ⟨16, true, ((mkRat (141349) 1000000))⟩,
    ⟨367, true, ((mkRat (2534) 15625))⟩,
    ⟨49, false, ((mkRat (460651) 1000000))⟩,
    ⟨379, true, ((mkRat (10047) 40000))⟩,
    ⟨459, true, ((mkRat (100959) 500000))⟩,
    ⟨456, true, ((mkRat (25241) 125000))⟩]
theorem bittt_node_rpmpmpStage0Records_eq : bittt_node_rpmpmpStage0Records = bittt_node_rpmpmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmpStage0Area0_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area1_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area2_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area3_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area4_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area5_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area6_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area7_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area8_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area9_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area10_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area11_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area12_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area13_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area14_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area15_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area16_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area17_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area18_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area19_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area20_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area21_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area22_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area23_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area24_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area25_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area26_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area27_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area28_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area29_checked :
    bittt_node_rpmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records (348,1) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Area_checked :
    bittt_node_rpmpmpStage0.area.check .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 1)] bittt_node_rpmpmpStage0Records_eq (by decide +kernel) bittt_node_rpmpmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmpStage0Area0_checked, bittt_node_rpmpmpStage0Area1_checked, bittt_node_rpmpmpStage0Area2_checked, bittt_node_rpmpmpStage0Area3_checked, bittt_node_rpmpmpStage0Area4_checked, bittt_node_rpmpmpStage0Area5_checked, bittt_node_rpmpmpStage0Area6_checked, bittt_node_rpmpmpStage0Area7_checked, bittt_node_rpmpmpStage0Area8_checked, bittt_node_rpmpmpStage0Area9_checked, bittt_node_rpmpmpStage0Area10_checked, bittt_node_rpmpmpStage0Area11_checked, bittt_node_rpmpmpStage0Area12_checked, bittt_node_rpmpmpStage0Area13_checked, bittt_node_rpmpmpStage0Area14_checked, bittt_node_rpmpmpStage0Area15_checked, bittt_node_rpmpmpStage0Area16_checked, bittt_node_rpmpmpStage0Area17_checked, bittt_node_rpmpmpStage0Area18_checked, bittt_node_rpmpmpStage0Area19_checked, bittt_node_rpmpmpStage0Area20_checked, bittt_node_rpmpmpStage0Area21_checked, bittt_node_rpmpmpStage0Area22_checked, bittt_node_rpmpmpStage0Area23_checked, bittt_node_rpmpmpStage0Area24_checked, bittt_node_rpmpmpStage0Area25_checked, bittt_node_rpmpmpStage0Area26_checked, bittt_node_rpmpmpStage0Area27_checked, bittt_node_rpmpmpStage0Area28_checked, bittt_node_rpmpmpStage0Area29_checked]

theorem bittt_node_rpmpmpStage0Factors0_checked :
    (listSlice bittt_node_rpmpmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Factors1_checked :
    (listSlice bittt_node_rpmpmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Factors2_checked :
    (listSlice bittt_node_rpmpmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Factors3_checked :
    (listSlice bittt_node_rpmpmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Factors4_checked :
    (listSlice bittt_node_rpmpmpStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Factors_checked : bittt_node_rpmpmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmpStage0Factors0_checked, bittt_node_rpmpmpStage0Factors1_checked, bittt_node_rpmpmpStage0Factors2_checked, bittt_node_rpmpmpStage0Factors3_checked, bittt_node_rpmpmpStage0Factors4_checked]

def bittt_node_rpmpmpStage0CutData1 : List Cut := (bittt_node_rpmpmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmpStage0CutBox1 : Box := [((mkRat (145017) 500000), 1), ((mkRat (145017) 500000), 1), ((mkRat (93) 1000), (mkRat (401263) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (691737) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (14877) 31250), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rpmpmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0CutData1 = some bittt_node_rpmpmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmpStage0CutData2 : List Cut := (bittt_node_rpmpmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmpStage0CutBox2 : Box := [((mkRat (145017) 500000), 1), ((mkRat (145017) 500000), 1), ((mkRat (93) 1000), (mkRat (401263) 1000000)), ((mkRat (93) 1000), (mkRat (130171) 1000000)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (60289) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (691737) 1000000), 1), ((mkRat (573897) 1000000), (mkRat (11027) 12500)), ((mkRat (140161) 250000), (mkRat (441077) 500000)), ((mkRat (67849) 100000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rpmpmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0CutBox1 bittt_node_rpmpmpStage0CutData2 = some bittt_node_rpmpmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmpStage0CutData3 : List Cut := (bittt_node_rpmpmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmpStage0CutBox3 : Box := [((mkRat (145017) 500000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (401263) 1000000)), ((mkRat (93) 1000), (mkRat (130171) 1000000)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (60289) 500000)), ((mkRat (93) 1000), (mkRat (12414) 15625)), ((mkRat (279) 1000), (mkRat (118379) 200000)), ((mkRat (691737) 1000000), 1), ((mkRat (573897) 1000000), (mkRat (11027) 12500)), ((mkRat (858159) 1000000), (mkRat (441077) 500000)), ((mkRat (67849) 100000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rpmpmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0CutBox2 bittt_node_rpmpmpStage0CutData3 = some bittt_node_rpmpmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmpStage0CutData4 : List Cut := (bittt_node_rpmpmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmpStage0CutBox4 : Box := [((mkRat (145017) 500000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (401263) 1000000)), ((mkRat (93) 1000), (mkRat (130171) 1000000)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (60289) 500000)), ((mkRat (141349) 1000000), (mkRat (12414) 15625)), ((mkRat (279) 1000), (mkRat (118379) 200000)), ((mkRat (691737) 1000000), 1), ((mkRat (573897) 1000000), (mkRat (11027) 12500)), ((mkRat (858159) 1000000), (mkRat (441077) 500000)), ((mkRat (67849) 100000), 1), ((mkRat (323869) 1000000), (mkRat (681719) 1000000)), ((mkRat (481529) 1000000), (mkRat (435833) 500000))]
theorem bittt_node_rpmpmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0CutBox3 bittt_node_rpmpmpStage0CutData4 = some bittt_node_rpmpmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmpStage0CutData5 : List Cut := (bittt_node_rpmpmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmpStage0CutBox5 : Box := [((mkRat (145017) 500000), (mkRat (946129) 1000000)), ((mkRat (5144) 15625), 1), ((mkRat (93) 1000), (mkRat (401263) 1000000)), ((mkRat (93) 1000), (mkRat (130171) 1000000)), ((mkRat (179331) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (60289) 500000)), ((mkRat (141349) 1000000), (mkRat (12414) 15625)), ((mkRat (279) 1000), (mkRat (118379) 200000)), ((mkRat (691737) 1000000), 1), ((mkRat (573897) 1000000), (mkRat (11027) 12500)), ((mkRat (858159) 1000000), (mkRat (441077) 500000)), ((mkRat (67849) 100000), 1), ((mkRat (323869) 1000000), (mkRat (681719) 1000000)), ((mkRat (64227) 125000), (mkRat (86747) 100000))]
theorem bittt_node_rpmpmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0CutBox4 bittt_node_rpmpmpStage0CutData5 = some bittt_node_rpmpmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmpStage0CutData6 : List Cut := (bittt_node_rpmpmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmpStage0CutBox6 : Box := [((mkRat (145017) 500000), (mkRat (946129) 1000000)), ((mkRat (5144) 15625), 1), ((mkRat (93) 1000), (mkRat (401263) 1000000)), ((mkRat (93) 1000), (mkRat (130171) 1000000)), ((mkRat (179331) 1000000), (mkRat (395129) 500000)), ((mkRat (93) 1000), (mkRat (60289) 500000)), ((mkRat (354477) 1000000), (mkRat (748953) 1000000)), ((mkRat (279) 1000), (mkRat (118379) 200000)), ((mkRat (13584) 15625), 1), ((mkRat (573897) 1000000), (mkRat (11027) 12500)), ((mkRat (858159) 1000000), (mkRat (441077) 500000)), ((mkRat (67849) 100000), 1), ((mkRat (323869) 1000000), (mkRat (573571) 1000000)), ((mkRat (64227) 125000), (mkRat (86747) 100000))]
theorem bittt_node_rpmpmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0CutBox5 bittt_node_rpmpmpStage0CutData6 = some bittt_node_rpmpmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmpStage0CutData7 : List Cut := (bittt_node_rpmpmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmpStage0CutBox7 : Box := [((mkRat (5144) 15625), (mkRat (946129) 1000000)), ((mkRat (5144) 15625), (mkRat (946129) 1000000)), ((mkRat (93) 1000), (mkRat (401263) 1000000)), ((mkRat (93) 1000), (mkRat (130171) 1000000)), ((mkRat (179331) 1000000), (mkRat (786823) 1000000)), ((mkRat (93) 1000), (mkRat (60289) 500000)), ((mkRat (354477) 1000000), (mkRat (748953) 1000000)), ((mkRat (279) 1000), (mkRat (118379) 200000)), ((mkRat (13584) 15625), 1), ((mkRat (573897) 1000000), (mkRat (11027) 12500)), ((mkRat (858159) 1000000), (mkRat (441077) 500000)), ((mkRat (67849) 100000), 1), ((mkRat (82059) 250000), (mkRat (143269) 250000)), ((mkRat (64227) 125000), (mkRat (86747) 100000))]
theorem bittt_node_rpmpmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0CutBox6 bittt_node_rpmpmpStage0CutData7 = some bittt_node_rpmpmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmpStage0CutData8 : List Cut := (bittt_node_rpmpmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmpStage0CutBox8 : Box := [((mkRat (178611) 250000), (mkRat (946129) 1000000)), ((mkRat (5144) 15625), (mkRat (183121) 200000)), ((mkRat (19659) 200000), (mkRat (401263) 1000000)), ((mkRat (19659) 200000), (mkRat (130171) 1000000)), ((mkRat (179331) 1000000), (mkRat (701977) 1000000)), ((mkRat (93) 1000), (mkRat (60289) 500000)), ((mkRat (354477) 1000000), (mkRat (748953) 1000000)), ((mkRat (279) 1000), (mkRat (118379) 200000)), ((mkRat (13584) 15625), 1), ((mkRat (573897) 1000000), (mkRat (11027) 12500)), ((mkRat (858159) 1000000), (mkRat (441077) 500000)), ((mkRat (67849) 100000), 1), ((mkRat (82059) 250000), (mkRat (143269) 250000)), ((mkRat (64227) 125000), (mkRat (86747) 100000))]
theorem bittt_node_rpmpmpStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0CutBox7 bittt_node_rpmpmpStage0CutData8 = some bittt_node_rpmpmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmpStage0CutData9 : List Cut := (bittt_node_rpmpmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmpStage0CutBox9 : Box := [((mkRat (178611) 250000), (mkRat (946129) 1000000)), ((mkRat (5144) 15625), (mkRat (183121) 200000)), ((mkRat (19659) 200000), (mkRat (226497) 1000000)), ((mkRat (19659) 200000), (mkRat (130171) 1000000)), ((mkRat (179331) 1000000), (mkRat (701977) 1000000)), ((mkRat (93) 1000), (mkRat (60289) 500000)), ((mkRat (354477) 1000000), (mkRat (748953) 1000000)), ((mkRat (279) 1000), (mkRat (118379) 200000)), ((mkRat (484329) 500000), 1), ((mkRat (376979) 500000), (mkRat (11027) 12500)), ((mkRat (858159) 1000000), (mkRat (440679) 500000)), ((mkRat (21479) 31250), 1), ((mkRat (82059) 250000), (mkRat (143269) 250000)), ((mkRat (64227) 125000), (mkRat (86747) 100000))]
theorem bittt_node_rpmpmpStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0CutBox8 bittt_node_rpmpmpStage0CutData9 = some bittt_node_rpmpmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmpStage0CutData10 : List Cut := (bittt_node_rpmpmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmpStage0CutBox10 : Box := [((mkRat (178611) 250000), (mkRat (22401) 25000)), ((mkRat (5144) 15625), (mkRat (183121) 200000)), ((mkRat (19659) 200000), (mkRat (226497) 1000000)), ((mkRat (19659) 200000), (mkRat (130171) 1000000)), ((mkRat (179331) 1000000), (mkRat (701977) 1000000)), ((mkRat (93) 1000), (mkRat (60289) 500000)), ((mkRat (354477) 1000000), (mkRat (748953) 1000000)), ((mkRat (279) 1000), (mkRat (118379) 200000)), ((mkRat (484329) 500000), 1), ((mkRat (376979) 500000), (mkRat (220309) 250000)), ((mkRat (858159) 1000000), (mkRat (440679) 500000)), ((mkRat (55343) 62500), 1), ((mkRat (82059) 250000), (mkRat (143269) 250000)), ((mkRat (64227) 125000), (mkRat (86747) 100000))]
theorem bittt_node_rpmpmpStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0CutBox9 bittt_node_rpmpmpStage0CutData10 = some bittt_node_rpmpmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmpStage0CutData11 : List Cut := (bittt_node_rpmpmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmpStage0CutBox11 : Box := [((mkRat (178611) 250000), (mkRat (22401) 25000)), ((mkRat (192821) 250000), (mkRat (183121) 200000)), ((mkRat (55259) 500000), (mkRat (226497) 1000000)), ((mkRat (19659) 200000), (mkRat (54449) 500000)), ((mkRat (179331) 1000000), (mkRat (549933) 1000000)), ((mkRat (25393) 250000), (mkRat (60289) 500000)), ((mkRat (354477) 1000000), (mkRat (748953) 1000000)), ((mkRat (279) 1000), (mkRat (118379) 200000)), ((mkRat (484329) 500000), 1), ((mkRat (376979) 500000), (mkRat (220309) 250000)), ((mkRat (858159) 1000000), (mkRat (440679) 500000)), ((mkRat (55343) 62500), 1), ((mkRat (82059) 250000), (mkRat (143269) 250000)), ((mkRat (64227) 125000), (mkRat (86747) 100000))]
theorem bittt_node_rpmpmpStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0CutBox10 bittt_node_rpmpmpStage0CutData11 = some bittt_node_rpmpmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmpStage0CutData12 : List Cut := (bittt_node_rpmpmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmpStage0CutBox12 : Box := [((mkRat (178611) 250000), (mkRat (22401) 25000)), ((mkRat (192821) 250000), (mkRat (183121) 200000)), ((mkRat (55259) 500000), (mkRat (226497) 1000000)), ((mkRat (19659) 200000), (mkRat (54449) 500000)), ((mkRat (179331) 1000000), (mkRat (549933) 1000000)), ((mkRat (25393) 250000), (mkRat (113737) 1000000)), ((mkRat (354477) 1000000), (mkRat (748953) 1000000)), ((mkRat (351337) 1000000), (mkRat (588721) 1000000)), ((mkRat (484329) 500000), 1), ((mkRat (376979) 500000), (mkRat (220309) 250000)), ((mkRat (174151) 200000), (mkRat (440679) 500000)), ((mkRat (55343) 62500), 1), ((mkRat (82059) 250000), (mkRat (143269) 250000)), ((mkRat (64227) 125000), (mkRat (86747) 100000))]
theorem bittt_node_rpmpmpStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0CutBox11 bittt_node_rpmpmpStage0CutData12 = some bittt_node_rpmpmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmpStage0CutData13 : List Cut := (bittt_node_rpmpmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmpStage0CutBox13 : Box := [((mkRat (178611) 250000), (mkRat (219409) 250000)), ((mkRat (192821) 250000), (mkRat (183121) 200000)), ((mkRat (55259) 500000), (mkRat (226497) 1000000)), ((mkRat (19659) 200000), (mkRat (54449) 500000)), ((mkRat (219127) 1000000), (mkRat (549933) 1000000)), ((mkRat (25393) 250000), (mkRat (113737) 1000000)), ((mkRat (354477) 1000000), (mkRat (748953) 1000000)), ((mkRat (351337) 1000000), (mkRat (588721) 1000000)), ((mkRat (484329) 500000), 1), ((mkRat (376979) 500000), (mkRat (220309) 250000)), ((mkRat (174151) 200000), (mkRat (440679) 500000)), ((mkRat (55343) 62500), 1), ((mkRat (337201) 1000000), (mkRat (143269) 250000)), ((mkRat (667567) 1000000), (mkRat (216349) 250000))]
theorem bittt_node_rpmpmpStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0CutBox12 bittt_node_rpmpmpStage0CutData13 = some bittt_node_rpmpmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmpStage0CutData14 : List Cut := (bittt_node_rpmpmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmpStage0CutBox14 : Box := [((mkRat (178611) 250000), (mkRat (219409) 250000)), ((mkRat (192821) 250000), (mkRat (183121) 200000)), ((mkRat (55259) 500000), (mkRat (226497) 1000000)), ((mkRat (19659) 200000), (mkRat (54449) 500000)), ((mkRat (219127) 1000000), (mkRat (549933) 1000000)), ((mkRat (25393) 250000), (mkRat (113737) 1000000)), ((mkRat (94873) 250000), (mkRat (79657) 125000)), ((mkRat (351337) 1000000), (mkRat (588721) 1000000)), ((mkRat (484329) 500000), 1), ((mkRat (376979) 500000), (mkRat (220309) 250000)), ((mkRat (174151) 200000), (mkRat (440679) 500000)), ((mkRat (55343) 62500), 1), ((mkRat (42643) 125000), (mkRat (554891) 1000000)), ((mkRat (667567) 1000000), (mkRat (216349) 250000))]
theorem bittt_node_rpmpmpStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0CutBox13 bittt_node_rpmpmpStage0CutData14 = some bittt_node_rpmpmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmpStage0CutData15 : List Cut := (bittt_node_rpmpmpStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmpStage0CutBox15 : Box := [((mkRat (85401) 100000), (mkRat (219409) 250000)), ((mkRat (192821) 250000), (mkRat (219409) 250000)), ((mkRat (55259) 500000), (mkRat (226497) 1000000)), ((mkRat (52983) 500000), (mkRat (54449) 500000)), ((mkRat (219127) 1000000), (mkRat (549933) 1000000)), ((mkRat (25393) 250000), (mkRat (113737) 1000000)), ((mkRat (94873) 250000), (mkRat (79657) 125000)), ((mkRat (351337) 1000000), (mkRat (588721) 1000000)), ((mkRat (484329) 500000), 1), ((mkRat (376979) 500000), (mkRat (220309) 250000)), ((mkRat (174151) 200000), (mkRat (440679) 500000)), ((mkRat (55343) 62500), 1), ((mkRat (42643) 125000), (mkRat (482447) 1000000)), ((mkRat (667567) 1000000), (mkRat (216349) 250000))]
theorem bittt_node_rpmpmpStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0CutBox14 bittt_node_rpmpmpStage0CutData15 = some bittt_node_rpmpmpStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpmpStage0CutData16 : List Cut := (bittt_node_rpmpmpStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmpStage0CutBox16 : Box := [((mkRat (85401) 100000), (mkRat (219409) 250000)), ((mkRat (192821) 250000), (mkRat (219409) 250000)), ((mkRat (55259) 500000), (mkRat (161673) 1000000)), ((mkRat (52983) 500000), (mkRat (54449) 500000)), ((mkRat (219127) 1000000), (mkRat (549933) 1000000)), ((mkRat (25393) 250000), (mkRat (113737) 1000000)), ((mkRat (94873) 250000), (mkRat (79657) 125000)), ((mkRat (351337) 1000000), (mkRat (588721) 1000000)), ((mkRat (247867) 250000), 1), ((mkRat (830081) 1000000), (mkRat (879747) 1000000)), ((mkRat (174151) 200000), (mkRat (439667) 500000)), ((mkRat (55343) 62500), 1), ((mkRat (42643) 125000), (mkRat (482447) 1000000)), ((mkRat (667567) 1000000), (mkRat (216349) 250000))]
theorem bittt_node_rpmpmpStage0Cut16_checked : fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0CutBox15 bittt_node_rpmpmpStage0CutData16 = some bittt_node_rpmpmpStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmpmpStage0CutData17 : List Cut := (bittt_node_rpmpmpStage0.coordinate.updates.drop 80).take 5
def bittt_node_rpmpmpStage0CutBox17 : Box := [((mkRat (85401) 100000), (mkRat (219409) 250000)), ((mkRat (32707) 40000), (mkRat (219409) 250000)), ((mkRat (120093) 1000000), (mkRat (161673) 1000000)), ((mkRat (52983) 500000), (mkRat (54449) 500000)), ((mkRat (219127) 1000000), (mkRat (97121) 250000)), ((mkRat (52983) 500000), (mkRat (113737) 1000000)), ((mkRat (94873) 250000), (mkRat (79657) 125000)), ((mkRat (351337) 1000000), (mkRat (588721) 1000000)), ((mkRat (247867) 250000), 1), ((mkRat (830081) 1000000), (mkRat (879747) 1000000)), ((mkRat (174151) 200000), (mkRat (439667) 500000)), ((mkRat (956623) 1000000), 1), ((mkRat (42643) 125000), (mkRat (482447) 1000000)), ((mkRat (667567) 1000000), (mkRat (216349) 250000))]
theorem bittt_node_rpmpmpStage0Cut17_checked : fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0CutBox16 bittt_node_rpmpmpStage0CutData17 = some bittt_node_rpmpmpStage0CutBox17 := by
  decide +kernel

theorem bittt_node_rpmpmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0.coordinate.updates = some bittt_node_rpmpmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmpStage0CutData1 ++ (bittt_node_rpmpmpStage0CutData2 ++ (bittt_node_rpmpmpStage0CutData3 ++ (bittt_node_rpmpmpStage0CutData4 ++ (bittt_node_rpmpmpStage0CutData5 ++ (bittt_node_rpmpmpStage0CutData6 ++ (bittt_node_rpmpmpStage0CutData7 ++ (bittt_node_rpmpmpStage0CutData8 ++ (bittt_node_rpmpmpStage0CutData9 ++ (bittt_node_rpmpmpStage0CutData10 ++ (bittt_node_rpmpmpStage0CutData11 ++ (bittt_node_rpmpmpStage0CutData12 ++ (bittt_node_rpmpmpStage0CutData13 ++ (bittt_node_rpmpmpStage0CutData14 ++ (bittt_node_rpmpmpStage0CutData15 ++ (bittt_node_rpmpmpStage0CutData16 ++ (bittt_node_rpmpmpStage0CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmpStage0CutBox17 = bittt_node_rpmpmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0Input updates = some bittt_node_rpmpmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmpStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpmpStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmpmpStage0Cut16_checked (bittt_node_rpmpmpStage0Cut17_checked))))))))))))))))))

theorem bittt_node_rpmpmpStage0Coordinate_checked :
    bittt_node_rpmpmpStage0.coordinate.check .bittt bittt_node_rpmpmpStage0Input bittt_node_rpmpmpStage0Facts5 bittt_node_rpmpmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmpStage0Factors_checked bittt_node_rpmpmpStage0Cuts_checked

theorem bittt_node_rpmpmpStage0_checked : bittt_node_rpmpmpStage0.check .bittt bittt_node_rpmpmpStage0Input (Bracket.fact (9, 5, 6) true :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmpStage0Signs_checked bittt_node_rpmpmpStage0Area_checked (bittt_node_rpmpmpStage0Records_eq ▸ bittt_node_rpmpmpStage0Coordinate_checked)

theorem bittt_node_rpmpmpEnd_checked : bittt_node_rpmpmpEnd.check .bittt [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))] (Bracket.fact (9, 5, 6) true :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rpmpmpStage0_checked
  decide +kernel

def bittt_node_rpmpmp : Branch :=
  .coordinateEnd bittt_node_rpmpmpEnd

theorem bittt_node_rpmpmp_checked : bittt_node_rpmpmp.check .bittt [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))] (Bracket.fact (9, 5, 6) true :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true := by
  change bittt_node_rpmpmpEnd.check .bittt [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))] (Bracket.fact (9, 5, 6) true :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true
  rw [bittt_node_rpmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
