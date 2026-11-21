module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppmmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppmmpmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (21499) 250000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 2, 5), [], 4, ((2, 4, 5), true)⟩ 8 4 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 4, 5), [], 0, ((0, 3, 5), true)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 8), [], 0, ((0, 3, 6), true)⟩ 0 2 true,
    .support ⟨(4, 5, 7), [], 0, ((0, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 0, ((0, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 1, true⟩,
    .plucker ⟨5, 0, 6, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 0, 5, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false),
    .capacity ⟨(0, 5, 8), [6], 9, ((0, 8, 9), false)⟩ false ((mkRat (661962457) 1000000000))],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (307607) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (5, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (805351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 5, 8) false .box, ((mkRat (661962457) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (839514031551) 1000000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (440854711739) 500000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (21367) 31250))),
    (.cap (1, 4, 9) false .box, ((mkRat (305130136261) 500000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (655136549) 1000000000))),
    (.cap (1, 8, 9) false .box, ((mkRat (76060518713) 125000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (51141158089) 62500000000))),
    (.cap (5, 8, 9) false .box, ((mkRat (630031424701) 1000000000000)))], #[⟨.relation (.fan (0, 1, 4) 5), [46, 18, 10], ⟨areaIndex (0, 1, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [64, 32, 42], ⟨areaIndex (3, 5, 9), false, ((mkRat (446259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [7, 3, 10, 0, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (64477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 10, 1, 46], ⟨areaIndex (0, 3, 5), true, ((mkRat (66191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 24, 6, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [26, 9, 32, 8, 63], ⟨areaIndex (0, 3, 9), true, ((mkRat (7257) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [26, 27, 22, 32, 63], ⟨areaIndex (3, 5, 9), true, ((mkRat (126423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 2, 19, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (94293) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [27, 3, 16, 12, 50], ⟨areaIndex (1, 5, 8), true, ((mkRat (112359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [27, 40, 72, 39, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (7569) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 5, 9⟩), [32, 74, 17, 42, 64], ⟨areaIndex (1, 8, 9), true, ((mkRat (1079) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 7⟩), [30, 39, 28, 41, 64], ⟨areaIndex (6, 7, 8), true, ((mkRat (1057) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 8⟩), [26, 42, 32, 34, 67], ⟨areaIndex (4, 8, 9), true, ((mkRat (58143) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 18, 70, 3, 8, 15, 48], ⟨areaIndex (1, 3, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [2, 32, 19, 71, 5, 26, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (25177) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 68, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (157477) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [79, 69, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (28503) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 8)), [19, 46, 5], ⟨areaIndex (0, 4, 8), true, ((mkRat (192289) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [24, 8, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [32, 71, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (16557) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 75, 33], ⟨areaIndex (3, 4, 5), true, ((mkRat (9597) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 32, 78], ⟨areaIndex (3, 4, 8), true, ((mkRat (151143) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [38, 39, 77], ⟨areaIndex (5, 7, 8), true, ((mkRat (2917) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [45, 79, 69, 3, 83, 19, 87], ⟨areaIndex (4, 5, 8), true, ((mkRat (141121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [46, 18, 10, 3, 81, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (137263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [46, 18, 10, 3, 82, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (299069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, true⟩, [46, 18, 10, 3, 45, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (766901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 1, 3, false⟩, [46, 18, 10, 3, 45, 73], ⟨areaIndex (1, 3, 5), false, ((mkRat (61777) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 1, 8, false⟩, [46, 18, 10, 3, 47, 19], ⟨areaIndex (1, 5, 8), false, ((mkRat (7077) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 4, 9, false⟩, [46, 18, 10, 3, 55, 60], ⟨areaIndex (4, 5, 9), false, ((mkRat (599779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 7, 8, true⟩, [47, 74, 12, 3, 57, 61], ⟨areaIndex (5, 7, 8), false, ((mkRat (86587) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 5, true⟩, [52, 32, 14, 71, 3, 93, 94], ⟨areaIndex (1, 5, 9), false, ((mkRat (107817) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 6, 1, 4, true⟩, [56, 39, 13, 11, 2, 18, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (119131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [58, 32, 76, 80, 2, 49, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (833757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 8, false⟩, [58, 32, 76, 80, 5, 52], ⟨areaIndex (0, 8, 9), false, ((mkRat (650541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [63, 78, 32, 26, 8, 85], ⟨areaIndex (0, 3, 9), true, ((mkRat (30383) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [63, 78, 32, 26, 86, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (65037) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 8, false⟩, [63, 78, 32, 26, 64, 89], ⟨areaIndex (5, 8, 9), false, ((mkRat (73411) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, true⟩, [64, 42, 32, 102, 92, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (612221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [64, 42, 32, 102, 87, 89], ⟨areaIndex (4, 8, 9), true, ((mkRat (119109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [95, 40, 36, 33, 37, 88, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (123809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [96, 106, 39, 38, 64, 30], ⟨areaIndex (3, 6, 8), false, ((mkRat (586057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 3, 5, true⟩, [103, 43, 40, 39, 27, 102], ⟨areaIndex (3, 5, 6), true, ((mkRat (2039) 15625))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 3, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (277) 500), (mkRat (66) 125)), ⟨.seed (.cost (0, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 1, 3) false), ((mkRat (307607) 1000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 7) true .box), ((mkRat (19729) 25000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (176582786893) 226750000000))⟩⟩) ⟨areaIndex (3, 4, 7), areaIndex (1, 4, 7), areaIndex (1, 3, 7), (mkRat (480249) 250000)⟩, [24, 59], ⟨areaIndex (1, 3, 7), true, ((mkRat (89847) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 90, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (323263) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [79, 91, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (490353) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [32, 101, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (67583) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 108, 33], ⟨areaIndex (3, 4, 5), true, ((mkRat (19781) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 32, 105], ⟨areaIndex (3, 4, 8), true, ((mkRat (305109) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [38, 39, 106], ⟨areaIndex (5, 7, 8), true, ((mkRat (309809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 110, 45], ⟨areaIndex (0, 2, 4), true, ((mkRat (296859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [116, 3, 10, 110, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (14331) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 10, 111, 46], ⟨areaIndex (0, 3, 5), true, ((mkRat (306997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [21, 8, 26, 6, 104], ⟨areaIndex (2, 3, 4), true, ((mkRat (141433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [26, 112, 32, 8, 63], ⟨areaIndex (0, 3, 9), true, ((mkRat (30559) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [26, 27, 113, 32, 63], ⟨areaIndex (3, 5, 9), true, ((mkRat (26259) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [114, 2, 19, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (49351) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [27, 40, 121, 39, 103], ⟨areaIndex (3, 5, 6), true, ((mkRat (130689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [114, 42, 32, 89, 64], ⟨areaIndex (4, 8, 9), true, ((mkRat (120071) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 18, 119, 3, 8, 15, 48], ⟨areaIndex (1, 3, 5), true, ((mkRat (99741) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [2, 32, 19, 120, 5, 26, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (126747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 117, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (32931) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [125, 118, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (249869) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [27, 118, 56], ⟨areaIndex (0, 3, 8), true, ((mkRat (169517) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 123, 33], ⟨areaIndex (3, 4, 5), true, ((mkRat (316689) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 32, 124], ⟨areaIndex (3, 4, 8), true, ((mkRat (306071) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (9, 8, 4, 1, 5) true)) ⟨areaIndex (5, 8, 9), areaIndex (1, 5, 9), areaIndex (1, 8, 9), (mkRat (1023) 1000)⟩, [42, 97], ⟨areaIndex (1, 8, 9), true, ((mkRat (161381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [45, 125, 118, 3, 83, 19, 131], ⟨areaIndex (4, 5, 8), true, ((mkRat (141897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 8, 9, false⟩, [45, 125, 118, 3, 100, 62, 32], ⟨areaIndex (5, 8, 9), false, ((mkRat (568481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [46, 18, 10, 3, 127, 116], ⟨areaIndex (0, 2, 5), true, ((mkRat (36177) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [46, 18, 10, 3, 128, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (154583) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 1, 3, false⟩, [46, 18, 10, 3, 45, 122], ⟨areaIndex (1, 3, 5), false, ((mkRat (246089) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [46, 18, 10, 3, 84, 109, 24], ⟨areaIndex (3, 5, 7), true, ((mkRat (188993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 4, 9, false⟩, [46, 18, 10, 3, 99, 60], ⟨areaIndex (4, 5, 9), false, ((mkRat (23577) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 5, true⟩, [52, 32, 14, 120, 3, 137, 94], ⟨areaIndex (1, 5, 9), false, ((mkRat (214711) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [58, 32, 132, 126, 2, 49, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (208399) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [63, 124, 32, 26, 8, 129], ⟨areaIndex (0, 3, 9), true, ((mkRat (152941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [63, 124, 32, 26, 130, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (3283) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 3, true⟩, [64, 42, 32, 143, 125, 58], ⟨areaIndex (1, 3, 9), false, ((mkRat (469527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [64, 42, 32, 143, 131, 133], ⟨areaIndex (4, 8, 9), true, ((mkRat (120487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [107, 43, 32, 29, 52, 13], ⟨areaIndex (0, 8, 9), false, ((mkRat (128487) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [139, 40, 36, 33, 37, 115, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (15901) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 3, 5, true⟩, [134, 43, 40, 39, 27, 143], ⟨areaIndex (3, 5, 6), true, ((mkRat (135017) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 135, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (82677) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [125, 136, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (501907) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 148, 33], ⟨areaIndex (3, 4, 5), true, ((mkRat (321017) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 32, 145], ⟨areaIndex (3, 4, 8), true, ((mkRat (306487) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [38, 39, 147], ⟨areaIndex (5, 7, 8), true, ((mkRat (39151) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 149, 45], ⟨areaIndex (0, 2, 4), true, ((mkRat (303099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [154, 3, 10, 149, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (146473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 10, 150, 46], ⟨areaIndex (0, 3, 5), true, ((mkRat (309667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [26, 27, 151, 32, 63], ⟨areaIndex (3, 5, 9), true, ((mkRat (65941) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [152, 2, 19, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (19787) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [27, 3, 125, 12, 92], ⟨areaIndex (1, 5, 8), true, ((mkRat (24089) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [27, 40, 157, 39, 134], ⟨areaIndex (3, 5, 6), true, ((mkRat (135109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 5, 6⟩), [159, 13, 5, 39, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (57211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [152, 42, 32, 133, 64], ⟨areaIndex (4, 8, 9), true, ((mkRat (120629) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [2, 32, 19, 142, 5, 26, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (126763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 155, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (332473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [125, 156, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (62801) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [27, 156, 56], ⟨areaIndex (0, 3, 8), true, ((mkRat (42713) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 160, 33], ⟨areaIndex (3, 4, 5), true, ((mkRat (321109) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 32, 162], ⟨areaIndex (3, 4, 8), true, ((mkRat (306629) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (9, 8, 4, 1, 5) true)) ⟨areaIndex (5, 8, 9), areaIndex (1, 5, 9), areaIndex (1, 8, 9), (mkRat (1023) 1000)⟩, [42, 140], ⟨areaIndex (1, 8, 9), true, ((mkRat (40471) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [45, 125, 156, 3, 83, 19, 168], ⟨areaIndex (4, 5, 8), true, ((mkRat (141949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 8, 9, false⟩, [45, 125, 156, 3, 146, 62, 32], ⟨areaIndex (5, 8, 9), false, ((mkRat (563527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [46, 18, 10, 3, 164, 154], ⟨areaIndex (0, 2, 5), true, ((mkRat (146881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [46, 18, 10, 3, 165, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (309783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 1, 3, false⟩, [46, 18, 10, 3, 45, 158], ⟨areaIndex (1, 3, 5), false, ((mkRat (49207) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 4, 9, false⟩, [46, 18, 10, 3, 141, 60], ⟨areaIndex (4, 5, 9), false, ((mkRat (294669) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 5, true⟩, [52, 32, 14, 142, 3, 174, 94], ⟨areaIndex (1, 5, 9), false, ((mkRat (85867) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [58, 32, 169, 163, 2, 49, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (833593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [63, 162, 32, 26, 8, 166], ⟨areaIndex (0, 3, 9), true, ((mkRat (153287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [63, 162, 32, 26, 167, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (65947) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [64, 42, 32, 179, 168, 170], ⟨areaIndex (4, 8, 9), true, ((mkRat (30171) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [175, 40, 36, 33, 37, 153, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (127749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 3, 5, true⟩, [171, 43, 40, 39, 27, 179], ⟨areaIndex (3, 5, 6), true, ((mkRat (68149) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 172, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (332881) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [125, 173, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (125631) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 182, 33], ⟨areaIndex (3, 4, 5), true, ((mkRat (161149) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 32, 180], ⟨areaIndex (3, 4, 8), true, ((mkRat (76671) 250000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [38, 39, 181], ⟨areaIndex (5, 7, 8), true, ((mkRat (313749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 183, 45], ⟨areaIndex (0, 2, 4), true, ((mkRat (7623) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [188, 3, 10, 183, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (36849) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 10, 184, 46], ⟨areaIndex (0, 3, 5), true, ((mkRat (309809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [26, 27, 185, 32, 63], ⟨areaIndex (3, 5, 9), true, ((mkRat (8253) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [186, 2, 19, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (12371) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [27, 40, 191, 39, 171], ⟨areaIndex (3, 5, 6), true, ((mkRat (34081) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [186, 42, 32, 170, 64], ⟨areaIndex (4, 8, 9), true, ((mkRat (60351) 500000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [2, 32, 19, 178, 5, 26, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (63401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 189, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (83349) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [125, 190, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (10051) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [27, 190, 56], ⟨areaIndex (0, 3, 8), true, ((mkRat (170923) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 193, 33], ⟨areaIndex (3, 4, 5), true, ((mkRat (80581) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 32, 194], ⟨areaIndex (3, 4, 8), true, ((mkRat (153351) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (9, 8, 4, 1, 5) true)) ⟨areaIndex (5, 8, 9), areaIndex (1, 5, 9), areaIndex (1, 8, 9), (mkRat (1023) 1000)⟩, [42, 176], ⟨areaIndex (1, 8, 9), true, ((mkRat (40477) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [45, 125, 190, 3, 83, 19, 200], ⟨areaIndex (4, 5, 8), true, ((mkRat (35489) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 8, 9, false⟩, [45, 125, 190, 3, 146, 62, 32], ⟨areaIndex (5, 8, 9), false, ((mkRat (281761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [46, 18, 10, 3, 196, 188], ⟨areaIndex (0, 2, 5), true, ((mkRat (29503) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [46, 18, 10, 3, 197, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (61963) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 1, 3, false⟩, [46, 18, 10, 3, 45, 192], ⟨areaIndex (1, 3, 5), false, ((mkRat (98411) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 4, 9, false⟩, [46, 18, 10, 3, 177, 60], ⟨areaIndex (4, 5, 9), false, ((mkRat (589337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 5, true⟩, [52, 32, 14, 178, 3, 206, 94], ⟨areaIndex (1, 5, 9), false, ((mkRat (42931) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [58, 32, 201, 195, 2, 49, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (166717) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [63, 194, 32, 26, 8, 198], ⟨areaIndex (0, 3, 9), true, ((mkRat (76653) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [63, 194, 32, 26, 199, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (33013) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [64, 42, 32, 211, 200, 202], ⟨areaIndex (4, 8, 9), true, ((mkRat (120709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [207, 40, 36, 33, 37, 187, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (25567) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 3, 5, true⟩, [203, 43, 40, 39, 27, 211], ⟨areaIndex (3, 5, 6), true, ((mkRat (68163) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 204, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (66703) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [125, 205, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (125639) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 32, 212], ⟨areaIndex (3, 4, 8), true, ((mkRat (306709) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [38, 39, 213], ⟨areaIndex (5, 7, 8), true, ((mkRat (62767) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 215, 45], ⟨areaIndex (0, 2, 4), true, ((mkRat (305451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [219, 3, 10, 215, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (29533) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 10, 216, 46], ⟨areaIndex (0, 3, 5), true, ((mkRat (309817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [217, 42, 32, 202, 64], ⟨areaIndex (4, 8, 9), true, ((mkRat (15089) 125000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [2, 32, 19, 210, 5, 26, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (25361) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 220, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (66733) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [125, 221, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (251279) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [27, 221, 56], ⟨areaIndex (0, 3, 8), true, ((mkRat (170927) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 32, 222], ⟨areaIndex (3, 4, 8), true, ((mkRat (38339) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (9, 8, 4, 1, 5) true)) ⟨areaIndex (5, 8, 9), areaIndex (1, 5, 9), areaIndex (1, 8, 9), (mkRat (1023) 1000)⟩, [42, 208], ⟨areaIndex (1, 8, 9), true, ((mkRat (32383) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [45, 125, 221, 3, 83, 19, 227], ⟨areaIndex (4, 5, 8), true, ((mkRat (141957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [46, 18, 10, 3, 224, 219], ⟨areaIndex (0, 2, 5), true, ((mkRat (1477) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 4, 9, false⟩, [46, 18, 10, 3, 209, 60], ⟨areaIndex (4, 5, 9), false, ((mkRat (147333) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [58, 32, 228, 223, 45, 47], ⟨areaIndex (0, 1, 9), false, ((mkRat (35103) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [63, 222, 32, 26, 8, 226], ⟨areaIndex (0, 3, 9), true, ((mkRat (153307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [64, 42, 32, 211, 227, 229], ⟨areaIndex (4, 8, 9), true, ((mkRat (120713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [231, 40, 36, 33, 24, 138, 31], ⟨areaIndex (3, 6, 7), true, ((mkRat (11) 80))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [231, 40, 36, 33, 37, 218, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (127849) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 230, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (3337) 10000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 32, 234], ⟨areaIndex (3, 4, 8), true, ((mkRat (306713) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [38, 39, 236], ⟨areaIndex (5, 7, 8), true, ((mkRat (313849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 237, 45], ⟨areaIndex (0, 2, 4), true, ((mkRat (152803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [240, 3, 10, 237, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (4617) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [238, 2, 19, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (98973) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 241, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (20859) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [46, 18, 10, 3, 243, 240], ⟨areaIndex (0, 2, 5), true, ((mkRat (73877) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [64, 42, 32, 211, 242, 18, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (128783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [231, 40, 36, 33, 37, 239, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (127851) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 244, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (166877) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [38, 39, 246], ⟨areaIndex (5, 7, 8), true, ((mkRat (313851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 247, 45], ⟨areaIndex (0, 2, 4), true, ((mkRat (305651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [249, 3, 10, 247, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (147767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 250, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (333767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [46, 18, 10, 3, 251, 249], ⟨areaIndex (0, 2, 5), true, ((mkRat (14777) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 252, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (33377) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 253, 45], ⟨areaIndex (0, 2, 4), true, ((mkRat (61133) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [254, 3, 10, 253, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (73887) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 255, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (166887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [46, 18, 10, 3, 256, 254], ⟨areaIndex (0, 2, 5), true, ((mkRat (5911) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 257, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (13351) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 258, 45], ⟨areaIndex (0, 2, 4), true, ((mkRat (305669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [259, 3, 10, 258, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (2309) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 260, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (20861) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 261, 45], ⟨areaIndex (0, 2, 4), true, ((mkRat (30567) 100000))⟩⟩]⟩,
   ⟨[⟨.endpoint 262 (0, 2, 4) true, [((mkRat (-30567) 100000), []), (1, [1])]⟩,
    ⟨.endpoint 261 (0, 1, 2) false, [((mkRat (-20861) 62500), []), (1, [0, 1])]⟩,
    ⟨.endpoint 225 (0, 1, 3) false, [((mkRat (-251279) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 83 (0, 4, 8) false, [((mkRat (-192289) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 5 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 30 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 24 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 238 (3, 4, 8) false, [((mkRat (-1306713) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 37 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 66 (0, 1, 5) false, [((mkRat (108211) 500000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 260 (0, 2, 5) true, [((mkRat (-2309) 15625), []), (1, [1, 5])]⟩,
    ⟨.endpoint 248 (5, 7, 8) true, [((mkRat (-313851) 1000000), []), (1, [4, 9]), (-1, [4, 11]), (-1, [5, 8]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 18 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 235 (3, 6, 7) false, [((mkRat (-11) 80), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 35 (4, 6, 8) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 31 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 234 (4, 8, 9) false, [((mkRat (-120713) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 26 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 32 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 214 (3, 5, 6) false, [((mkRat (-68163) 500000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 38 (5, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 9]), (1, [5, 6]), (-1, [5, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 40 (5, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 13]), (1, [5, 6]), (-1, [5, 12]), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 10 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 13 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 28 (3, 6, 8) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 27 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 34 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 161 (1, 6, 8) true, [((mkRat (-57211) 500000), []), (-1, [0, 6]), (1, [0, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 42 (5, 8, 9) false, [((mkRat (-279) 1000), []), (-1, [4, 11]), (1, [4, 13]), (1, [5, 10]), (-1, [5, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.relation (.quad (0, 8, 4, 1) [5, 6] false), [((mkRat (-93) 125), []), (1, [0, 3]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.pentagon ⟨⟨(3, 9, 4, 1, 0), true, ((mkRat (3049) 10000), (mkRat (897) 2500), (mkRat (2641) 5000)), ⟨.record 26, (mkRat (93) 1000)⟩, ⟨.record 245, (mkRat (128783) 1000000)⟩, ⟨.record 2, (mkRat (279) 1000)⟩, ⟨.record 233, (mkRat (153307) 1000000)⟩, ⟨.record 144, (mkRat (469527) 1000000)⟩, ⟨.record 225, (mkRat (251279) 500000)⟩, ⟨.record 232, (mkRat (35103) 40000)⟩⟩, true, ⟨.record 104, (mkRat (612221) 1000000)⟩⟩, [((mkRat (-80840461) 100000000), [0]), ((mkRat (142062561) 100000000), [0, 12])]⟩,
    ⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 20 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 19 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 15 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 98 (1, 4, 6) false, [((mkRat (-119131) 1000000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 4 (0, 1, 6) false, [((mkRat (-279) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 39 (5, 6, 8) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 6, 4, 1) [5] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.relation (.quad (3, 7, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    ⟨.relation (.quad (3, 7, 8, 6) [9] false), [((mkRat (-449) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (30567) 100000))⟩,
    ⟨1, 0, true, ((mkRat (20861) 62500))⟩,
    ⟨1, 1, true, ((mkRat (20861) 62500))⟩,
    ⟨2, 0, true, ((mkRat (251279) 500000))⟩,
    ⟨3, 10, true, ((mkRat (27543) 62500))⟩,
    ⟨4, 0, true, ((mkRat (78671) 100000))⟩,
    ⟨4, 10, true, ((mkRat (347) 500))⟩,
    ⟨5, 3, true, ((mkRat (279) 1000))⟩,
    ⟨6, 8, true, ((mkRat (177263) 250000))⟩,
    ⟨7, 9, true, ((mkRat (239981) 500000))⟩,
    ⟨8, 11, true, ((mkRat (333323) 500000))⟩,
    ⟨9, 9, false, ((mkRat (845811) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (137549) 500000))⟩,
    ⟨11, 5, true, ((mkRat (2309) 15625))⟩,
    ⟨12, 11, true, ((mkRat (356961) 500000))⟩,
    ⟨13, 5, false, ((mkRat (768899) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (102169) 125000))⟩,
    ⟨15, 7, false, ((mkRat (439871) 500000))⟩,
    ⟨16, 12, false, ((mkRat (54779) 62500))⟩,
    ⟨17, 13, false, ((mkRat (12523) 15625))⟩,
    ⟨18, 12, true, ((mkRat (539351) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (23587) 62500))⟩,
    ⟨19, 12, false, ((mkRat (430257) 500000))⟩,
    ⟨20, 7, true, ((mkRat (127167) 500000))⟩,
    ⟨21, 7, true, ((mkRat (277857) 1000000))⟩,
    ⟨22, 7, true, ((mkRat (308167) 1000000))⟩,
    ⟨23, 4, false, ((mkRat (108211) 500000))⟩,
    ⟨23, 5, true, ((mkRat (231101) 500000))⟩,
    ⟨24, 7, true, ((mkRat (20701) 62500))⟩,
    ⟨25, 6, false, ((mkRat (330721) 500000))⟩,
    ⟨26, 2, false, ((mkRat (25111) 125000))⟩,
    ⟨26, 4, false, ((mkRat (18687) 100000))⟩,
    ⟨26, 11, true, ((mkRat (90613) 100000))⟩,
    ⟨27, 12, true, ((mkRat (281493) 500000))⟩,
    ⟨28, 7, false, ((mkRat (870293) 1000000))⟩,
    ⟨29, 13, false, ((mkRat (684777) 1000000))⟩,
    ⟨30, 10, true, ((mkRat (44139) 62500))⟩,
    ⟨31, 5, false, ((mkRat (711911) 1000000))⟩,
    ⟨32, 5, false, ((mkRat (140419) 200000))⟩,
    ⟨33, 8, true, ((mkRat (99259) 125000))⟩,
    ⟨34, 12, true, ((mkRat (71131) 125000))⟩,
    ⟨35, 1, true, ((mkRat (14467) 31250))⟩,
    ⟨36, 1, false, ((mkRat (459971) 500000))⟩,
    ⟨6, 8, true, ((mkRat (842389) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (54779) 62500))⟩,
    ⟨9, 9, false, ((mkRat (844343) 1000000))⟩,
    ⟨37, 0, false, ((mkRat (888177) 1000000))⟩,
    ⟨38, 4, true, ((mkRat (26177) 250000))⟩,
    ⟨39, 5, false, ((mkRat (85749) 125000))⟩,
    ⟨12, 9, false, ((mkRat (74089) 100000))⟩,
    ⟨40, 7, false, ((mkRat (865377) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (844343) 1000000))⟩,
    ⟨41, 6, true, ((mkRat (157063) 500000))⟩,
    ⟨16, 12, false, ((mkRat (428229) 500000))⟩,
    ⟨18, 12, true, ((mkRat (126423) 200000))⟩,
    ⟨18, 13, true, ((mkRat (402559) 1000000))⟩,
    ⟨19, 12, false, ((mkRat (427651) 500000))⟩,
    ⟨20, 7, true, ((mkRat (96221) 250000))⟩,
    ⟨42, 7, false, ((mkRat (411007) 500000))⟩,
    ⟨21, 7, true, ((mkRat (71279) 125000))⟩,
    ⟨23, 3, true, ((mkRat (288207) 1000000))⟩,
    ⟨23, 4, false, ((mkRat (91529) 500000))⟩,
    ⟨23, 5, true, ((mkRat (15353) 31250))⟩,
    ⟨25, 6, false, ((mkRat (627393) 1000000))⟩,
    ⟨26, 2, false, ((mkRat (182181) 1000000))⟩,
    ⟨26, 4, false, ((mkRat (11287) 62500))⟩,
    ⟨26, 11, true, ((mkRat (230781) 250000))⟩,
    ⟨29, 13, false, ((mkRat (82781) 125000))⟩,
    ⟨43, 1, false, ((mkRat (888177) 1000000))⟩,
    ⟨44, 6, true, ((mkRat (80263) 250000))⟩,
    ⟨30, 10, true, ((mkRat (754071) 1000000))⟩,
    ⟨31, 5, false, ((mkRat (672531) 1000000))⟩,
    ⟨32, 5, false, ((mkRat (644073) 1000000))⟩,
    ⟨45, 8, true, ((mkRat (428659) 500000))⟩,
    ⟨46, 6, false, ((mkRat (110247) 200000))⟩,
    ⟨35, 1, true, ((mkRat (510481) 1000000))⟩,
    ⟨35, 2, true, ((mkRat (26177) 250000))⟩,
    ⟨4, 0, true, ((mkRat (395909) 500000))⟩,
    ⟨4, 10, true, ((mkRat (6251) 8000))⟩,
    ⟨5, 3, true, ((mkRat (157063) 500000))⟩,
    ⟨36, 1, false, ((mkRat (88007) 100000))⟩,
    ⟨6, 8, true, ((mkRat (943689) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (530093) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (106727) 125000))⟩,
    ⟨37, 0, false, ((mkRat (34897) 40000))⟩,
    ⟨38, 4, true, ((mkRat (106599) 1000000))⟩,
    ⟨12, 9, false, ((mkRat (6997) 10000))⟩,
    ⟨40, 7, false, ((mkRat (15619) 20000))⟩,
    ⟨16, 12, false, ((mkRat (52731) 62500))⟩,
    ⟨18, 12, true, ((mkRat (676751) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (444329) 1000000))⟩,
    ⟨19, 12, false, ((mkRat (84067) 100000))⟩,
    ⟨42, 7, false, ((mkRat (46299) 62500))⟩,
    ⟨21, 7, true, ((mkRat (120941) 200000))⟩,
    ⟨23, 4, false, ((mkRat (166189) 1000000))⟩,
    ⟨23, 5, true, ((mkRat (99199) 200000))⟩,
    ⟨26, 2, false, ((mkRat (169823) 1000000))⟩,
    ⟨26, 4, false, ((mkRat (32189) 200000))⟩,
    ⟨26, 11, true, ((mkRat (945539) 1000000))⟩,
    ⟨29, 13, false, ((mkRat (630819) 1000000))⟩,
    ⟨43, 1, false, ((mkRat (34897) 40000))⟩,
    ⟨47, 3, false, ((mkRat (394607) 1000000))⟩,
    ⟨44, 6, true, ((mkRat (68671) 200000))⟩,
    ⟨32, 5, false, ((mkRat (306283) 500000))⟩,
    ⟨46, 6, false, ((mkRat (104337) 200000))⟩],
    [((mkRat (395909) 500000), (mkRat (34897) 40000)), ((mkRat (510481) 1000000), (mkRat (34897) 40000)), ((mkRat (26177) 250000), (mkRat (169823) 1000000)), ((mkRat (157063) 500000), (mkRat (394607) 1000000)), ((mkRat (106599) 1000000), (mkRat (32189) 200000)), ((mkRat (99199) 200000), (mkRat (306283) 500000)), ((mkRat (68671) 200000), (mkRat (104337) 200000)), ((mkRat (120941) 200000), (mkRat (46299) 62500)), ((mkRat (943689) 1000000), 1), ((mkRat (530093) 1000000), (mkRat (6997) 10000)), ((mkRat (6251) 8000), (mkRat (106727) 125000)), ((mkRat (945539) 1000000), 1), ((mkRat (676751) 1000000), (mkRat (84067) 100000)), ((mkRat (444329) 1000000), (mkRat (630819) 1000000))]⟩⟩

def bittt_node_rmmppmmpmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-93732567453) 200000000000)),
    .box (0, 3, 6) true ((mkRat (-103222177649) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-30156389859) 100000000000)),
    .box (0, 4, 6) false ((mkRat (-3189778007) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-427825406867) 1000000000000)),
    .box (0, 5, 7) false ((mkRat (-71090361811) 200000000000)),
    .box (0, 5, 8) false ((mkRat (-362580949) 1600000000)),
    .box (0, 5, 9) false ((mkRat (-23413794829) 100000000000)),
    .box (0, 6, 7) false ((mkRat (-41126092449) 200000000000)),
    .box (0, 6, 9) false ((mkRat (-1001823793) 12500000000)),
    .box (0, 8, 9) false ((mkRat (-20258221697) 200000000000)),
    .box (1, 2, 9) true ((mkRat (-1735462707) 8000000000)),
    .box (1, 3, 5) false ((mkRat (-1373301621) 20000000000)),
    .box (1, 3, 6) true ((mkRat (2647809029) 100000000000)),
    .box (1, 3, 9) true ((mkRat (-23695303051) 500000000000)),
    .box (1, 5, 6) true ((mkRat (-1257286747) 40000000000)),
    .box (1, 5, 7) true ((mkRat (-127034810503) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-156449536379) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-65382353147) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (88377782199) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-18531513141) 200000000000)),
    .box (1, 7, 9) false ((mkRat (68091370439) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-14364464631) 62500000000)),
    .box (2, 4, 5) true ((mkRat (-22925560307) 100000000000)),
    .box (2, 4, 9) false ((mkRat (-8317197061) 500000000000)),
    .box (2, 5, 6) false ((mkRat (-5307260989) 50000000000)),
    .box (2, 5, 7) false ((mkRat (-50019448601) 125000000000)),
    .box (2, 5, 8) false ((mkRat (-232430994717) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-49066989359) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-11450925797) 50000000000)),
    .box (2, 6, 8) false ((mkRat (-15260695627) 100000000000)),
    .box (2, 6, 9) false ((mkRat (-2722946261) 250000000000)),
    .box (2, 7, 9) true ((mkRat (9636591467) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-392898250353) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-110814740001) 200000000000)),
    .box (3, 5, 9) false ((mkRat (-87209399823) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-49242049983) 200000000000)),
    .box (3, 6, 9) false ((mkRat (53262234899) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-70725433547) 250000000000)),
    .box (4, 5, 9) true ((mkRat (-97787874659) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-13131875119) 200000000000)),
    .box (4, 6, 9) true ((mkRat (21336315089) 1000000000000)),
    .box (5, 8, 9) false ((mkRat (-3461546319) 25000000000)),
    .box (6, 7, 9) false ((mkRat (5425329431) 100000000000)),
    .box (6, 8, 9) false ((mkRat (-4417849611) 100000000000))],
   .capacity (1, 3, 7) true [6, 9] ((mkRat (37187) 62500))⟩

def bittt_node_rmmppmmpmStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmppmmpmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmppmmpmStage0SignData1 : List SignStep := (bittt_node_rmmppmmpmStage0.signs.drop 0).take 8
def bittt_node_rmmppmmpmStage0Facts1 : List SFact := bittt_node_rmmppmmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmpmStage0Facts0
theorem bittt_node_rmmppmmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts0 bittt_node_rmmppmmpmStage0SignData1 = some bittt_node_rmmppmmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0SignData2 : List SignStep := (bittt_node_rmmppmmpmStage0.signs.drop 8).take 8
def bittt_node_rmmppmmpmStage0Facts2 : List SFact := bittt_node_rmmppmmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmpmStage0Facts1
theorem bittt_node_rmmppmmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts1 bittt_node_rmmppmmpmStage0SignData2 = some bittt_node_rmmppmmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0SignData3 : List SignStep := (bittt_node_rmmppmmpmStage0.signs.drop 16).take 8
def bittt_node_rmmppmmpmStage0Facts3 : List SFact := bittt_node_rmmppmmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmpmStage0Facts2
theorem bittt_node_rmmppmmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts2 bittt_node_rmmppmmpmStage0SignData3 = some bittt_node_rmmppmmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0SignData4 : List SignStep := (bittt_node_rmmppmmpmStage0.signs.drop 24).take 8
def bittt_node_rmmppmmpmStage0Facts4 : List SFact := bittt_node_rmmppmmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmpmStage0Facts3
theorem bittt_node_rmmppmmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts3 bittt_node_rmmppmmpmStage0SignData4 = some bittt_node_rmmppmmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0SignData5 : List SignStep := (bittt_node_rmmppmmpmStage0.signs.drop 32).take 8
def bittt_node_rmmppmmpmStage0Facts5 : List SFact := bittt_node_rmmppmmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmpmStage0Facts4
theorem bittt_node_rmmppmmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts4 bittt_node_rmmppmmpmStage0SignData5 = some bittt_node_rmmppmmpmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts0 bittt_node_rmmppmmpmStage0.signs = some bittt_node_rmmppmmpmStage0Facts5 := by
  let chunks := bittt_node_rmmppmmpmStage0SignData1 ++ (bittt_node_rmmppmmpmStage0SignData2 ++ (bittt_node_rmmppmmpmStage0SignData3 ++ (bittt_node_rmmppmmpmStage0SignData4 ++ (bittt_node_rmmppmmpmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppmmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts0 steps = some bittt_node_rmmppmmpmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppmmpmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppmmpmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppmmpmStage0Signs3_checked (replaySigns_compose bittt_node_rmmppmmpmStage0Signs4_checked (bittt_node_rmmppmmpmStage0Signs5_checked)))))

theorem bittt_node_rmmppmmpmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppmmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppmmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppmmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppmmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppmmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Seeds5_checked :
    (listSlice bittt_node_rmmppmmpmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Seeds6_checked :
    (listSlice bittt_node_rmmppmmpmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Seeds7_checked :
    (listSlice bittt_node_rmmppmmpmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Seeds8_checked :
    (listSlice bittt_node_rmmppmmpmStage0.area.seeds (64,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Seeds_checked : bittt_node_rmmppmmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmpmStage0Seeds0_checked, bittt_node_rmmppmmpmStage0Seeds1_checked, bittt_node_rmmppmmpmStage0Seeds2_checked, bittt_node_rmmppmmpmStage0Seeds3_checked, bittt_node_rmmppmmpmStage0Seeds4_checked, bittt_node_rmmppmmpmStage0Seeds5_checked, bittt_node_rmmppmmpmStage0Seeds6_checked, bittt_node_rmmppmmpmStage0Seeds7_checked, bittt_node_rmmppmmpmStage0Seeds8_checked]

def bittt_node_rmmppmmpmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (307607) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨38, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨589, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (805351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨58, false, ((mkRat (661962457) 1000000000))⟩,
    ⟨78, false, ((mkRat (839514031551) 1000000000000))⟩,
    ⟨138, false, ((mkRat (440854711739) 500000000000))⟩,
    ⟨147, false, ((mkRat (21367) 31250))⟩,
    ⟨149, false, ((mkRat (305130136261) 500000000000))⟩,
    ⟨178, false, ((mkRat (655136549) 1000000000))⟩,
    ⟨189, false, ((mkRat (76060518713) 125000000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨358, false, ((mkRat (51141158089) 62500000000))⟩,
    ⟨589, false, ((mkRat (630031424701) 1000000000000))⟩,
    ⟨15, false, ((mkRat (108211) 500000))⟩,
    ⟨359, false, ((mkRat (446259) 1000000))⟩,
    ⟨25, true, ((mkRat (64477) 500000))⟩,
    ⟨35, true, ((mkRat (66191) 250000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨39, true, ((mkRat (7257) 50000))⟩,
    ⟨359, true, ((mkRat (126423) 1000000))⟩,
    ⟨134, true, ((mkRat (94293) 500000))⟩,
    ⟨158, true, ((mkRat (112359) 1000000))⟩,
    ⟨356, true, ((mkRat (7569) 62500))⟩,
    ⟨189, true, ((mkRat (1079) 10000))⟩,
    ⟨678, true, ((mkRat (1057) 10000))⟩,
    ⟨489, true, ((mkRat (58143) 500000))⟩,
    ⟨135, true, ((mkRat (24571) 250000))⟩,
    ⟨139, true, ((mkRat (25177) 200000))⟩,
    ⟨12, true, ((mkRat (157477) 500000))⟩,
    ⟨13, true, ((mkRat (28503) 62500))⟩,
    ⟨48, true, ((mkRat (192289) 500000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨38, true, ((mkRat (16557) 50000))⟩,
    ⟨345, true, ((mkRat (9597) 31250))⟩,
    ⟨348, true, ((mkRat (151143) 500000))⟩,
    ⟨578, true, ((mkRat (2917) 10000))⟩,
    ⟨458, true, ((mkRat (141121) 1000000))⟩,
    ⟨25, true, ((mkRat (137263) 1000000))⟩,
    ⟨35, true, ((mkRat (299069) 1000000))⟩,
    ⟨35, false, ((mkRat (766901) 1000000))⟩,
    ⟨135, false, ((mkRat (61777) 125000))⟩,
    ⟨158, false, ((mkRat (7077) 15625))⟩,
    ⟨459, false, ((mkRat (599779) 1000000))⟩,
    ⟨578, false, ((mkRat (86587) 125000))⟩,
    ⟨159, false, ((mkRat (107817) 250000))⟩,
    ⟨146, true, ((mkRat (119131) 1000000))⟩,
    ⟨49, false, ((mkRat (833757) 1000000))⟩,
    ⟨89, false, ((mkRat (650541) 1000000))⟩,
    ⟨39, true, ((mkRat (30383) 200000))⟩,
    ⟨359, true, ((mkRat (65037) 500000))⟩,
    ⟨589, false, ((mkRat (73411) 125000))⟩,
    ⟨39, false, ((mkRat (612221) 1000000))⟩,
    ⟨489, true, ((mkRat (119109) 1000000))⟩,
    ⟨678, true, ((mkRat (123809) 1000000))⟩,
    ⟨368, false, ((mkRat (586057) 1000000))⟩,
    ⟨356, true, ((mkRat (2039) 15625))⟩,
    ⟨137, true, ((mkRat (89847) 500000))⟩,
    ⟨12, true, ((mkRat (323263) 1000000))⟩,
    ⟨13, true, ((mkRat (490353) 1000000))⟩,
    ⟨38, true, ((mkRat (67583) 200000))⟩,
    ⟨345, true, ((mkRat (19781) 62500))⟩,
    ⟨348, true, ((mkRat (305109) 1000000))⟩,
    ⟨578, true, ((mkRat (309809) 1000000))⟩,
    ⟨24, true, ((mkRat (296859) 1000000))⟩,
    ⟨25, true, ((mkRat (14331) 100000))⟩,
    ⟨35, true, ((mkRat (306997) 1000000))⟩,
    ⟨234, true, ((mkRat (141433) 1000000))⟩,
    ⟨39, true, ((mkRat (30559) 200000))⟩,
    ⟨359, true, ((mkRat (26259) 200000))⟩,
    ⟨134, true, ((mkRat (49351) 250000))⟩,
    ⟨356, true, ((mkRat (130689) 1000000))⟩,
    ⟨489, true, ((mkRat (120071) 1000000))⟩,
    ⟨135, true, ((mkRat (99741) 1000000))⟩,
    ⟨139, true, ((mkRat (126747) 1000000))⟩,
    ⟨12, true, ((mkRat (32931) 100000))⟩,
    ⟨13, true, ((mkRat (249869) 500000))⟩,
    ⟨38, true, ((mkRat (169517) 500000))⟩,
    ⟨345, true, ((mkRat (316689) 1000000))⟩,
    ⟨348, true, ((mkRat (306071) 1000000))⟩,
    ⟨189, true, ((mkRat (161381) 1000000))⟩,
    ⟨458, true, ((mkRat (141897) 1000000))⟩,
    ⟨589, false, ((mkRat (568481) 1000000))⟩,
    ⟨25, true, ((mkRat (36177) 250000))⟩,
    ⟨35, true, ((mkRat (154583) 500000))⟩,
    ⟨135, false, ((mkRat (246089) 500000))⟩,
    ⟨357, true, ((mkRat (188993) 1000000))⟩,
    ⟨459, false, ((mkRat (23577) 40000))⟩,
    ⟨159, false, ((mkRat (214711) 500000))⟩,
    ⟨49, false, ((mkRat (208399) 250000))⟩,
    ⟨39, true, ((mkRat (152941) 1000000))⟩,
    ⟨359, true, ((mkRat (3283) 25000))⟩,
    ⟨139, false, ((mkRat (469527) 1000000))⟩,
    ⟨489, true, ((mkRat (120487) 1000000))⟩,
    ⟨89, false, ((mkRat (128487) 200000))⟩,
    ⟨678, true, ((mkRat (15901) 125000))⟩,
    ⟨356, true, ((mkRat (135017) 1000000))⟩,
    ⟨12, true, ((mkRat (82677) 250000))⟩,
    ⟨13, true, ((mkRat (501907) 1000000))⟩,
    ⟨345, true, ((mkRat (321017) 1000000))⟩,
    ⟨348, true, ((mkRat (306487) 1000000))⟩,
    ⟨578, true, ((mkRat (39151) 125000))⟩,
    ⟨24, true, ((mkRat (303099) 1000000))⟩,
    ⟨25, true, ((mkRat (146473) 1000000))⟩,
    ⟨35, true, ((mkRat (309667) 1000000))⟩,
    ⟨359, true, ((mkRat (65941) 500000))⟩,
    ⟨134, true, ((mkRat (19787) 100000))⟩,
    ⟨158, true, ((mkRat (24089) 200000))⟩,
    ⟨356, true, ((mkRat (135109) 1000000))⟩,
    ⟨168, true, ((mkRat (57211) 500000))⟩,
    ⟨489, true, ((mkRat (120629) 1000000))⟩,
    ⟨139, true, ((mkRat (126763) 1000000))⟩,
    ⟨12, true, ((mkRat (332473) 1000000))⟩,
    ⟨13, true, ((mkRat (62801) 125000))⟩,
    ⟨38, true, ((mkRat (42713) 125000))⟩,
    ⟨345, true, ((mkRat (321109) 1000000))⟩,
    ⟨348, true, ((mkRat (306629) 1000000))⟩,
    ⟨189, true, ((mkRat (40471) 250000))⟩,
    ⟨458, true, ((mkRat (141949) 1000000))⟩,
    ⟨589, false, ((mkRat (563527) 1000000))⟩,
    ⟨25, true, ((mkRat (146881) 1000000))⟩,
    ⟨35, true, ((mkRat (309783) 1000000))⟩,
    ⟨135, false, ((mkRat (49207) 100000))⟩,
    ⟨459, false, ((mkRat (294669) 500000))⟩,
    ⟨159, false, ((mkRat (85867) 200000))⟩,
    ⟨49, false, ((mkRat (833593) 1000000))⟩,
    ⟨39, true, ((mkRat (153287) 1000000))⟩,
    ⟨359, true, ((mkRat (65947) 500000))⟩,
    ⟨489, true, ((mkRat (30171) 250000))⟩,
    ⟨678, true, ((mkRat (127749) 1000000))⟩,
    ⟨356, true, ((mkRat (68149) 500000))⟩,
    ⟨12, true, ((mkRat (332881) 1000000))⟩,
    ⟨13, true, ((mkRat (125631) 250000))⟩,
    ⟨345, true, ((mkRat (161149) 500000))⟩,
    ⟨348, true, ((mkRat (76671) 250000))⟩,
    ⟨578, true, ((mkRat (313749) 1000000))⟩,
    ⟨24, true, ((mkRat (7623) 25000))⟩,
    ⟨25, true, ((mkRat (36849) 250000))⟩,
    ⟨35, true, ((mkRat (309809) 1000000))⟩,
    ⟨359, true, ((mkRat (8253) 62500))⟩,
    ⟨134, true, ((mkRat (12371) 62500))⟩,
    ⟨356, true, ((mkRat (34081) 250000))⟩,
    ⟨489, true, ((mkRat (60351) 500000))⟩,
    ⟨139, true, ((mkRat (63401) 500000))⟩,
    ⟨12, true, ((mkRat (83349) 250000))⟩,
    ⟨13, true, ((mkRat (10051) 20000))⟩,
    ⟨38, true, ((mkRat (170923) 500000))⟩,
    ⟨345, true, ((mkRat (80581) 250000))⟩,
    ⟨348, true, ((mkRat (153351) 500000))⟩,
    ⟨189, true, ((mkRat (40477) 250000))⟩,
    ⟨458, true, ((mkRat (35489) 250000))⟩,
    ⟨589, false, ((mkRat (281761) 500000))⟩,
    ⟨25, true, ((mkRat (29503) 200000))⟩,
    ⟨35, true, ((mkRat (61963) 200000))⟩,
    ⟨135, false, ((mkRat (98411) 200000))⟩,
    ⟨459, false, ((mkRat (589337) 1000000))⟩,
    ⟨159, false, ((mkRat (42931) 100000))⟩,
    ⟨49, false, ((mkRat (166717) 200000))⟩,
    ⟨39, true, ((mkRat (76653) 500000))⟩,
    ⟨359, true, ((mkRat (33013) 250000))⟩,
    ⟨489, true, ((mkRat (120709) 1000000))⟩,
    ⟨678, true, ((mkRat (25567) 200000))⟩,
    ⟨356, true, ((mkRat (68163) 500000))⟩,
    ⟨12, true, ((mkRat (66703) 200000))⟩,
    ⟨13, true, ((mkRat (125639) 250000))⟩,
    ⟨348, true, ((mkRat (306709) 1000000))⟩,
    ⟨578, true, ((mkRat (62767) 200000))⟩,
    ⟨24, true, ((mkRat (305451) 1000000))⟩,
    ⟨25, true, ((mkRat (29533) 200000))⟩,
    ⟨35, true, ((mkRat (309817) 1000000))⟩,
    ⟨489, true, ((mkRat (15089) 125000))⟩,
    ⟨139, true, ((mkRat (25361) 200000))⟩,
    ⟨12, true, ((mkRat (66733) 200000))⟩,
    ⟨13, true, ((mkRat (251279) 500000))⟩,
    ⟨38, true, ((mkRat (170927) 500000))⟩,
    ⟨348, true, ((mkRat (38339) 125000))⟩,
    ⟨189, true, ((mkRat (32383) 200000))⟩,
    ⟨458, true, ((mkRat (141957) 1000000))⟩,
    ⟨25, true, ((mkRat (1477) 10000))⟩,
    ⟨459, false, ((mkRat (147333) 250000))⟩,
    ⟨19, false, ((mkRat (35103) 40000))⟩,
    ⟨39, true, ((mkRat (153307) 1000000))⟩,
    ⟨489, true, ((mkRat (120713) 1000000))⟩,
    ⟨367, true, ((mkRat (11) 80))⟩,
    ⟨678, true, ((mkRat (127849) 1000000))⟩,
    ⟨12, true, ((mkRat (3337) 10000))⟩,
    ⟨348, true, ((mkRat (306713) 1000000))⟩,
    ⟨578, true, ((mkRat (313849) 1000000))⟩,
    ⟨24, true, ((mkRat (152803) 500000))⟩,
    ⟨25, true, ((mkRat (4617) 31250))⟩,
    ⟨134, true, ((mkRat (98973) 500000))⟩,
    ⟨12, true, ((mkRat (20859) 62500))⟩,
    ⟨25, true, ((mkRat (73877) 500000))⟩,
    ⟨149, true, ((mkRat (128783) 1000000))⟩,
    ⟨678, true, ((mkRat (127851) 1000000))⟩,
    ⟨12, true, ((mkRat (166877) 500000))⟩,
    ⟨578, true, ((mkRat (313851) 1000000))⟩,
    ⟨24, true, ((mkRat (305651) 1000000))⟩,
    ⟨25, true, ((mkRat (147767) 1000000))⟩,
    ⟨12, true, ((mkRat (333767) 1000000))⟩,
    ⟨25, true, ((mkRat (14777) 100000))⟩,
    ⟨12, true, ((mkRat (33377) 100000))⟩,
    ⟨24, true, ((mkRat (61133) 200000))⟩,
    ⟨25, true, ((mkRat (73887) 500000))⟩,
    ⟨12, true, ((mkRat (166887) 500000))⟩,
    ⟨25, true, ((mkRat (5911) 40000))⟩,
    ⟨12, true, ((mkRat (13351) 40000))⟩,
    ⟨24, true, ((mkRat (305669) 1000000))⟩,
    ⟨25, true, ((mkRat (2309) 15625))⟩,
    ⟨12, true, ((mkRat (20861) 62500))⟩,
    ⟨24, true, ((mkRat (30567) 100000))⟩]
theorem bittt_node_rmmppmmpmStage0Records_eq : bittt_node_rmmppmmpmStage0Records = bittt_node_rmmppmmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppmmpmStage0Area0_checked :
    bittt_node_rmmppmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Area1_checked :
    bittt_node_rmmppmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Area2_checked :
    bittt_node_rmmppmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Area3_checked :
    bittt_node_rmmppmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Area4_checked :
    bittt_node_rmmppmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Area5_checked :
    bittt_node_rmmppmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Area6_checked :
    bittt_node_rmmppmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Area7_checked :
    bittt_node_rmmppmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Area8_checked :
    bittt_node_rmmppmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Area9_checked :
    bittt_node_rmmppmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Area10_checked :
    bittt_node_rmmppmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Area11_checked :
    bittt_node_rmmppmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Area12_checked :
    bittt_node_rmmppmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Area13_checked :
    bittt_node_rmmppmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Area14_checked :
    bittt_node_rmmppmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Area15_checked :
    bittt_node_rmmppmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Area16_checked :
    bittt_node_rmmppmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records (192,5) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Area_checked :
    bittt_node_rmmppmmpmStage0.area.check .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppmmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 5)] bittt_node_rmmppmmpmStage0Records_eq (by decide +kernel) bittt_node_rmmppmmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmpmStage0Area0_checked, bittt_node_rmmppmmpmStage0Area1_checked, bittt_node_rmmppmmpmStage0Area2_checked, bittt_node_rmmppmmpmStage0Area3_checked, bittt_node_rmmppmmpmStage0Area4_checked, bittt_node_rmmppmmpmStage0Area5_checked, bittt_node_rmmppmmpmStage0Area6_checked, bittt_node_rmmppmmpmStage0Area7_checked, bittt_node_rmmppmmpmStage0Area8_checked, bittt_node_rmmppmmpmStage0Area9_checked, bittt_node_rmmppmmpmStage0Area10_checked, bittt_node_rmmppmmpmStage0Area11_checked, bittt_node_rmmppmmpmStage0Area12_checked, bittt_node_rmmppmmpmStage0Area13_checked, bittt_node_rmmppmmpmStage0Area14_checked, bittt_node_rmmppmmpmStage0Area15_checked, bittt_node_rmmppmmpmStage0Area16_checked]

theorem bittt_node_rmmppmmpmStage0Factors0_checked :
    (listSlice bittt_node_rmmppmmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Factors1_checked :
    (listSlice bittt_node_rmmppmmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Factors2_checked :
    (listSlice bittt_node_rmmppmmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Factors3_checked :
    (listSlice bittt_node_rmmppmmpmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Factors4_checked :
    (listSlice bittt_node_rmmppmmpmStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Factors5_checked :
    (listSlice bittt_node_rmmppmmpmStage0.coordinate.factors (40,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Factors_checked : bittt_node_rmmppmmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmpmStage0Factors0_checked, bittt_node_rmmppmmpmStage0Factors1_checked, bittt_node_rmmppmmpmStage0Factors2_checked, bittt_node_rmmppmmpmStage0Factors3_checked, bittt_node_rmmppmmpmStage0Factors4_checked, bittt_node_rmmppmmpmStage0Factors5_checked]

def bittt_node_rmmppmmpmStage0CutData1 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppmmpmStage0CutBox1 : Box := [((mkRat (251279) 500000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (27543) 62500), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppmmpmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0CutData1 = some bittt_node_rmmppmmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData2 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppmmpmStage0CutBox2 : Box := [((mkRat (78671) 100000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (177263) 250000), 1), ((mkRat (239981) 500000), (mkRat (11027) 12500)), ((mkRat (347) 500), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppmmpmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox1 bittt_node_rmmppmmpmStage0CutData2 = some bittt_node_rmmppmmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData3 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppmmpmStage0CutBox3 : Box := [((mkRat (78671) 100000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (137549) 500000)), ((mkRat (2309) 15625), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (177263) 250000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (347) 500), (mkRat (441077) 500000)), ((mkRat (356961) 500000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppmmpmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox2 bittt_node_rmmppmmpmStage0CutData3 = some bittt_node_rmmppmmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData4 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppmmpmStage0CutBox4 : Box := [((mkRat (78671) 100000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (137549) 500000)), ((mkRat (2309) 15625), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (102169) 125000)), ((mkRat (25237) 100000), (mkRat (439871) 500000)), ((mkRat (177263) 250000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (347) 500), (mkRat (441077) 500000)), ((mkRat (356961) 500000), 1), ((mkRat (156691) 500000), (mkRat (54779) 62500)), ((mkRat (313381) 1000000), (mkRat (12523) 15625))]
theorem bittt_node_rmmppmmpmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox3 bittt_node_rmmppmmpmStage0CutData4 = some bittt_node_rmmppmmpmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData5 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppmmpmStage0CutBox5 : Box := [((mkRat (78671) 100000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (137549) 500000)), ((mkRat (2309) 15625), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (102169) 125000)), ((mkRat (277857) 1000000), (mkRat (439871) 500000)), ((mkRat (177263) 250000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (347) 500), (mkRat (441077) 500000)), ((mkRat (356961) 500000), 1), ((mkRat (539351) 1000000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (12523) 15625))]
theorem bittt_node_rmmppmmpmStage0Cut5_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox4 bittt_node_rmmppmmpmStage0CutData5 = some bittt_node_rmmppmmpmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData6 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppmmpmStage0CutBox6 : Box := [((mkRat (78671) 100000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (330721) 500000)), ((mkRat (20701) 62500), (mkRat (439871) 500000)), ((mkRat (177263) 250000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (347) 500), (mkRat (441077) 500000)), ((mkRat (356961) 500000), 1), ((mkRat (539351) 1000000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (12523) 15625))]
theorem bittt_node_rmmppmmpmStage0Cut6_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox5 bittt_node_rmmppmmpmStage0CutData6 = some bittt_node_rmmppmmpmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData7 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppmmpmStage0CutBox7 : Box := [((mkRat (78671) 100000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (25111) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (18687) 100000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (330721) 500000)), ((mkRat (20701) 62500), (mkRat (870293) 1000000)), ((mkRat (177263) 250000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (347) 500), (mkRat (441077) 500000)), ((mkRat (90613) 100000), 1), ((mkRat (281493) 500000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (12523) 15625))]
theorem bittt_node_rmmppmmpmStage0Cut7_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox6 bittt_node_rmmppmmpmStage0CutData7 = some bittt_node_rmmppmmpmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData8 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppmmpmStage0CutBox8 : Box := [((mkRat (78671) 100000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (25111) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (18687) 100000)), ((mkRat (231101) 500000), (mkRat (140419) 200000)), ((mkRat (279) 1000), (mkRat (330721) 500000)), ((mkRat (20701) 62500), (mkRat (870293) 1000000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (44139) 62500), (mkRat (441077) 500000)), ((mkRat (90613) 100000), 1), ((mkRat (281493) 500000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (684777) 1000000))]
theorem bittt_node_rmmppmmpmStage0Cut8_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox7 bittt_node_rmmppmmpmStage0CutData8 = some bittt_node_rmmppmmpmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData9 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppmmpmStage0CutBox9 : Box := [((mkRat (78671) 100000), 1), ((mkRat (14467) 31250), (mkRat (459971) 500000)), ((mkRat (93) 1000), (mkRat (25111) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (18687) 100000)), ((mkRat (231101) 500000), (mkRat (140419) 200000)), ((mkRat (279) 1000), (mkRat (330721) 500000)), ((mkRat (20701) 62500), (mkRat (870293) 1000000)), ((mkRat (842389) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (44139) 62500), (mkRat (54779) 62500)), ((mkRat (90613) 100000), 1), ((mkRat (71131) 125000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (684777) 1000000))]
theorem bittt_node_rmmppmmpmStage0Cut9_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox8 bittt_node_rmmppmmpmStage0CutData9 = some bittt_node_rmmppmmpmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData10 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppmmpmStage0CutBox10 : Box := [((mkRat (78671) 100000), (mkRat (888177) 1000000)), ((mkRat (14467) 31250), (mkRat (459971) 500000)), ((mkRat (93) 1000), (mkRat (25111) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (26177) 250000), (mkRat (18687) 100000)), ((mkRat (231101) 500000), (mkRat (85749) 125000)), ((mkRat (279) 1000), (mkRat (330721) 500000)), ((mkRat (20701) 62500), (mkRat (870293) 1000000)), ((mkRat (842389) 1000000), 1), ((mkRat (239981) 500000), (mkRat (74089) 100000)), ((mkRat (44139) 62500), (mkRat (54779) 62500)), ((mkRat (90613) 100000), 1), ((mkRat (71131) 125000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (684777) 1000000))]
theorem bittt_node_rmmppmmpmStage0Cut10_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox9 bittt_node_rmmppmmpmStage0CutData10 = some bittt_node_rmmppmmpmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData11 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppmmpmStage0CutBox11 : Box := [((mkRat (78671) 100000), (mkRat (888177) 1000000)), ((mkRat (14467) 31250), (mkRat (459971) 500000)), ((mkRat (93) 1000), (mkRat (25111) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (26177) 250000), (mkRat (18687) 100000)), ((mkRat (231101) 500000), (mkRat (85749) 125000)), ((mkRat (157063) 500000), (mkRat (330721) 500000)), ((mkRat (20701) 62500), (mkRat (844343) 1000000)), ((mkRat (842389) 1000000), 1), ((mkRat (239981) 500000), (mkRat (74089) 100000)), ((mkRat (44139) 62500), (mkRat (54779) 62500)), ((mkRat (90613) 100000), 1), ((mkRat (126423) 200000), (mkRat (428229) 500000)), ((mkRat (23587) 62500), (mkRat (684777) 1000000))]
theorem bittt_node_rmmppmmpmStage0Cut11_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox10 bittt_node_rmmppmmpmStage0CutData11 = some bittt_node_rmmppmmpmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData12 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppmmpmStage0CutBox12 : Box := [((mkRat (78671) 100000), (mkRat (888177) 1000000)), ((mkRat (14467) 31250), (mkRat (459971) 500000)), ((mkRat (93) 1000), (mkRat (25111) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (26177) 250000), (mkRat (18687) 100000)), ((mkRat (231101) 500000), (mkRat (85749) 125000)), ((mkRat (157063) 500000), (mkRat (330721) 500000)), ((mkRat (71279) 125000), (mkRat (411007) 500000)), ((mkRat (842389) 1000000), 1), ((mkRat (239981) 500000), (mkRat (74089) 100000)), ((mkRat (44139) 62500), (mkRat (54779) 62500)), ((mkRat (90613) 100000), 1), ((mkRat (126423) 200000), (mkRat (427651) 500000)), ((mkRat (402559) 1000000), (mkRat (684777) 1000000))]
theorem bittt_node_rmmppmmpmStage0Cut12_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox11 bittt_node_rmmppmmpmStage0CutData12 = some bittt_node_rmmppmmpmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData13 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppmmpmStage0CutBox13 : Box := [((mkRat (78671) 100000), (mkRat (888177) 1000000)), ((mkRat (14467) 31250), (mkRat (459971) 500000)), ((mkRat (93) 1000), (mkRat (182181) 1000000)), ((mkRat (288207) 1000000), (mkRat (91249) 226750)), ((mkRat (26177) 250000), (mkRat (91529) 500000)), ((mkRat (15353) 31250), (mkRat (85749) 125000)), ((mkRat (157063) 500000), (mkRat (627393) 1000000)), ((mkRat (71279) 125000), (mkRat (411007) 500000)), ((mkRat (842389) 1000000), 1), ((mkRat (239981) 500000), (mkRat (74089) 100000)), ((mkRat (44139) 62500), (mkRat (54779) 62500)), ((mkRat (90613) 100000), 1), ((mkRat (126423) 200000), (mkRat (427651) 500000)), ((mkRat (402559) 1000000), (mkRat (684777) 1000000))]
theorem bittt_node_rmmppmmpmStage0Cut13_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox12 bittt_node_rmmppmmpmStage0CutData13 = some bittt_node_rmmppmmpmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData14 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmppmmpmStage0CutBox14 : Box := [((mkRat (78671) 100000), (mkRat (888177) 1000000)), ((mkRat (14467) 31250), (mkRat (888177) 1000000)), ((mkRat (93) 1000), (mkRat (182181) 1000000)), ((mkRat (288207) 1000000), (mkRat (91249) 226750)), ((mkRat (26177) 250000), (mkRat (11287) 62500)), ((mkRat (15353) 31250), (mkRat (85749) 125000)), ((mkRat (80263) 250000), (mkRat (627393) 1000000)), ((mkRat (71279) 125000), (mkRat (411007) 500000)), ((mkRat (842389) 1000000), 1), ((mkRat (239981) 500000), (mkRat (74089) 100000)), ((mkRat (44139) 62500), (mkRat (54779) 62500)), ((mkRat (230781) 250000), 1), ((mkRat (126423) 200000), (mkRat (427651) 500000)), ((mkRat (402559) 1000000), (mkRat (82781) 125000))]
theorem bittt_node_rmmppmmpmStage0Cut14_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox13 bittt_node_rmmppmmpmStage0CutData14 = some bittt_node_rmmppmmpmStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData15 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmmppmmpmStage0CutBox15 : Box := [((mkRat (78671) 100000), (mkRat (888177) 1000000)), ((mkRat (14467) 31250), (mkRat (888177) 1000000)), ((mkRat (93) 1000), (mkRat (182181) 1000000)), ((mkRat (288207) 1000000), (mkRat (91249) 226750)), ((mkRat (26177) 250000), (mkRat (11287) 62500)), ((mkRat (15353) 31250), (mkRat (644073) 1000000)), ((mkRat (80263) 250000), (mkRat (110247) 200000)), ((mkRat (71279) 125000), (mkRat (411007) 500000)), ((mkRat (428659) 500000), 1), ((mkRat (239981) 500000), (mkRat (74089) 100000)), ((mkRat (754071) 1000000), (mkRat (54779) 62500)), ((mkRat (230781) 250000), 1), ((mkRat (126423) 200000), (mkRat (427651) 500000)), ((mkRat (402559) 1000000), (mkRat (82781) 125000))]
theorem bittt_node_rmmppmmpmStage0Cut15_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox14 bittt_node_rmmppmmpmStage0CutData15 = some bittt_node_rmmppmmpmStage0CutBox15 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData16 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmmppmmpmStage0CutBox16 : Box := [((mkRat (395909) 500000), (mkRat (888177) 1000000)), ((mkRat (510481) 1000000), (mkRat (888177) 1000000)), ((mkRat (26177) 250000), (mkRat (182181) 1000000)), ((mkRat (157063) 500000), (mkRat (91249) 226750)), ((mkRat (26177) 250000), (mkRat (11287) 62500)), ((mkRat (15353) 31250), (mkRat (644073) 1000000)), ((mkRat (80263) 250000), (mkRat (110247) 200000)), ((mkRat (71279) 125000), (mkRat (411007) 500000)), ((mkRat (428659) 500000), 1), ((mkRat (239981) 500000), (mkRat (74089) 100000)), ((mkRat (6251) 8000), (mkRat (54779) 62500)), ((mkRat (230781) 250000), 1), ((mkRat (126423) 200000), (mkRat (427651) 500000)), ((mkRat (402559) 1000000), (mkRat (82781) 125000))]
theorem bittt_node_rmmppmmpmStage0Cut16_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox15 bittt_node_rmmppmmpmStage0CutData16 = some bittt_node_rmmppmmpmStage0CutBox16 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData17 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 80).take 5
def bittt_node_rmmppmmpmStage0CutBox17 : Box := [((mkRat (395909) 500000), (mkRat (34897) 40000)), ((mkRat (510481) 1000000), (mkRat (88007) 100000)), ((mkRat (26177) 250000), (mkRat (182181) 1000000)), ((mkRat (157063) 500000), (mkRat (91249) 226750)), ((mkRat (26177) 250000), (mkRat (11287) 62500)), ((mkRat (15353) 31250), (mkRat (644073) 1000000)), ((mkRat (80263) 250000), (mkRat (110247) 200000)), ((mkRat (71279) 125000), (mkRat (411007) 500000)), ((mkRat (943689) 1000000), 1), ((mkRat (530093) 1000000), (mkRat (74089) 100000)), ((mkRat (6251) 8000), (mkRat (106727) 125000)), ((mkRat (230781) 250000), 1), ((mkRat (126423) 200000), (mkRat (427651) 500000)), ((mkRat (402559) 1000000), (mkRat (82781) 125000))]
theorem bittt_node_rmmppmmpmStage0Cut17_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox16 bittt_node_rmmppmmpmStage0CutData17 = some bittt_node_rmmppmmpmStage0CutBox17 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData18 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 85).take 5
def bittt_node_rmmppmmpmStage0CutBox18 : Box := [((mkRat (395909) 500000), (mkRat (34897) 40000)), ((mkRat (510481) 1000000), (mkRat (88007) 100000)), ((mkRat (26177) 250000), (mkRat (182181) 1000000)), ((mkRat (157063) 500000), (mkRat (91249) 226750)), ((mkRat (106599) 1000000), (mkRat (11287) 62500)), ((mkRat (15353) 31250), (mkRat (644073) 1000000)), ((mkRat (80263) 250000), (mkRat (110247) 200000)), ((mkRat (71279) 125000), (mkRat (15619) 20000)), ((mkRat (943689) 1000000), 1), ((mkRat (530093) 1000000), (mkRat (6997) 10000)), ((mkRat (6251) 8000), (mkRat (106727) 125000)), ((mkRat (230781) 250000), 1), ((mkRat (676751) 1000000), (mkRat (52731) 62500)), ((mkRat (402559) 1000000), (mkRat (82781) 125000))]
theorem bittt_node_rmmppmmpmStage0Cut18_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox17 bittt_node_rmmppmmpmStage0CutData18 = some bittt_node_rmmppmmpmStage0CutBox18 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData19 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 90).take 5
def bittt_node_rmmppmmpmStage0CutBox19 : Box := [((mkRat (395909) 500000), (mkRat (34897) 40000)), ((mkRat (510481) 1000000), (mkRat (88007) 100000)), ((mkRat (26177) 250000), (mkRat (182181) 1000000)), ((mkRat (157063) 500000), (mkRat (91249) 226750)), ((mkRat (106599) 1000000), (mkRat (166189) 1000000)), ((mkRat (15353) 31250), (mkRat (644073) 1000000)), ((mkRat (80263) 250000), (mkRat (110247) 200000)), ((mkRat (120941) 200000), (mkRat (46299) 62500)), ((mkRat (943689) 1000000), 1), ((mkRat (530093) 1000000), (mkRat (6997) 10000)), ((mkRat (6251) 8000), (mkRat (106727) 125000)), ((mkRat (230781) 250000), 1), ((mkRat (676751) 1000000), (mkRat (84067) 100000)), ((mkRat (444329) 1000000), (mkRat (82781) 125000))]
theorem bittt_node_rmmppmmpmStage0Cut19_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox18 bittt_node_rmmppmmpmStage0CutData19 = some bittt_node_rmmppmmpmStage0CutBox19 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData20 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 95).take 5
def bittt_node_rmmppmmpmStage0CutBox20 : Box := [((mkRat (395909) 500000), (mkRat (34897) 40000)), ((mkRat (510481) 1000000), (mkRat (88007) 100000)), ((mkRat (26177) 250000), (mkRat (169823) 1000000)), ((mkRat (157063) 500000), (mkRat (91249) 226750)), ((mkRat (106599) 1000000), (mkRat (32189) 200000)), ((mkRat (99199) 200000), (mkRat (644073) 1000000)), ((mkRat (80263) 250000), (mkRat (110247) 200000)), ((mkRat (120941) 200000), (mkRat (46299) 62500)), ((mkRat (943689) 1000000), 1), ((mkRat (530093) 1000000), (mkRat (6997) 10000)), ((mkRat (6251) 8000), (mkRat (106727) 125000)), ((mkRat (945539) 1000000), 1), ((mkRat (676751) 1000000), (mkRat (84067) 100000)), ((mkRat (444329) 1000000), (mkRat (630819) 1000000))]
theorem bittt_node_rmmppmmpmStage0Cut20_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox19 bittt_node_rmmppmmpmStage0CutData20 = some bittt_node_rmmppmmpmStage0CutBox20 := by
  decide +kernel

def bittt_node_rmmppmmpmStage0CutData21 : List Cut := (bittt_node_rmmppmmpmStage0.coordinate.updates.drop 100).take 5
def bittt_node_rmmppmmpmStage0CutBox21 : Box := [((mkRat (395909) 500000), (mkRat (34897) 40000)), ((mkRat (510481) 1000000), (mkRat (34897) 40000)), ((mkRat (26177) 250000), (mkRat (169823) 1000000)), ((mkRat (157063) 500000), (mkRat (394607) 1000000)), ((mkRat (106599) 1000000), (mkRat (32189) 200000)), ((mkRat (99199) 200000), (mkRat (306283) 500000)), ((mkRat (68671) 200000), (mkRat (104337) 200000)), ((mkRat (120941) 200000), (mkRat (46299) 62500)), ((mkRat (943689) 1000000), 1), ((mkRat (530093) 1000000), (mkRat (6997) 10000)), ((mkRat (6251) 8000), (mkRat (106727) 125000)), ((mkRat (945539) 1000000), 1), ((mkRat (676751) 1000000), (mkRat (84067) 100000)), ((mkRat (444329) 1000000), (mkRat (630819) 1000000))]
theorem bittt_node_rmmppmmpmStage0Cut21_checked : fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0CutBox20 bittt_node_rmmppmmpmStage0CutData21 = some bittt_node_rmmppmmpmStage0CutBox21 := by
  decide +kernel

theorem bittt_node_rmmppmmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0.coordinate.updates = some bittt_node_rmmppmmpmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppmmpmStage0CutData1 ++ (bittt_node_rmmppmmpmStage0CutData2 ++ (bittt_node_rmmppmmpmStage0CutData3 ++ (bittt_node_rmmppmmpmStage0CutData4 ++ (bittt_node_rmmppmmpmStage0CutData5 ++ (bittt_node_rmmppmmpmStage0CutData6 ++ (bittt_node_rmmppmmpmStage0CutData7 ++ (bittt_node_rmmppmmpmStage0CutData8 ++ (bittt_node_rmmppmmpmStage0CutData9 ++ (bittt_node_rmmppmmpmStage0CutData10 ++ (bittt_node_rmmppmmpmStage0CutData11 ++ (bittt_node_rmmppmmpmStage0CutData12 ++ (bittt_node_rmmppmmpmStage0CutData13 ++ (bittt_node_rmmppmmpmStage0CutData14 ++ (bittt_node_rmmppmmpmStage0CutData15 ++ (bittt_node_rmmppmmpmStage0CutData16 ++ (bittt_node_rmmppmmpmStage0CutData17 ++ (bittt_node_rmmppmmpmStage0CutData18 ++ (bittt_node_rmmppmmpmStage0CutData19 ++ (bittt_node_rmmppmmpmStage0CutData20 ++ (bittt_node_rmmppmmpmStage0CutData21))))))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppmmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppmmpmStage0CutBox21 = bittt_node_rmmppmmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0Input updates = some bittt_node_rmmppmmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut14_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut15_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut16_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut17_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut18_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut19_checked (fastRefineBox_compose bittt_node_rmmppmmpmStage0Cut20_checked (bittt_node_rmmppmmpmStage0Cut21_checked))))))))))))))))))))))

theorem bittt_node_rmmppmmpmStage0Coordinate_checked :
    bittt_node_rmmppmmpmStage0.coordinate.check .bittt bittt_node_rmmppmmpmStage0Input bittt_node_rmmppmmpmStage0Facts5 bittt_node_rmmppmmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppmmpmStage0Factors_checked bittt_node_rmmppmmpmStage0Cuts_checked

theorem bittt_node_rmmppmmpmStage0_checked : bittt_node_rmmppmmpmStage0.check .bittt bittt_node_rmmppmmpmStage0Input (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppmmpmStage0Signs_checked bittt_node_rmmppmmpmStage0Area_checked (bittt_node_rmmppmmpmStage0Records_eq ▸ bittt_node_rmmppmmpmStage0Coordinate_checked)

def bittt_node_rmmppmmpmEndInput : Box := [((mkRat (395909) 500000), (mkRat (34897) 40000)), ((mkRat (510481) 1000000), (mkRat (34897) 40000)), ((mkRat (26177) 250000), (mkRat (169823) 1000000)), ((mkRat (157063) 500000), (mkRat (394607) 1000000)), ((mkRat (106599) 1000000), (mkRat (32189) 200000)), ((mkRat (99199) 200000), (mkRat (306283) 500000)), ((mkRat (68671) 200000), (mkRat (104337) 200000)), ((mkRat (120941) 200000), (mkRat (46299) 62500)), ((mkRat (943689) 1000000), 1), ((mkRat (530093) 1000000), (mkRat (6997) 10000)), ((mkRat (6251) 8000), (mkRat (106727) 125000)), ((mkRat (945539) 1000000), 1), ((mkRat (676751) 1000000), (mkRat (84067) 100000)), ((mkRat (444329) 1000000), (mkRat (630819) 1000000))]

def bittt_node_rmmppmmpmEndFacts0 : List SFact := (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmppmmpmEndSignData1 : List SignStep := (bittt_node_rmmppmmpmEnd.signs.drop 0).take 8
def bittt_node_rmmppmmpmEndFacts1 : List SFact := bittt_node_rmmppmmpmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmpmEndFacts0
theorem bittt_node_rmmppmmpmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppmmpmEndInput bittt_node_rmmppmmpmEndFacts0 bittt_node_rmmppmmpmEndSignData1 = some bittt_node_rmmppmmpmEndFacts1 := by
  decide +kernel

def bittt_node_rmmppmmpmEndSignData2 : List SignStep := (bittt_node_rmmppmmpmEnd.signs.drop 8).take 8
def bittt_node_rmmppmmpmEndFacts2 : List SFact := bittt_node_rmmppmmpmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmpmEndFacts1
theorem bittt_node_rmmppmmpmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppmmpmEndInput bittt_node_rmmppmmpmEndFacts1 bittt_node_rmmppmmpmEndSignData2 = some bittt_node_rmmppmmpmEndFacts2 := by
  decide +kernel

def bittt_node_rmmppmmpmEndSignData3 : List SignStep := (bittt_node_rmmppmmpmEnd.signs.drop 16).take 8
def bittt_node_rmmppmmpmEndFacts3 : List SFact := bittt_node_rmmppmmpmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmpmEndFacts2
theorem bittt_node_rmmppmmpmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppmmpmEndInput bittt_node_rmmppmmpmEndFacts2 bittt_node_rmmppmmpmEndSignData3 = some bittt_node_rmmppmmpmEndFacts3 := by
  decide +kernel

def bittt_node_rmmppmmpmEndSignData4 : List SignStep := (bittt_node_rmmppmmpmEnd.signs.drop 24).take 8
def bittt_node_rmmppmmpmEndFacts4 : List SFact := bittt_node_rmmppmmpmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmpmEndFacts3
theorem bittt_node_rmmppmmpmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppmmpmEndInput bittt_node_rmmppmmpmEndFacts3 bittt_node_rmmppmmpmEndSignData4 = some bittt_node_rmmppmmpmEndFacts4 := by
  decide +kernel

def bittt_node_rmmppmmpmEndSignData5 : List SignStep := (bittt_node_rmmppmmpmEnd.signs.drop 32).take 8
def bittt_node_rmmppmmpmEndFacts5 : List SFact := bittt_node_rmmppmmpmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmpmEndFacts4
theorem bittt_node_rmmppmmpmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppmmpmEndInput bittt_node_rmmppmmpmEndFacts4 bittt_node_rmmppmmpmEndSignData5 = some bittt_node_rmmppmmpmEndFacts5 := by
  decide +kernel

def bittt_node_rmmppmmpmEndSignData6 : List SignStep := (bittt_node_rmmppmmpmEnd.signs.drop 40).take 5
def bittt_node_rmmppmmpmEndFacts6 : List SFact := bittt_node_rmmppmmpmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmpmEndFacts5
theorem bittt_node_rmmppmmpmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmmppmmpmEndInput bittt_node_rmmppmmpmEndFacts5 bittt_node_rmmppmmpmEndSignData6 = some bittt_node_rmmppmmpmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmmppmmpmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppmmpmEndInput bittt_node_rmmppmmpmEndFacts0 bittt_node_rmmppmmpmEnd.signs = some bittt_node_rmmppmmpmEndFacts6 := by
  let chunks := bittt_node_rmmppmmpmEndSignData1 ++ (bittt_node_rmmppmmpmEndSignData2 ++ (bittt_node_rmmppmmpmEndSignData3 ++ (bittt_node_rmmppmmpmEndSignData4 ++ (bittt_node_rmmppmmpmEndSignData5 ++ (bittt_node_rmmppmmpmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmmppmmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmpmEndInput bittt_node_rmmppmmpmEndFacts0 steps = some bittt_node_rmmppmmpmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmmppmmpmEndSigns1_checked (replaySigns_compose bittt_node_rmmppmmpmEndSigns2_checked (replaySigns_compose bittt_node_rmmppmmpmEndSigns3_checked (replaySigns_compose bittt_node_rmmppmmpmEndSigns4_checked (replaySigns_compose bittt_node_rmmppmmpmEndSigns5_checked (bittt_node_rmmppmmpmEndSigns6_checked))))))

theorem bittt_node_rmmppmmpmEnd_checked : bittt_node_rmmppmmpmEnd.check .bittt bittt_node_rmmppmmpmEndInput (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmmppmmpmEndSigns_checked
  decide +kernel

def bittt_node_rmmppmmpm : Branch :=
  .refine bittt_node_rmmppmmpmStage0 (.geometry bittt_node_rmmppmmpmEnd)

theorem bittt_node_rmmppmmpm_checked : bittt_node_rmmppmmpm.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  change bittt_node_rmmppmmpmStage0.check .bittt bittt_node_rmmppmmpmStage0Input (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) && (bittt_node_rmmppmmpmEnd.check .bittt bittt_node_rmmppmmpmEndInput (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true
  rw [bittt_node_rmmppmmpmStage0_checked, bittt_node_rmmppmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
