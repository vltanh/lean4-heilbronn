module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmppmpmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmppmpmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (21499) 250000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 5), [], 3, ((1, 3, 5), false)⟩ 2 3 true,
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 5), [], 3, ((3, 4, 5), true)⟩ 2 3 true,
    .support ⟨(1, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 4, 5), [], 0, ((0, 4, 5), false)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 0, ((0, 5, 7), true)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 7), [], 0, ((0, 4, 6), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 2, false⟩,
    .plucker ⟨5, 0, 6, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 0, 5, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true),
    .capacity ⟨(0, 5, 7), [6], 9, ((0, 7, 9), true)⟩ true ((mkRat (661967341) 1000000000))],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (307607) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [5], ((mkRat (279) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (307607) 1000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 7) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (805351) 1000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 5, 7) true .box, ((mkRat (661967341) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (839514031551) 1000000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (21367) 31250))),
    (.cap (2, 3, 9) true .box, ((mkRat (610259487129) 1000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (11021383889) 12500000000))),
    (.cap (2, 7, 8) true .box, ((mkRat (655136549) 1000000000))),
    (.cap (2, 7, 9) true .box, ((mkRat (9507547761) 15625000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (2557058603) 3125000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (357881339) 500000000))),
    (.cap (5, 7, 9) true .box, ((mkRat (12600604947) 20000000000)))], #[⟨.relation (.fan (0, 2, 3) 5), [46, 18, 9], ⟨areaIndex (0, 2, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [65, 33, 38], ⟨areaIndex (4, 5, 6), false, ((mkRat (446259) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [65, 36, 42], ⟨areaIndex (4, 5, 9), false, ((mkRat (446259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 1, 9, 0, 46], ⟨areaIndex (0, 1, 5), true, ((mkRat (27113) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 9, 5, 8, 46], ⟨areaIndex (0, 4, 5), true, ((mkRat (66191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 8, 24, 3, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (23573) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [26, 9, 28, 8, 53], ⟨areaIndex (3, 4, 5), true, ((mkRat (284249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 2, 16, 8, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [26, 10, 36, 8, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (145139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [26, 32, 74, 36, 64], ⟨areaIndex (4, 5, 9), true, ((mkRat (1986) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 7⟩), [21, 12, 32, 5, 54], ⟨areaIndex (2, 5, 7), true, ((mkRat (112359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [32, 40, 77, 38, 67], ⟨areaIndex (4, 5, 6), true, ((mkRat (30301) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 5, 9⟩), [22, 42, 78, 36, 65], ⟨areaIndex (2, 7, 9), true, ((mkRat (1079) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 8⟩), [35, 38, 33, 41, 65], ⟨areaIndex (6, 7, 8), true, ((mkRat (1057) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 7⟩), [26, 42, 28, 36, 70], ⟨areaIndex (3, 7, 9), true, ((mkRat (58143) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [75, 5, 8, 15, 2, 18, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.six 4 9 0 2 3 7), [3, 36, 19, 76, 7, 26, 51], ⟨areaIndex (2, 4, 9), true, ((mkRat (31471) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 5, 71], ⟨areaIndex (0, 1, 2), true, ((mkRat (64313) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [19, 46, 7], ⟨areaIndex (0, 3, 7), true, ((mkRat (192289) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [83, 5, 72], ⟨areaIndex (0, 2, 4), true, ((mkRat (28503) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [25, 8, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [36, 76, 14], ⟨areaIndex (0, 4, 7), true, ((mkRat (331139) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 27, 79], ⟨areaIndex (3, 4, 5), true, ((mkRat (76801) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 82, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (151143) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [38, 39, 81], ⟨areaIndex (5, 7, 8), true, ((mkRat (2917) 10000))⟩⟩,
    ⟨.relation (.contact 0), [87], ⟨areaIndex (0, 1, 3), true, ((mkRat (28503) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [46, 18, 9, 5, 85, 93], ⟨areaIndex (0, 1, 5), true, ((mkRat (179707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, false⟩, [46, 18, 9, 5, 47, 50], ⟨areaIndex (0, 4, 5), false, ((mkRat (766901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [46, 18, 9, 5, 87, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (299069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 2, 4, true⟩, [46, 18, 9, 5, 47, 73], ⟨areaIndex (2, 4, 5), false, ((mkRat (61777) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 2, 7, true⟩, [46, 18, 9, 5, 48, 19], ⟨areaIndex (2, 5, 7), false, ((mkRat (113233) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 2, 8, true⟩, [46, 18, 9, 5, 49, 20], ⟨areaIndex (2, 5, 8), false, ((mkRat (258153) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 9, true⟩, [46, 18, 9, 5, 53, 60], ⟨areaIndex (3, 5, 9), false, ((mkRat (299889) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 83, 96, 5, 86, 19, 91], ⟨areaIndex (3, 5, 7), true, ((mkRat (141121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 5, 7, 8, true⟩, [48, 78, 12, 5, 58, 62], ⟨areaIndex (5, 7, 8), false, ((mkRat (692697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 5, false⟩, [55, 36, 14, 76, 5, 97, 98], ⟨areaIndex (2, 5, 9), false, ((mkRat (107817) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 6, 0, 2, true⟩, [57, 38, 13, 11, 68, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (83087) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 6, 2, 3, false⟩, [57, 38, 13, 11, 3, 18, 19], ⟨areaIndex (2, 3, 6), true, ((mkRat (119131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [61, 36, 80, 84, 3, 50, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (416879) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [61, 36, 80, 84, 7, 55], ⟨areaIndex (0, 7, 9), false, ((mkRat (650543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [64, 36, 82, 26, 8, 89], ⟨areaIndex (0, 4, 9), true, ((mkRat (75957) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [64, 36, 82, 26, 90, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (65043) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 7, true⟩, [64, 36, 82, 26, 101, 65], ⟨areaIndex (5, 7, 9), false, ((mkRat (58729) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [100, 40, 30, 27, 31, 92, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (123809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 4, false⟩, [65, 38, 33, 79, 95, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (393273) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 4, false⟩, [65, 42, 36, 109, 95, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (612221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [65, 42, 36, 109, 91, 101], ⟨areaIndex (3, 7, 9), true, ((mkRat (119109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [102, 111, 39, 38, 65, 35], ⟨areaIndex (4, 6, 7), false, ((mkRat (293029) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 9), 6, 4, 5, false⟩, [110, 43, 40, 38, 32, 109], ⟨areaIndex (4, 5, 6), true, ((mkRat (130497) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 4, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (277) 500), (mkRat (66) 125)), ⟨.seed (.cost (0, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (307607) 1000000))⟩, ⟨.seed (.cost (0, 2, 3) true [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 4, 8) false .box), ((mkRat (394577) 500000))⟩, ⟨.seed (.cost (2, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (176582786893) 226750000000))⟩⟩) ⟨areaIndex (3, 4, 8), areaIndex (2, 3, 8), areaIndex (2, 4, 8), (mkRat (480249) 250000)⟩, [25, 59], ⟨areaIndex (2, 4, 8), true, ((mkRat (89847) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 5, 94], ⟨areaIndex (0, 1, 2), true, ((mkRat (365707) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [83, 5, 96], ⟨areaIndex (0, 2, 4), true, ((mkRat (490353) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [36, 108, 14], ⟨areaIndex (0, 4, 7), true, ((mkRat (168957) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 27, 116], ⟨areaIndex (3, 4, 5), true, ((mkRat (316497) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 114, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (305109) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [38, 39, 111], ⟨areaIndex (5, 7, 8), true, ((mkRat (309809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 93, 9, 118, 46], ⟨areaIndex (0, 1, 5), true, ((mkRat (47477) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [119, 9, 5, 8, 46], ⟨areaIndex (0, 4, 5), true, ((mkRat (306997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 8, 122, 3, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (197403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 2, 17, 8, 113], ⟨areaIndex (1, 3, 4), true, ((mkRat (141433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [26, 120, 36, 8, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (76397) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [26, 32, 121, 36, 64], ⟨areaIndex (4, 5, 9), true, ((mkRat (65647) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [32, 40, 129, 38, 110], ⟨areaIndex (4, 5, 6), true, ((mkRat (2042) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [122, 42, 101, 36, 65], ⟨areaIndex (3, 7, 9), true, ((mkRat (120071) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [127, 5, 8, 15, 2, 18, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (99741) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 2 3 7), [3, 36, 19, 128, 7, 26, 51], ⟨areaIndex (2, 4, 9), true, ((mkRat (63373) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 5, 124], ⟨areaIndex (0, 1, 2), true, ((mkRat (93977) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [132, 5, 125], ⟨areaIndex (0, 2, 4), true, ((mkRat (249869) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [32, 125, 57], ⟨areaIndex (0, 4, 7), true, ((mkRat (339029) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 27, 130], ⟨areaIndex (3, 4, 5), true, ((mkRat (19793) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 131, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (306071) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (9, 7, 3, 2, 5) false)) ⟨areaIndex (5, 7, 9), areaIndex (2, 5, 9), areaIndex (2, 7, 9), (mkRat (1023) 1000)⟩, [42, 103], ⟨areaIndex (2, 7, 9), true, ((mkRat (161381) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [135], ⟨areaIndex (0, 1, 3), true, ((mkRat (249869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [46, 18, 9, 5, 134, 140], ⟨areaIndex (0, 1, 5), true, ((mkRat (101181) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [46, 18, 9, 5, 135, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (154583) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 2, 4, true⟩, [46, 18, 9, 5, 47, 126], ⟨areaIndex (2, 4, 5), false, ((mkRat (246089) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 9, true⟩, [46, 18, 9, 5, 106, 60], ⟨areaIndex (3, 5, 9), false, ((mkRat (23577) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 4, 8, true⟩, [46, 18, 9, 5, 88, 117, 25], ⟨areaIndex (4, 5, 8), true, ((mkRat (188993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 132, 142, 5, 86, 19, 138], ⟨areaIndex (3, 5, 7), true, ((mkRat (141897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 7, 9, true⟩, [47, 132, 142, 5, 107, 63, 36], ⟨areaIndex (5, 7, 9), false, ((mkRat (56839) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 5, false⟩, [55, 36, 14, 128, 5, 143, 98], ⟨areaIndex (2, 5, 9), false, ((mkRat (214711) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [61, 36, 139, 133, 3, 50, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (833597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [64, 36, 131, 26, 8, 136], ⟨areaIndex (0, 4, 9), true, ((mkRat (152939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [64, 36, 131, 26, 137, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (131319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [144, 40, 30, 27, 31, 123, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (15901) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 4, false⟩, [65, 42, 36, 151, 132, 61], ⟨areaIndex (2, 4, 9), false, ((mkRat (58691) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [65, 42, 36, 151, 138, 146], ⟨areaIndex (3, 7, 9), true, ((mkRat (120487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [115, 43, 36, 34, 55, 13], ⟨areaIndex (0, 7, 9), false, ((mkRat (160609) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 9), 6, 4, 5, false⟩, [147, 43, 40, 38, 32, 151], ⟨areaIndex (4, 5, 6), true, ((mkRat (67519) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 5, 141], ⟨areaIndex (0, 1, 2), true, ((mkRat (194181) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [132, 5, 142], ⟨areaIndex (0, 2, 4), true, ((mkRat (501907) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 27, 156], ⟨areaIndex (3, 4, 5), true, ((mkRat (160519) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 154, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (306487) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [38, 39, 152], ⟨areaIndex (5, 7, 8), true, ((mkRat (39151) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 140, 9, 157, 46], ⟨areaIndex (0, 1, 5), true, ((mkRat (5131) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [158, 9, 5, 8, 46], ⟨areaIndex (0, 4, 5), true, ((mkRat (309667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 8, 160, 3, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (49467) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [133, 2, 17, 158, 113], ⟨areaIndex (1, 2, 4), true, ((mkRat (11937) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [26, 32, 159, 36, 64], ⟨areaIndex (4, 5, 9), true, ((mkRat (32971) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 7⟩), [132, 12, 32, 5, 95], ⟨areaIndex (2, 5, 7), true, ((mkRat (24089) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [32, 40, 166, 38, 147], ⟨areaIndex (4, 5, 6), true, ((mkRat (135131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 5, 6⟩), [167, 13, 7, 38, 57], ⟨areaIndex (2, 6, 7), true, ((mkRat (114421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [160, 42, 146, 36, 65], ⟨areaIndex (3, 7, 9), true, ((mkRat (120629) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 2 3 7), [3, 36, 19, 150, 7, 26, 51], ⟨areaIndex (2, 4, 9), true, ((mkRat (63381) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 5, 162], ⟨areaIndex (0, 1, 2), true, ((mkRat (9781) 25000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [132, 5, 163], ⟨areaIndex (0, 2, 4), true, ((mkRat (62801) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [32, 163, 57], ⟨areaIndex (0, 4, 7), true, ((mkRat (341699) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 27, 168], ⟨areaIndex (3, 4, 5), true, ((mkRat (321131) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 170, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (306629) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (9, 7, 3, 2, 5) false)) ⟨areaIndex (5, 7, 9), areaIndex (2, 5, 9), areaIndex (2, 7, 9), (mkRat (1023) 1000)⟩, [42, 148], ⟨areaIndex (2, 7, 9), true, ((mkRat (40471) 250000))⟩⟩,
    ⟨.relation (.contact 0), [173], ⟨areaIndex (0, 1, 3), true, ((mkRat (62801) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [46, 18, 9, 5, 172, 178], ⟨areaIndex (0, 1, 5), true, ((mkRat (206523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [46, 18, 9, 5, 173, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (309783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 1, 4, true⟩, [46, 18, 9, 5, 2, 165, 127], ⟨areaIndex (1, 4, 5), true, ((mkRat (104769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 2, 4, true⟩, [46, 18, 9, 5, 47, 164], ⟨areaIndex (2, 4, 5), false, ((mkRat (492071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 9, true⟩, [46, 18, 9, 5, 149, 60], ⟨areaIndex (3, 5, 9), false, ((mkRat (589339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 132, 180, 5, 86, 19, 176], ⟨areaIndex (3, 5, 7), true, ((mkRat (141949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 7, 9, true⟩, [47, 132, 180, 5, 155, 63, 36], ⟨areaIndex (5, 7, 9), false, ((mkRat (563523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 5, false⟩, [55, 36, 14, 150, 5, 182, 98], ⟨areaIndex (2, 5, 9), false, ((mkRat (429337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [61, 36, 177, 171, 3, 50, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (416797) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [64, 36, 170, 26, 8, 174], ⟨areaIndex (0, 4, 9), true, ((mkRat (76643) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [64, 36, 170, 26, 175, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (16487) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [183, 40, 30, 27, 31, 161, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (127749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [65, 42, 36, 189, 176, 184], ⟨areaIndex (3, 7, 9), true, ((mkRat (30171) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 9), 6, 4, 5, false⟩, [185, 43, 40, 38, 32, 189], ⟨areaIndex (4, 5, 6), true, ((mkRat (1363) 10000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 5, 179], ⟨areaIndex (0, 1, 2), true, ((mkRat (392523) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [132, 5, 180], ⟨areaIndex (0, 2, 4), true, ((mkRat (125631) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [23, 27, 192], ⟨areaIndex (3, 4, 5), true, ((mkRat (3223) 10000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 191, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (76671) 250000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [38, 39, 190], ⟨areaIndex (5, 7, 8), true, ((mkRat (313749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 178, 9, 193, 46], ⟨areaIndex (0, 1, 5), true, ((mkRat (206819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [194, 9, 5, 8, 46], ⟨areaIndex (0, 4, 5), true, ((mkRat (309809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 8, 196, 3, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (39587) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [35, 181, 32, 16, 66], ⟨areaIndex (1, 4, 7), true, ((mkRat (20757) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [26, 32, 195, 36, 64], ⟨areaIndex (4, 5, 9), true, ((mkRat (8253) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [32, 40, 202, 38, 185], ⟨areaIndex (4, 5, 6), true, ((mkRat (5453) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [196, 42, 184, 36, 65], ⟨areaIndex (3, 7, 9), true, ((mkRat (60351) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 2 3 7), [3, 36, 19, 188, 7, 26, 51], ⟨areaIndex (2, 4, 9), true, ((mkRat (126801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 5, 198], ⟨areaIndex (0, 1, 2), true, ((mkRat (392819) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [132, 5, 199], ⟨areaIndex (0, 2, 4), true, ((mkRat (10051) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 27, 203], ⟨areaIndex (3, 4, 5), true, ((mkRat (12893) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 204, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (153351) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (9, 7, 3, 2, 5) false)) ⟨areaIndex (5, 7, 9), areaIndex (2, 5, 9), areaIndex (2, 7, 9), (mkRat (1023) 1000)⟩, [42, 186], ⟨areaIndex (2, 7, 9), true, ((mkRat (40477) 250000))⟩⟩,
    ⟨.relation (.contact 0), [207], ⟨areaIndex (0, 1, 3), true, ((mkRat (10051) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [46, 18, 9, 5, 206, 211], ⟨areaIndex (0, 1, 5), true, ((mkRat (5173) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [46, 18, 9, 5, 207, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (61963) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 2, 4, true⟩, [46, 18, 9, 5, 47, 200], ⟨areaIndex (2, 4, 5), false, ((mkRat (98411) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 9, true⟩, [46, 18, 9, 5, 187, 60], ⟨areaIndex (3, 5, 9), false, ((mkRat (589337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 132, 213, 5, 86, 19, 209], ⟨areaIndex (3, 5, 7), true, ((mkRat (35489) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 7, 9, true⟩, [47, 132, 213, 5, 155, 63, 36], ⟨areaIndex (5, 7, 9), false, ((mkRat (281761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 5, false⟩, [55, 36, 14, 188, 5, 214, 98], ⟨areaIndex (2, 5, 9), false, ((mkRat (429311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [61, 36, 210, 205, 3, 50, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (833587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [64, 36, 204, 26, 208, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (132051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [215, 40, 30, 27, 31, 197, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (25567) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [65, 42, 36, 220, 209, 216], ⟨areaIndex (3, 7, 9), true, ((mkRat (120709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 9), 6, 4, 5, false⟩, [217, 43, 40, 38, 32, 220], ⟨areaIndex (4, 5, 6), true, ((mkRat (68163) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 7, 3, 2, 5), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 5, 7) true [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (11021383889) 12500000000))⟩, ⟨.seed (.cost (2, 4, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 5, 7) false .box), ((mkRat (599416693) 781250000))⟩⟩) ⟨areaIndex (4, 5, 7), areaIndex (2, 4, 5), areaIndex (2, 4, 7), (mkRat (20164) 15625)⟩, [32, 214], ⟨areaIndex (2, 4, 7), true, ((mkRat (429383) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 5, 212], ⟨areaIndex (0, 1, 2), true, ((mkRat (9823) 25000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [132, 5, 213], ⟨areaIndex (0, 2, 4), true, ((mkRat (125639) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 222, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (306709) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [38, 39, 221], ⟨areaIndex (5, 7, 8), true, ((mkRat (62767) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 211, 9, 225, 46], ⟨areaIndex (0, 1, 5), true, ((mkRat (6467) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [226, 9, 5, 8, 46], ⟨areaIndex (0, 4, 5), true, ((mkRat (309817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 8, 227, 3, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (197943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [224, 2, 201, 226, 55], ⟨areaIndex (1, 2, 4), true, ((mkRat (47827) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [227, 42, 216, 36, 65], ⟨areaIndex (3, 7, 9), true, ((mkRat (15089) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 5, 229], ⟨areaIndex (0, 1, 2), true, ((mkRat (24559) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [132, 5, 230], ⟨areaIndex (0, 2, 4), true, ((mkRat (251279) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [32, 230, 57], ⟨areaIndex (0, 4, 7), true, ((mkRat (341849) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 233, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (38339) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (9, 7, 3, 2, 5) false)) ⟨areaIndex (5, 7, 9), areaIndex (2, 5, 9), areaIndex (2, 7, 9), (mkRat (1023) 1000)⟩, [42, 218], ⟨areaIndex (2, 7, 9), true, ((mkRat (32383) 200000))⟩⟩,
    ⟨.relation (.contact 0), [235], ⟨areaIndex (0, 1, 3), true, ((mkRat (251279) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [46, 18, 9, 5, 234, 239], ⟨areaIndex (0, 1, 5), true, ((mkRat (206951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 1, 4, true⟩, [46, 18, 9, 5, 2, 232, 127], ⟨areaIndex (1, 4, 5), true, ((mkRat (52403) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 2, 4, true⟩, [46, 18, 9, 5, 47, 231], ⟨areaIndex (2, 4, 5), false, ((mkRat (492053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 9, true⟩, [46, 18, 9, 5, 219, 60], ⟨areaIndex (3, 5, 9), false, ((mkRat (589333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 132, 230, 5, 86, 19, 237], ⟨areaIndex (3, 5, 7), true, ((mkRat (141957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [64, 36, 233, 26, 8, 236], ⟨areaIndex (0, 4, 9), true, ((mkRat (30661) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [243, 40, 30, 27, 25, 145, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (11) 80))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [243, 40, 30, 27, 31, 228, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (15981) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [65, 42, 36, 220, 231, 18, 19], ⟨areaIndex (2, 3, 9), true, ((mkRat (64391) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [65, 42, 36, 220, 237, 244], ⟨areaIndex (3, 7, 9), true, ((mkRat (120713) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 7, 3, 2, 5), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 5, 7) true [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (11021383889) 12500000000))⟩, ⟨.seed (.cost (2, 4, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 5, 7) false .box), ((mkRat (599416693) 781250000))⟩⟩) ⟨areaIndex (4, 5, 7), areaIndex (2, 4, 5), areaIndex (2, 4, 7), (mkRat (20164) 15625)⟩, [32, 242], ⟨areaIndex (2, 4, 7), true, ((mkRat (53673) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 5, 240], ⟨areaIndex (0, 1, 2), true, ((mkRat (392951) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 249, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (306713) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [38, 39, 247], ⟨areaIndex (5, 7, 8), true, ((mkRat (39231) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 239, 9, 251, 46], ⟨areaIndex (0, 1, 5), true, ((mkRat (206953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [35, 241, 32, 16, 66], ⟨areaIndex (1, 4, 7), true, ((mkRat (103789) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 2 3 7), [3, 36, 19, 245, 7, 26, 51], ⟨areaIndex (2, 4, 9), true, ((mkRat (31701) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [239, 33, 127, 13, 2, 29, 50], ⟨areaIndex (1, 6, 7), true, ((mkRat (163429) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 5, 254], ⟨areaIndex (0, 1, 2), true, ((mkRat (392953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [61, 36, 238, 256, 47, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (109697) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [243, 40, 30, 27, 31, 253, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (127851) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [38, 39, 260], ⟨areaIndex (5, 7, 8), true, ((mkRat (313851) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 7, 3, 2, 5) false)) ⟨areaIndex (5, 7, 8), areaIndex (2, 5, 8), areaIndex (2, 7, 8), (mkRat (1023) 1000)⟩, [261, 99], ⟨areaIndex (2, 7, 8), true, ((mkRat (155451) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-279) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 7 (0, 2, 7) true, [((mkRat (-347) 500), []), (1, [1, 9])]⟩,
    ⟨.endpoint 258 (0, 1, 2) false, [((mkRat (-392953) 1000000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 239 (0, 1, 3) false, [((mkRat (-251279) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 262 (2, 7, 8) true, [((mkRat (-155451) 1000000), []), (1, [1, 9]), (-1, [1, 11]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 250 (2, 4, 7) false, [((mkRat (-53673) 125000), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 31 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 252 (3, 4, 7) false, [((mkRat (-1306713) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 25 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 35 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 254 (0, 1, 5) false, [((mkRat (-206953) 1000000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 15 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 68 (0, 2, 5) true, [((mkRat (108211) 500000), []), (-1, [1, 5])]⟩,
    ⟨.endpoint 18 (2, 3, 5) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 261 (5, 7, 8) true, [((mkRat (-313851) 1000000), []), (1, [4, 9]), (-1, [4, 11]), (-1, [5, 8]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 104 (0, 2, 6) true, [((mkRat (83087) 125000), []), (-1, [1, 7])]⟩,
    ⟨.endpoint 29 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 246 (4, 6, 8) true, [((mkRat (-11) 80), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 249 (3, 7, 9) true, [((mkRat (-120713) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 37 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 26 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 36 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 223 (4, 5, 6) true, [((mkRat (-68163) 500000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 39 (5, 6, 8) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 9 (0, 3, 5) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 13 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 257 (1, 6, 7) true, [((mkRat (-163429) 1000000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 33 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 32 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 28 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 169 (2, 6, 7) false, [((mkRat (-114421) 1000000), []), (-1, [1, 7]), (1, [1, 9]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 42 (5, 7, 9) true, [((mkRat (-279) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [5, 6] false), [((mkRat (-93) 125), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.relation (.quad (1, 6, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 9]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 10]), (-1, [4, 11]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 9, 5) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 12]), (-1, [4, 13]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.pentagon ⟨⟨(0, 2, 3, 9, 4), true, ((mkRat (2641) 5000), (mkRat (897) 2500), (mkRat (3049) 10000)), ⟨.record 3, (mkRat (279) 1000)⟩, ⟨.record 248, (mkRat (64391) 500000)⟩, ⟨.record 26, (mkRat (93) 1000)⟩, ⟨.record 235, (mkRat (251279) 500000)⟩, ⟨.record 259, (mkRat (109697) 125000)⟩, ⟨.record 245, (mkRat (30661) 200000)⟩, ⟨.record 153, (mkRat (58691) 125000)⟩⟩, false, ⟨.record 113, (mkRat (612221) 1000000)⟩⟩, [((mkRat (-80840461) 100000000), [1]), ((mkRat (142062561) 100000000), [1, 13])]⟩,
    ⟨.pentagon ⟨⟨(5, 6, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (927) 2500), (mkRat (491) 1250)), ⟨.record 39, (mkRat (93) 1000)⟩, ⟨.record 246, (mkRat (11) 80)⟩, ⟨.record 88, (mkRat (154313) 1000000)⟩, ⟨.record 11, (mkRat (93) 1000)⟩, ⟨.record 69, (mkRat (446259) 1000000)⟩, ⟨.record 230, (mkRat (309817) 1000000)⟩, ⟨.record 112, (mkRat (393273) 500000)⟩⟩, false, ⟨.record 95, (mkRat (766901) 1000000)⟩⟩, [((mkRat (4566769) 4000000), [3, 5]), ((mkRat (-4566769) 4000000), [3, 7]), ((mkRat (-4566769) 4000000), [4]), ((mkRat (766901) 1000000), [4, 7]), ((mkRat (-766901) 1000000), [5, 6]), ((mkRat (4566769) 4000000), [6])]⟩,
    ⟨.endpoint 19 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 255 (1, 4, 7) false, [((mkRat (-103789) 1000000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 16 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 5 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 105 (2, 3, 6) true, [((mkRat (-119131) 1000000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 6 (0, 2, 6) true, [((mkRat (-279) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 38 (5, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 9]), (1, [5, 6]), (-1, [5, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.relation (.quad (0, 2, 3, 6) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.relation (.quad (4, 5, 7, 8) [6, 9] false), [((mkRat (-93) 125), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.quad (4, 6, 7, 8) [9] false), [((mkRat (-449) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (693303) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (279) 1000))⟩,
    ⟨1, 1, true, ((mkRat (157341) 200000))⟩,
    ⟨1, 9, true, ((mkRat (347) 500))⟩,
    ⟨2, 0, true, ((mkRat (392953) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (251279) 500000))⟩,
    ⟨4, 10, false, ((mkRat (435027) 500000))⟩,
    ⟨5, 8, true, ((mkRat (60413) 100000))⟩,
    ⟨6, 10, false, ((mkRat (845813) 1000000))⟩,
    ⟨7, 8, true, ((mkRat (666639) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (239981) 500000))⟩,
    ⟨8, 11, true, ((mkRat (28367) 40000))⟩,
    ⟨9, 9, false, ((mkRat (54779) 62500))⟩,
    ⟨9, 11, true, ((mkRat (23767) 31250))⟩,
    ⟨10, 4, true, ((mkRat (206953) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (700047) 1000000))⟩,
    ⟨12, 5, false, ((mkRat (2751) 10000))⟩,
    ⟨13, 4, false, ((mkRat (768899) 1000000))⟩,
    ⟨14, 8, true, ((mkRat (733887) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (52807) 62500))⟩,
    ⟨16, 6, false, ((mkRat (873101) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (102169) 125000))⟩,
    ⟨18, 12, false, ((mkRat (398979) 500000))⟩,
    ⟨19, 13, false, ((mkRat (54779) 62500))⟩,
    ⟨20, 12, true, ((mkRat (23587) 62500))⟩,
    ⟨20, 13, true, ((mkRat (8471) 15625))⟩,
    ⟨21, 13, false, ((mkRat (85873) 100000))⟩,
    ⟨22, 6, true, ((mkRat (266251) 1000000))⟩,
    ⟨23, 6, true, ((mkRat (67343) 200000))⟩,
    ⟨24, 4, true, ((mkRat (231101) 500000))⟩,
    ⟨24, 5, false, ((mkRat (108211) 500000))⟩,
    ⟨25, 6, true, ((mkRat (169861) 500000))⟩,
    ⟨26, 7, false, ((mkRat (198651) 250000))⟩,
    ⟨27, 7, false, ((mkRat (658789) 1000000))⟩,
    ⟨28, 3, false, ((mkRat (19899) 100000))⟩,
    ⟨28, 5, false, ((mkRat (92277) 500000))⟩,
    ⟨28, 8, true, ((mkRat (454223) 500000))⟩,
    ⟨29, 13, true, ((mkRat (281493) 500000))⟩,
    ⟨30, 6, false, ((mkRat (217363) 250000))⟩,
    ⟨31, 12, false, ((mkRat (683181) 1000000))⟩,
    ⟨32, 0, true, ((mkRat (157341) 200000))⟩,
    ⟨33, 9, true, ((mkRat (176789) 250000))⟩,
    ⟨34, 7, false, ((mkRat (310347) 500000))⟩,
    ⟨35, 4, false, ((mkRat (711911) 1000000))⟩,
    ⟨36, 4, false, ((mkRat (175369) 250000))⟩,
    ⟨37, 11, true, ((mkRat (795039) 1000000))⟩,
    ⟨38, 13, true, ((mkRat (71131) 125000))⟩,
    ⟨39, 6, true, ((mkRat (84949) 250000))⟩,
    ⟨1, 1, true, ((mkRat (395909) 500000))⟩,
    ⟨40, 1, false, ((mkRat (110887) 125000))⟩,
    ⟨6, 10, false, ((mkRat (844343) 1000000))⟩,
    ⟨9, 9, false, ((mkRat (438111) 500000))⟩,
    ⟨9, 11, true, ((mkRat (13191) 15625))⟩,
    ⟨41, 0, false, ((mkRat (943177) 1000000))⟩,
    ⟨42, 0, false, ((mkRat (451963) 500000))⟩,
    ⟨11, 4, false, ((mkRat (43309) 62500))⟩,
    ⟨43, 5, true, ((mkRat (26209) 250000))⟩,
    ⟨14, 10, false, ((mkRat (185101) 250000))⟩,
    ⟨44, 6, false, ((mkRat (82797) 100000))⟩,
    ⟨45, 7, true, ((mkRat (314509) 1000000))⟩,
    ⟨19, 13, false, ((mkRat (17127) 20000))⟩,
    ⟨20, 12, true, ((mkRat (80539) 200000))⟩,
    ⟨20, 13, true, ((mkRat (79173) 125000))⟩,
    ⟨21, 13, false, ((mkRat (855201) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (100433) 250000))⟩,
    ⟨23, 6, true, ((mkRat (570253) 1000000))⟩,
    ⟨46, 6, false, ((mkRat (10019) 12500))⟩,
    ⟨24, 2, true, ((mkRat (571) 2000))⟩,
    ⟨24, 4, true, ((mkRat (245807) 500000))⟩,
    ⟨28, 3, false, ((mkRat (90949) 500000))⟩,
    ⟨28, 5, false, ((mkRat (90221) 500000))⟩,
    ⟨28, 8, true, ((mkRat (461697) 500000))⟩,
    ⟨31, 12, false, ((mkRat (165437) 250000))⟩,
    ⟨32, 0, true, ((mkRat (395909) 500000))⟩,
    ⟨47, 7, true, ((mkRat (64299) 200000))⟩,
    ⟨33, 9, true, ((mkRat (754363) 1000000))⟩,
    ⟨34, 7, false, ((mkRat (305401) 500000))⟩,
    ⟨35, 4, false, ((mkRat (336079) 500000))⟩,
    ⟨36, 4, false, ((mkRat (128707) 200000))⟩,
    ⟨48, 11, true, ((mkRat (53609) 62500))⟩,
    ⟨49, 7, false, ((mkRat (551043) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (314509) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (198009) 250000))⟩,
    ⟨1, 9, true, ((mkRat (782327) 1000000))⟩,
    ⟨50, 3, true, ((mkRat (25721) 250000))⟩,
    ⟨40, 1, false, ((mkRat (54833) 62500))⟩,
    ⟨8, 10, true, ((mkRat (509891) 1000000))⟩,
    ⟨9, 9, false, ((mkRat (854123) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (53013) 100000))⟩,
    ⟨9, 11, true, ((mkRat (118027) 125000))⟩,
    ⟨42, 0, false, ((mkRat (1381) 1600))⟩,
    ⟨43, 5, true, ((mkRat (106003) 1000000))⟩,
    ⟨14, 10, false, ((mkRat (699569) 1000000))⟩,
    ⟨44, 6, false, ((mkRat (78077) 100000))⟩,
    ⟨19, 13, false, ((mkRat (844139) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (442531) 1000000))⟩,
    ⟨20, 13, true, ((mkRat (338317) 500000))⟩,
    ⟨21, 13, false, ((mkRat (420553) 500000))⟩,
    ⟨23, 6, true, ((mkRat (24197) 40000))⟩,
    ⟨46, 6, false, ((mkRat (740591) 1000000))⟩,
    ⟨24, 4, true, ((mkRat (247257) 500000))⟩,
    ⟨24, 5, false, ((mkRat (165973) 1000000))⟩,
    ⟨28, 3, false, ((mkRat (170907) 1000000))⟩,
    ⟨28, 5, false, ((mkRat (162729) 1000000))⟩,
    ⟨28, 8, true, ((mkRat (235769) 250000))⟩,
    ⟨31, 12, false, ((mkRat (39463) 62500))⟩,
    ⟨32, 0, true, ((mkRat (198009) 250000))⟩,
    ⟨32, 1, false, ((mkRat (1381) 1600))⟩,
    ⟨51, 2, false, ((mkRat (197919) 500000))⟩,
    ⟨47, 7, true, ((mkRat (173397) 500000))⟩,
    ⟨36, 4, false, ((mkRat (611111) 1000000))⟩,
    ⟨49, 7, false, ((mkRat (65309) 125000))⟩],
    [((mkRat (198009) 250000), (mkRat (1381) 1600)), ((mkRat (198009) 250000), (mkRat (1381) 1600)), ((mkRat (314509) 1000000), (mkRat (197919) 500000)), ((mkRat (25721) 250000), (mkRat (170907) 1000000)), ((mkRat (247257) 500000), (mkRat (611111) 1000000)), ((mkRat (106003) 1000000), (mkRat (162729) 1000000)), ((mkRat (24197) 40000), (mkRat (740591) 1000000)), ((mkRat (173397) 500000), (mkRat (65309) 125000)), ((mkRat (235769) 250000), 1), ((mkRat (782327) 1000000), (mkRat (854123) 1000000)), ((mkRat (53013) 100000), (mkRat (699569) 1000000)), ((mkRat (118027) 125000), 1), ((mkRat (442531) 1000000), (mkRat (39463) 62500)), ((mkRat (338317) 500000), (mkRat (420553) 500000))]⟩⟩

def bittt_node_rpmppmpmpEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-26819969871) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-13334335003) 31250000000)),
    .box (0, 4, 5) false ((mkRat (-466702474797) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-64453859737) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-149390048429) 500000000000)),
    .box (0, 5, 7) true ((mkRat (-112071327039) 500000000000)),
    .box (0, 5, 8) true ((mkRat (-353087867223) 1000000000000)),
    .box (0, 5, 9) true ((mkRat (-57964148361) 250000000000)),
    .box (0, 6, 8) true ((mkRat (-12854665577) 62500000000)),
    .box (0, 6, 9) true ((mkRat (-39709910937) 500000000000)),
    .box (0, 7, 9) true ((mkRat (-98817191) 1000000000)),
    .box (1, 2, 9) true ((mkRat (-8839781) 40000000)),
    .box (1, 3, 5) false ((mkRat (-337484997503) 1000000000000)),
    .box (1, 3, 6) false ((mkRat (84088198457) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-20297983397) 1000000000000)),
    .box (1, 5, 6) true ((mkRat (-108151496559) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-587551051633) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-40886966043) 100000000000)),
    .box (1, 5, 9) true ((mkRat (-7839209631) 40000000000)),
    .box (1, 6, 7) true ((mkRat (-49405788169) 200000000000)),
    .box (1, 6, 8) true ((mkRat (-45928869613) 200000000000)),
    .box (1, 6, 9) true ((mkRat (-6317978281) 500000000000)),
    .box (1, 7, 9) false ((mkRat (3450021267) 62500000000)),
    .box (1, 8, 9) false ((mkRat (-132066067) 4000000000)),
    .box (2, 4, 5) true ((mkRat (-1074687253) 15625000000)),
    .box (2, 4, 6) false ((mkRat (4535737727) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-11946058553) 250000000000)),
    .box (2, 5, 6) false ((mkRat (-32295318531) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-31510641119) 200000000000)),
    .box (2, 5, 8) false ((mkRat (-64106289163) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-13109081461) 200000000000)),
    .box (2, 6, 7) false ((mkRat (-3705063131) 40000000000)),
    .box (2, 6, 8) false ((mkRat (11032919939) 125000000000)),
    .box (2, 7, 9) true ((mkRat (-56965605179) 250000000000)),
    .box (2, 8, 9) true ((mkRat (17155795097) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-392419645039) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-283291342021) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (-48780147043) 250000000000)),
    .box (3, 6, 8) false ((mkRat (-65636088353) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (10997220761) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-550694185507) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-1063448643) 12500000000)),
    .box (4, 6, 7) true ((mkRat (-2447274929) 10000000000)),
    .box (4, 6, 9) true ((mkRat (6813546359) 125000000000)),
    .box (5, 7, 9) true ((mkRat (-67935282187) 500000000000)),
    .box (6, 7, 9) true ((mkRat (-43346921029) 1000000000000)),
    .box (6, 8, 9) true ((mkRat (27135460269) 500000000000))],
   .capacity (2, 4, 8) false [6, 9] ((mkRat (119337) 200000))⟩

def bittt_node_rpmppmpmpStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rpmppmpmpStage0Facts0 : List SFact := (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmppmpmpStage0SignData1 : List SignStep := (bittt_node_rpmppmpmpStage0.signs.drop 0).take 8
def bittt_node_rpmppmpmpStage0Facts1 : List SFact := bittt_node_rpmppmpmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmpStage0Facts0
theorem bittt_node_rpmppmpmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts0 bittt_node_rpmppmpmpStage0SignData1 = some bittt_node_rpmppmpmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0SignData2 : List SignStep := (bittt_node_rpmppmpmpStage0.signs.drop 8).take 8
def bittt_node_rpmppmpmpStage0Facts2 : List SFact := bittt_node_rpmppmpmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmpStage0Facts1
theorem bittt_node_rpmppmpmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts1 bittt_node_rpmppmpmpStage0SignData2 = some bittt_node_rpmppmpmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0SignData3 : List SignStep := (bittt_node_rpmppmpmpStage0.signs.drop 16).take 8
def bittt_node_rpmppmpmpStage0Facts3 : List SFact := bittt_node_rpmppmpmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmpStage0Facts2
theorem bittt_node_rpmppmpmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts2 bittt_node_rpmppmpmpStage0SignData3 = some bittt_node_rpmppmpmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0SignData4 : List SignStep := (bittt_node_rpmppmpmpStage0.signs.drop 24).take 8
def bittt_node_rpmppmpmpStage0Facts4 : List SFact := bittt_node_rpmppmpmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmpStage0Facts3
theorem bittt_node_rpmppmpmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts3 bittt_node_rpmppmpmpStage0SignData4 = some bittt_node_rpmppmpmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0SignData5 : List SignStep := (bittt_node_rpmppmpmpStage0.signs.drop 32).take 8
def bittt_node_rpmppmpmpStage0Facts5 : List SFact := bittt_node_rpmppmpmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmpStage0Facts4
theorem bittt_node_rpmppmpmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts4 bittt_node_rpmppmpmpStage0SignData5 = some bittt_node_rpmppmpmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts0 bittt_node_rpmppmpmpStage0.signs = some bittt_node_rpmppmpmpStage0Facts5 := by
  let chunks := bittt_node_rpmppmpmpStage0SignData1 ++ (bittt_node_rpmppmpmpStage0SignData2 ++ (bittt_node_rpmppmpmpStage0SignData3 ++ (bittt_node_rpmppmpmpStage0SignData4 ++ (bittt_node_rpmppmpmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmppmpmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts0 steps = some bittt_node_rpmppmpmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmppmpmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmppmpmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmppmpmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmppmpmpStage0Signs4_checked (bittt_node_rpmppmpmpStage0Signs5_checked)))))

theorem bittt_node_rpmppmpmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmppmpmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmppmpmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmppmpmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmppmpmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmppmpmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Seeds5_checked :
    (listSlice bittt_node_rpmppmpmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Seeds6_checked :
    (listSlice bittt_node_rpmppmpmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Seeds7_checked :
    (listSlice bittt_node_rpmppmpmpStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Seeds8_checked :
    (listSlice bittt_node_rpmppmpmpStage0.area.seeds (64,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Seeds_checked : bittt_node_rpmppmpmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpmpStage0Seeds0_checked, bittt_node_rpmppmpmpStage0Seeds1_checked, bittt_node_rpmppmpmpStage0Seeds2_checked, bittt_node_rpmppmpmpStage0Seeds3_checked, bittt_node_rpmppmpmpStage0Seeds4_checked, bittt_node_rpmppmpmpStage0Seeds5_checked, bittt_node_rpmppmpmpStage0Seeds6_checked, bittt_node_rpmppmpmpStage0Seeds7_checked, bittt_node_rpmppmpmpStage0Seeds8_checked]

def bittt_node_rpmppmpmpStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (307607) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (279) 1000))⟩,
    ⟨24, true, ((mkRat (307607) 1000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨27, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (279) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨28, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨45, false, ((mkRat (805351) 1000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨57, false, ((mkRat (661967341) 1000000000))⟩,
    ⟨78, false, ((mkRat (839514031551) 1000000000000))⟩,
    ⟨238, false, ((mkRat (21367) 31250))⟩,
    ⟨239, false, ((mkRat (610259487129) 1000000000000))⟩,
    ⟨247, false, ((mkRat (11021383889) 12500000000))⟩,
    ⟨278, false, ((mkRat (655136549) 1000000000))⟩,
    ⟨279, false, ((mkRat (9507547761) 15625000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨457, false, ((mkRat (2557058603) 3125000000))⟩,
    ⟨458, false, ((mkRat (357881339) 500000000))⟩,
    ⟨579, false, ((mkRat (12600604947) 20000000000))⟩,
    ⟨25, false, ((mkRat (108211) 500000))⟩,
    ⟨456, false, ((mkRat (446259) 1000000))⟩,
    ⟨459, false, ((mkRat (446259) 1000000))⟩,
    ⟨15, true, ((mkRat (27113) 200000))⟩,
    ⟨45, true, ((mkRat (66191) 250000))⟩,
    ⟨234, true, ((mkRat (23573) 125000))⟩,
    ⟨345, true, ((mkRat (284249) 1000000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨49, true, ((mkRat (145139) 1000000))⟩,
    ⟨459, true, ((mkRat (1986) 15625))⟩,
    ⟨257, true, ((mkRat (112359) 1000000))⟩,
    ⟨456, true, ((mkRat (30301) 250000))⟩,
    ⟨279, true, ((mkRat (1079) 10000))⟩,
    ⟨678, true, ((mkRat (1057) 10000))⟩,
    ⟨379, true, ((mkRat (58143) 500000))⟩,
    ⟨245, true, ((mkRat (24571) 250000))⟩,
    ⟨249, true, ((mkRat (31471) 250000))⟩,
    ⟨12, true, ((mkRat (64313) 200000))⟩,
    ⟨37, true, ((mkRat (192289) 500000))⟩,
    ⟨24, true, ((mkRat (28503) 62500))⟩,
    ⟨48, true, ((mkRat (154313) 1000000))⟩,
    ⟨47, true, ((mkRat (331139) 1000000))⟩,
    ⟨345, true, ((mkRat (76801) 250000))⟩,
    ⟨347, true, ((mkRat (151143) 500000))⟩,
    ⟨578, true, ((mkRat (2917) 10000))⟩,
    ⟨13, true, ((mkRat (28503) 62500))⟩,
    ⟨15, true, ((mkRat (179707) 1000000))⟩,
    ⟨45, false, ((mkRat (766901) 1000000))⟩,
    ⟨45, true, ((mkRat (299069) 1000000))⟩,
    ⟨245, false, ((mkRat (61777) 125000))⟩,
    ⟨257, false, ((mkRat (113233) 250000))⟩,
    ⟨258, false, ((mkRat (258153) 500000))⟩,
    ⟨359, false, ((mkRat (299889) 500000))⟩,
    ⟨357, true, ((mkRat (141121) 1000000))⟩,
    ⟨578, false, ((mkRat (692697) 1000000))⟩,
    ⟨259, false, ((mkRat (107817) 250000))⟩,
    ⟨26, false, ((mkRat (83087) 125000))⟩,
    ⟨236, true, ((mkRat (119131) 1000000))⟩,
    ⟨39, false, ((mkRat (416879) 500000))⟩,
    ⟨79, false, ((mkRat (650543) 1000000))⟩,
    ⟨49, true, ((mkRat (75957) 500000))⟩,
    ⟨459, true, ((mkRat (65043) 500000))⟩,
    ⟨579, false, ((mkRat (58729) 100000))⟩,
    ⟨678, true, ((mkRat (123809) 1000000))⟩,
    ⟨46, false, ((mkRat (393273) 500000))⟩,
    ⟨49, false, ((mkRat (612221) 1000000))⟩,
    ⟨379, true, ((mkRat (119109) 1000000))⟩,
    ⟨467, false, ((mkRat (293029) 500000))⟩,
    ⟨456, true, ((mkRat (130497) 1000000))⟩,
    ⟨248, true, ((mkRat (89847) 500000))⟩,
    ⟨12, true, ((mkRat (365707) 1000000))⟩,
    ⟨24, true, ((mkRat (490353) 1000000))⟩,
    ⟨47, true, ((mkRat (168957) 500000))⟩,
    ⟨345, true, ((mkRat (316497) 1000000))⟩,
    ⟨347, true, ((mkRat (305109) 1000000))⟩,
    ⟨578, true, ((mkRat (309809) 1000000))⟩,
    ⟨15, true, ((mkRat (47477) 250000))⟩,
    ⟨45, true, ((mkRat (306997) 1000000))⟩,
    ⟨234, true, ((mkRat (197403) 1000000))⟩,
    ⟨134, true, ((mkRat (141433) 1000000))⟩,
    ⟨49, true, ((mkRat (76397) 500000))⟩,
    ⟨459, true, ((mkRat (65647) 500000))⟩,
    ⟨456, true, ((mkRat (2042) 15625))⟩,
    ⟨379, true, ((mkRat (120071) 1000000))⟩,
    ⟨245, true, ((mkRat (99741) 1000000))⟩,
    ⟨249, true, ((mkRat (63373) 500000))⟩,
    ⟨12, true, ((mkRat (93977) 250000))⟩,
    ⟨24, true, ((mkRat (249869) 500000))⟩,
    ⟨47, true, ((mkRat (339029) 1000000))⟩,
    ⟨345, true, ((mkRat (19793) 62500))⟩,
    ⟨347, true, ((mkRat (306071) 1000000))⟩,
    ⟨279, true, ((mkRat (161381) 1000000))⟩,
    ⟨13, true, ((mkRat (249869) 500000))⟩,
    ⟨15, true, ((mkRat (101181) 500000))⟩,
    ⟨45, true, ((mkRat (154583) 500000))⟩,
    ⟨245, false, ((mkRat (246089) 500000))⟩,
    ⟨359, false, ((mkRat (23577) 40000))⟩,
    ⟨458, true, ((mkRat (188993) 1000000))⟩,
    ⟨357, true, ((mkRat (141897) 1000000))⟩,
    ⟨579, false, ((mkRat (56839) 100000))⟩,
    ⟨259, false, ((mkRat (214711) 500000))⟩,
    ⟨39, false, ((mkRat (833597) 1000000))⟩,
    ⟨49, true, ((mkRat (152939) 1000000))⟩,
    ⟨459, true, ((mkRat (131319) 1000000))⟩,
    ⟨678, true, ((mkRat (15901) 125000))⟩,
    ⟨249, false, ((mkRat (58691) 125000))⟩,
    ⟨379, true, ((mkRat (120487) 1000000))⟩,
    ⟨79, false, ((mkRat (160609) 250000))⟩,
    ⟨456, true, ((mkRat (67519) 500000))⟩,
    ⟨12, true, ((mkRat (194181) 500000))⟩,
    ⟨24, true, ((mkRat (501907) 1000000))⟩,
    ⟨345, true, ((mkRat (160519) 500000))⟩,
    ⟨347, true, ((mkRat (306487) 1000000))⟩,
    ⟨578, true, ((mkRat (39151) 125000))⟩,
    ⟨15, true, ((mkRat (5131) 25000))⟩,
    ⟨45, true, ((mkRat (309667) 1000000))⟩,
    ⟨234, true, ((mkRat (49467) 250000))⟩,
    ⟨124, true, ((mkRat (11937) 125000))⟩,
    ⟨459, true, ((mkRat (32971) 250000))⟩,
    ⟨257, true, ((mkRat (24089) 200000))⟩,
    ⟨456, true, ((mkRat (135131) 1000000))⟩,
    ⟨267, true, ((mkRat (114421) 1000000))⟩,
    ⟨379, true, ((mkRat (120629) 1000000))⟩,
    ⟨249, true, ((mkRat (63381) 500000))⟩,
    ⟨12, true, ((mkRat (9781) 25000))⟩,
    ⟨24, true, ((mkRat (62801) 125000))⟩,
    ⟨47, true, ((mkRat (341699) 1000000))⟩,
    ⟨345, true, ((mkRat (321131) 1000000))⟩,
    ⟨347, true, ((mkRat (306629) 1000000))⟩,
    ⟨279, true, ((mkRat (40471) 250000))⟩,
    ⟨13, true, ((mkRat (62801) 125000))⟩,
    ⟨15, true, ((mkRat (206523) 1000000))⟩,
    ⟨45, true, ((mkRat (309783) 1000000))⟩,
    ⟨145, true, ((mkRat (104769) 1000000))⟩,
    ⟨245, false, ((mkRat (492071) 1000000))⟩,
    ⟨359, false, ((mkRat (589339) 1000000))⟩,
    ⟨357, true, ((mkRat (141949) 1000000))⟩,
    ⟨579, false, ((mkRat (563523) 1000000))⟩,
    ⟨259, false, ((mkRat (429337) 1000000))⟩,
    ⟨39, false, ((mkRat (416797) 500000))⟩,
    ⟨49, true, ((mkRat (76643) 500000))⟩,
    ⟨459, true, ((mkRat (16487) 125000))⟩,
    ⟨678, true, ((mkRat (127749) 1000000))⟩,
    ⟨379, true, ((mkRat (30171) 250000))⟩,
    ⟨456, true, ((mkRat (1363) 10000))⟩,
    ⟨12, true, ((mkRat (392523) 1000000))⟩,
    ⟨24, true, ((mkRat (125631) 250000))⟩,
    ⟨345, true, ((mkRat (3223) 10000))⟩,
    ⟨347, true, ((mkRat (76671) 250000))⟩,
    ⟨578, true, ((mkRat (313749) 1000000))⟩,
    ⟨15, true, ((mkRat (206819) 1000000))⟩,
    ⟨45, true, ((mkRat (309809) 1000000))⟩,
    ⟨234, true, ((mkRat (39587) 200000))⟩,
    ⟨147, true, ((mkRat (20757) 200000))⟩,
    ⟨459, true, ((mkRat (8253) 62500))⟩,
    ⟨456, true, ((mkRat (5453) 40000))⟩,
    ⟨379, true, ((mkRat (60351) 500000))⟩,
    ⟨249, true, ((mkRat (126801) 1000000))⟩,
    ⟨12, true, ((mkRat (392819) 1000000))⟩,
    ⟨24, true, ((mkRat (10051) 20000))⟩,
    ⟨345, true, ((mkRat (12893) 40000))⟩,
    ⟨347, true, ((mkRat (153351) 500000))⟩,
    ⟨279, true, ((mkRat (40477) 250000))⟩,
    ⟨13, true, ((mkRat (10051) 20000))⟩,
    ⟨15, true, ((mkRat (5173) 25000))⟩,
    ⟨45, true, ((mkRat (61963) 200000))⟩,
    ⟨245, false, ((mkRat (98411) 200000))⟩,
    ⟨359, false, ((mkRat (589337) 1000000))⟩,
    ⟨357, true, ((mkRat (35489) 250000))⟩,
    ⟨579, false, ((mkRat (281761) 500000))⟩,
    ⟨259, false, ((mkRat (429311) 1000000))⟩,
    ⟨39, false, ((mkRat (833587) 1000000))⟩,
    ⟨459, true, ((mkRat (132051) 1000000))⟩,
    ⟨678, true, ((mkRat (25567) 200000))⟩,
    ⟨379, true, ((mkRat (120709) 1000000))⟩,
    ⟨456, true, ((mkRat (68163) 500000))⟩,
    ⟨247, true, ((mkRat (429383) 1000000))⟩,
    ⟨12, true, ((mkRat (9823) 25000))⟩,
    ⟨24, true, ((mkRat (125639) 250000))⟩,
    ⟨347, true, ((mkRat (306709) 1000000))⟩,
    ⟨578, true, ((mkRat (62767) 200000))⟩,
    ⟨15, true, ((mkRat (6467) 31250))⟩,
    ⟨45, true, ((mkRat (309817) 1000000))⟩,
    ⟨234, true, ((mkRat (197943) 1000000))⟩,
    ⟨124, true, ((mkRat (47827) 500000))⟩,
    ⟨379, true, ((mkRat (15089) 125000))⟩,
    ⟨12, true, ((mkRat (24559) 62500))⟩,
    ⟨24, true, ((mkRat (251279) 500000))⟩,
    ⟨47, true, ((mkRat (341849) 1000000))⟩,
    ⟨347, true, ((mkRat (38339) 125000))⟩,
    ⟨279, true, ((mkRat (32383) 200000))⟩,
    ⟨13, true, ((mkRat (251279) 500000))⟩,
    ⟨15, true, ((mkRat (206951) 1000000))⟩,
    ⟨145, true, ((mkRat (52403) 500000))⟩,
    ⟨245, false, ((mkRat (492053) 1000000))⟩,
    ⟨359, false, ((mkRat (589333) 1000000))⟩,
    ⟨357, true, ((mkRat (141957) 1000000))⟩,
    ⟨49, true, ((mkRat (30661) 200000))⟩,
    ⟨468, true, ((mkRat (11) 80))⟩,
    ⟨678, true, ((mkRat (15981) 125000))⟩,
    ⟨239, true, ((mkRat (64391) 500000))⟩,
    ⟨379, true, ((mkRat (120713) 1000000))⟩,
    ⟨247, true, ((mkRat (53673) 125000))⟩,
    ⟨12, true, ((mkRat (392951) 1000000))⟩,
    ⟨347, true, ((mkRat (306713) 1000000))⟩,
    ⟨578, true, ((mkRat (39231) 125000))⟩,
    ⟨15, true, ((mkRat (206953) 1000000))⟩,
    ⟨147, true, ((mkRat (103789) 1000000))⟩,
    ⟨249, true, ((mkRat (31701) 250000))⟩,
    ⟨167, true, ((mkRat (163429) 1000000))⟩,
    ⟨12, true, ((mkRat (392953) 1000000))⟩,
    ⟨29, false, ((mkRat (109697) 125000))⟩,
    ⟨678, true, ((mkRat (127851) 1000000))⟩,
    ⟨578, true, ((mkRat (313851) 1000000))⟩,
    ⟨278, true, ((mkRat (155451) 1000000))⟩]
theorem bittt_node_rpmppmpmpStage0Records_eq : bittt_node_rpmppmpmpStage0Records = bittt_node_rpmppmpmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmppmpmpStage0Area0_checked :
    bittt_node_rpmppmpmpStage0.area.checkSlice .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Area1_checked :
    bittt_node_rpmppmpmpStage0.area.checkSlice .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Area2_checked :
    bittt_node_rpmppmpmpStage0.area.checkSlice .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Area3_checked :
    bittt_node_rpmppmpmpStage0.area.checkSlice .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Area4_checked :
    bittt_node_rpmppmpmpStage0.area.checkSlice .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Area5_checked :
    bittt_node_rpmppmpmpStage0.area.checkSlice .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Area6_checked :
    bittt_node_rpmppmpmpStage0.area.checkSlice .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Area7_checked :
    bittt_node_rpmppmpmpStage0.area.checkSlice .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Area8_checked :
    bittt_node_rpmppmpmpStage0.area.checkSlice .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Area9_checked :
    bittt_node_rpmppmpmpStage0.area.checkSlice .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Area10_checked :
    bittt_node_rpmppmpmpStage0.area.checkSlice .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Area11_checked :
    bittt_node_rpmppmpmpStage0.area.checkSlice .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Area12_checked :
    bittt_node_rpmppmpmpStage0.area.checkSlice .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Area13_checked :
    bittt_node_rpmppmpmpStage0.area.checkSlice .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Area14_checked :
    bittt_node_rpmppmpmpStage0.area.checkSlice .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Area15_checked :
    bittt_node_rpmppmpmpStage0.area.checkSlice .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Area16_checked :
    bittt_node_rpmppmpmpStage0.area.checkSlice .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records (192,3) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Area_checked :
    bittt_node_rpmppmpmpStage0.area.check .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmppmpmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 3)] bittt_node_rpmppmpmpStage0Records_eq (by decide +kernel) bittt_node_rpmppmpmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpmpStage0Area0_checked, bittt_node_rpmppmpmpStage0Area1_checked, bittt_node_rpmppmpmpStage0Area2_checked, bittt_node_rpmppmpmpStage0Area3_checked, bittt_node_rpmppmpmpStage0Area4_checked, bittt_node_rpmppmpmpStage0Area5_checked, bittt_node_rpmppmpmpStage0Area6_checked, bittt_node_rpmppmpmpStage0Area7_checked, bittt_node_rpmppmpmpStage0Area8_checked, bittt_node_rpmppmpmpStage0Area9_checked, bittt_node_rpmppmpmpStage0Area10_checked, bittt_node_rpmppmpmpStage0Area11_checked, bittt_node_rpmppmpmpStage0Area12_checked, bittt_node_rpmppmpmpStage0Area13_checked, bittt_node_rpmppmpmpStage0Area14_checked, bittt_node_rpmppmpmpStage0Area15_checked, bittt_node_rpmppmpmpStage0Area16_checked]

theorem bittt_node_rpmppmpmpStage0Factors0_checked :
    (listSlice bittt_node_rpmppmpmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Factors1_checked :
    (listSlice bittt_node_rpmppmpmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Factors2_checked :
    (listSlice bittt_node_rpmppmpmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Factors3_checked :
    (listSlice bittt_node_rpmppmpmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Factors4_checked :
    (listSlice bittt_node_rpmppmpmpStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Factors5_checked :
    (listSlice bittt_node_rpmppmpmpStage0.coordinate.factors (40,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Factors6_checked :
    (listSlice bittt_node_rpmppmpmpStage0.coordinate.factors (48,4)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Factors_checked : bittt_node_rpmppmpmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpmpStage0Factors0_checked, bittt_node_rpmppmpmpStage0Factors1_checked, bittt_node_rpmppmpmpStage0Factors2_checked, bittt_node_rpmppmpmpStage0Factors3_checked, bittt_node_rpmppmpmpStage0Factors4_checked, bittt_node_rpmppmpmpStage0Factors5_checked, bittt_node_rpmppmpmpStage0Factors6_checked]

def bittt_node_rpmppmpmpStage0CutData1 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmppmpmpStage0CutBox1 : Box := [((mkRat (392953) 1000000), 1), ((mkRat (157341) 200000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (347) 500), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmppmpmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0CutData1 = some bittt_node_rpmppmpmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData2 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmppmpmpStage0CutBox2 : Box := [((mkRat (251279) 500000), 1), ((mkRat (157341) 200000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (666639) 1000000), 1), ((mkRat (347) 500), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (845813) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmppmpmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox1 bittt_node_rpmppmpmpStage0CutData2 = some bittt_node_rpmppmpmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData3 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmppmpmpStage0CutBox3 : Box := [((mkRat (251279) 500000), 1), ((mkRat (157341) 200000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (206953) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (666639) 1000000), 1), ((mkRat (347) 500), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (23767) 31250), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmppmpmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox2 bittt_node_rpmppmpmpStage0CutData3 = some bittt_node_rpmppmpmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData4 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmppmpmpStage0CutBox4 : Box := [((mkRat (251279) 500000), 1), ((mkRat (157341) 200000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (206953) 1000000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (2751) 10000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (52807) 62500)), ((mkRat (733887) 1000000), 1), ((mkRat (347) 500), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (23767) 31250), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmppmpmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox3 bittt_node_rpmppmpmpStage0CutData4 = some bittt_node_rpmppmpmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData5 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmppmpmpStage0CutBox5 : Box := [((mkRat (251279) 500000), 1), ((mkRat (157341) 200000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (206953) 1000000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (2751) 10000)), ((mkRat (25237) 100000), (mkRat (873101) 1000000)), ((mkRat (279) 1000), (mkRat (102169) 125000)), ((mkRat (733887) 1000000), 1), ((mkRat (347) 500), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (23767) 31250), 1), ((mkRat (23587) 62500), (mkRat (398979) 500000)), ((mkRat (313381) 1000000), (mkRat (54779) 62500))]
theorem bittt_node_rpmppmpmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox4 bittt_node_rpmppmpmpStage0CutData5 = some bittt_node_rpmppmpmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData6 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmppmpmpStage0CutBox6 : Box := [((mkRat (251279) 500000), 1), ((mkRat (157341) 200000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (2751) 10000)), ((mkRat (67343) 200000), (mkRat (873101) 1000000)), ((mkRat (279) 1000), (mkRat (102169) 125000)), ((mkRat (733887) 1000000), 1), ((mkRat (347) 500), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (23767) 31250), 1), ((mkRat (23587) 62500), (mkRat (398979) 500000)), ((mkRat (8471) 15625), (mkRat (85873) 100000))]
theorem bittt_node_rpmppmpmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox5 bittt_node_rpmppmpmpStage0CutData6 = some bittt_node_rpmppmpmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData7 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmppmpmpStage0CutBox7 : Box := [((mkRat (251279) 500000), 1), ((mkRat (157341) 200000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (19899) 100000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (169861) 500000), (mkRat (873101) 1000000)), ((mkRat (279) 1000), (mkRat (658789) 1000000)), ((mkRat (733887) 1000000), 1), ((mkRat (347) 500), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (23767) 31250), 1), ((mkRat (23587) 62500), (mkRat (398979) 500000)), ((mkRat (8471) 15625), (mkRat (85873) 100000))]
theorem bittt_node_rpmppmpmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox6 bittt_node_rpmppmpmpStage0CutData7 = some bittt_node_rpmppmpmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData8 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmppmpmpStage0CutBox8 : Box := [((mkRat (251279) 500000), 1), ((mkRat (157341) 200000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (19899) 100000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (92277) 500000)), ((mkRat (169861) 500000), (mkRat (217363) 250000)), ((mkRat (279) 1000), (mkRat (658789) 1000000)), ((mkRat (454223) 500000), 1), ((mkRat (347) 500), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (23767) 31250), 1), ((mkRat (23587) 62500), (mkRat (683181) 1000000)), ((mkRat (281493) 500000), (mkRat (85873) 100000))]
theorem bittt_node_rpmppmpmpStage0Cut8_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox7 bittt_node_rpmppmpmpStage0CutData8 = some bittt_node_rpmppmpmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData9 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmppmpmpStage0CutBox9 : Box := [((mkRat (157341) 200000), 1), ((mkRat (157341) 200000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (19899) 100000)), ((mkRat (231101) 500000), (mkRat (175369) 250000)), ((mkRat (93) 1000), (mkRat (92277) 500000)), ((mkRat (169861) 500000), (mkRat (217363) 250000)), ((mkRat (279) 1000), (mkRat (310347) 500000)), ((mkRat (454223) 500000), 1), ((mkRat (176789) 250000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (23767) 31250), 1), ((mkRat (23587) 62500), (mkRat (683181) 1000000)), ((mkRat (281493) 500000), (mkRat (85873) 100000))]
theorem bittt_node_rpmppmpmpStage0Cut9_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox8 bittt_node_rpmppmpmpStage0CutData9 = some bittt_node_rpmppmpmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData10 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmppmpmpStage0CutBox10 : Box := [((mkRat (157341) 200000), 1), ((mkRat (395909) 500000), (mkRat (110887) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (19899) 100000)), ((mkRat (231101) 500000), (mkRat (175369) 250000)), ((mkRat (93) 1000), (mkRat (92277) 500000)), ((mkRat (84949) 250000), (mkRat (217363) 250000)), ((mkRat (279) 1000), (mkRat (310347) 500000)), ((mkRat (454223) 500000), 1), ((mkRat (176789) 250000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (795039) 1000000), 1), ((mkRat (23587) 62500), (mkRat (683181) 1000000)), ((mkRat (71131) 125000), (mkRat (85873) 100000))]
theorem bittt_node_rpmppmpmpStage0Cut10_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox9 bittt_node_rpmppmpmpStage0CutData10 = some bittt_node_rpmppmpmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData11 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmppmpmpStage0CutBox11 : Box := [((mkRat (157341) 200000), (mkRat (451963) 500000)), ((mkRat (395909) 500000), (mkRat (110887) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (19899) 100000)), ((mkRat (231101) 500000), (mkRat (175369) 250000)), ((mkRat (93) 1000), (mkRat (92277) 500000)), ((mkRat (84949) 250000), (mkRat (217363) 250000)), ((mkRat (279) 1000), (mkRat (310347) 500000)), ((mkRat (454223) 500000), 1), ((mkRat (176789) 250000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (13191) 15625), 1), ((mkRat (23587) 62500), (mkRat (683181) 1000000)), ((mkRat (71131) 125000), (mkRat (85873) 100000))]
theorem bittt_node_rpmppmpmpStage0Cut11_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox10 bittt_node_rpmppmpmpStage0CutData11 = some bittt_node_rpmppmpmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData12 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmppmpmpStage0CutBox12 : Box := [((mkRat (157341) 200000), (mkRat (451963) 500000)), ((mkRat (395909) 500000), (mkRat (110887) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (19899) 100000)), ((mkRat (231101) 500000), (mkRat (43309) 62500)), ((mkRat (26209) 250000), (mkRat (92277) 500000)), ((mkRat (84949) 250000), (mkRat (82797) 100000)), ((mkRat (314509) 1000000), (mkRat (310347) 500000)), ((mkRat (454223) 500000), 1), ((mkRat (176789) 250000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (185101) 250000)), ((mkRat (13191) 15625), 1), ((mkRat (23587) 62500), (mkRat (683181) 1000000)), ((mkRat (71131) 125000), (mkRat (85873) 100000))]
theorem bittt_node_rpmppmpmpStage0Cut12_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox11 bittt_node_rpmppmpmpStage0CutData12 = some bittt_node_rpmppmpmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData13 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmppmpmpStage0CutBox13 : Box := [((mkRat (157341) 200000), (mkRat (451963) 500000)), ((mkRat (395909) 500000), (mkRat (110887) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (19899) 100000)), ((mkRat (231101) 500000), (mkRat (43309) 62500)), ((mkRat (26209) 250000), (mkRat (92277) 500000)), ((mkRat (100433) 250000), (mkRat (82797) 100000)), ((mkRat (314509) 1000000), (mkRat (310347) 500000)), ((mkRat (454223) 500000), 1), ((mkRat (176789) 250000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (185101) 250000)), ((mkRat (13191) 15625), 1), ((mkRat (80539) 200000), (mkRat (683181) 1000000)), ((mkRat (79173) 125000), (mkRat (855201) 1000000))]
theorem bittt_node_rpmppmpmpStage0Cut13_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox12 bittt_node_rpmppmpmpStage0CutData13 = some bittt_node_rpmppmpmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData14 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmppmpmpStage0CutBox14 : Box := [((mkRat (157341) 200000), (mkRat (451963) 500000)), ((mkRat (395909) 500000), (mkRat (110887) 125000)), ((mkRat (571) 2000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (90949) 500000)), ((mkRat (245807) 500000), (mkRat (43309) 62500)), ((mkRat (26209) 250000), (mkRat (92277) 500000)), ((mkRat (570253) 1000000), (mkRat (10019) 12500)), ((mkRat (314509) 1000000), (mkRat (310347) 500000)), ((mkRat (454223) 500000), 1), ((mkRat (176789) 250000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (185101) 250000)), ((mkRat (13191) 15625), 1), ((mkRat (80539) 200000), (mkRat (683181) 1000000)), ((mkRat (79173) 125000), (mkRat (855201) 1000000))]
theorem bittt_node_rpmppmpmpStage0Cut14_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox13 bittt_node_rpmppmpmpStage0CutData14 = some bittt_node_rpmppmpmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData15 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmppmpmpStage0CutBox15 : Box := [((mkRat (395909) 500000), (mkRat (451963) 500000)), ((mkRat (395909) 500000), (mkRat (110887) 125000)), ((mkRat (571) 2000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (90949) 500000)), ((mkRat (245807) 500000), (mkRat (43309) 62500)), ((mkRat (26209) 250000), (mkRat (90221) 500000)), ((mkRat (570253) 1000000), (mkRat (10019) 12500)), ((mkRat (64299) 200000), (mkRat (310347) 500000)), ((mkRat (461697) 500000), 1), ((mkRat (176789) 250000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (185101) 250000)), ((mkRat (13191) 15625), 1), ((mkRat (80539) 200000), (mkRat (165437) 250000)), ((mkRat (79173) 125000), (mkRat (855201) 1000000))]
theorem bittt_node_rpmppmpmpStage0Cut15_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox14 bittt_node_rpmppmpmpStage0CutData15 = some bittt_node_rpmppmpmpStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData16 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmppmpmpStage0CutBox16 : Box := [((mkRat (395909) 500000), (mkRat (451963) 500000)), ((mkRat (395909) 500000), (mkRat (110887) 125000)), ((mkRat (571) 2000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (90949) 500000)), ((mkRat (245807) 500000), (mkRat (128707) 200000)), ((mkRat (26209) 250000), (mkRat (90221) 500000)), ((mkRat (570253) 1000000), (mkRat (10019) 12500)), ((mkRat (64299) 200000), (mkRat (305401) 500000)), ((mkRat (461697) 500000), 1), ((mkRat (754363) 1000000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (185101) 250000)), ((mkRat (53609) 62500), 1), ((mkRat (80539) 200000), (mkRat (165437) 250000)), ((mkRat (79173) 125000), (mkRat (855201) 1000000))]
theorem bittt_node_rpmppmpmpStage0Cut16_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox15 bittt_node_rpmppmpmpStage0CutData16 = some bittt_node_rpmppmpmpStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData17 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 80).take 5
def bittt_node_rpmppmpmpStage0CutBox17 : Box := [((mkRat (395909) 500000), (mkRat (451963) 500000)), ((mkRat (198009) 250000), (mkRat (110887) 125000)), ((mkRat (314509) 1000000), (mkRat (91249) 226750)), ((mkRat (25721) 250000), (mkRat (90949) 500000)), ((mkRat (245807) 500000), (mkRat (128707) 200000)), ((mkRat (26209) 250000), (mkRat (90221) 500000)), ((mkRat (570253) 1000000), (mkRat (10019) 12500)), ((mkRat (64299) 200000), (mkRat (551043) 1000000)), ((mkRat (461697) 500000), 1), ((mkRat (782327) 1000000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (185101) 250000)), ((mkRat (53609) 62500), 1), ((mkRat (80539) 200000), (mkRat (165437) 250000)), ((mkRat (79173) 125000), (mkRat (855201) 1000000))]
theorem bittt_node_rpmppmpmpStage0Cut17_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox16 bittt_node_rpmppmpmpStage0CutData17 = some bittt_node_rpmppmpmpStage0CutBox17 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData18 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 85).take 5
def bittt_node_rpmppmpmpStage0CutBox18 : Box := [((mkRat (395909) 500000), (mkRat (451963) 500000)), ((mkRat (198009) 250000), (mkRat (54833) 62500)), ((mkRat (314509) 1000000), (mkRat (91249) 226750)), ((mkRat (25721) 250000), (mkRat (90949) 500000)), ((mkRat (245807) 500000), (mkRat (128707) 200000)), ((mkRat (26209) 250000), (mkRat (90221) 500000)), ((mkRat (570253) 1000000), (mkRat (10019) 12500)), ((mkRat (64299) 200000), (mkRat (551043) 1000000)), ((mkRat (461697) 500000), 1), ((mkRat (782327) 1000000), (mkRat (854123) 1000000)), ((mkRat (53013) 100000), (mkRat (185101) 250000)), ((mkRat (118027) 125000), 1), ((mkRat (80539) 200000), (mkRat (165437) 250000)), ((mkRat (79173) 125000), (mkRat (855201) 1000000))]
theorem bittt_node_rpmppmpmpStage0Cut18_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox17 bittt_node_rpmppmpmpStage0CutData18 = some bittt_node_rpmppmpmpStage0CutBox18 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData19 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 90).take 5
def bittt_node_rpmppmpmpStage0CutBox19 : Box := [((mkRat (395909) 500000), (mkRat (1381) 1600)), ((mkRat (198009) 250000), (mkRat (54833) 62500)), ((mkRat (314509) 1000000), (mkRat (91249) 226750)), ((mkRat (25721) 250000), (mkRat (90949) 500000)), ((mkRat (245807) 500000), (mkRat (128707) 200000)), ((mkRat (106003) 1000000), (mkRat (90221) 500000)), ((mkRat (570253) 1000000), (mkRat (78077) 100000)), ((mkRat (64299) 200000), (mkRat (551043) 1000000)), ((mkRat (461697) 500000), 1), ((mkRat (782327) 1000000), (mkRat (854123) 1000000)), ((mkRat (53013) 100000), (mkRat (699569) 1000000)), ((mkRat (118027) 125000), 1), ((mkRat (80539) 200000), (mkRat (165437) 250000)), ((mkRat (79173) 125000), (mkRat (844139) 1000000))]
theorem bittt_node_rpmppmpmpStage0Cut19_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox18 bittt_node_rpmppmpmpStage0CutData19 = some bittt_node_rpmppmpmpStage0CutBox19 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData20 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 95).take 5
def bittt_node_rpmppmpmpStage0CutBox20 : Box := [((mkRat (395909) 500000), (mkRat (1381) 1600)), ((mkRat (198009) 250000), (mkRat (54833) 62500)), ((mkRat (314509) 1000000), (mkRat (91249) 226750)), ((mkRat (25721) 250000), (mkRat (90949) 500000)), ((mkRat (245807) 500000), (mkRat (128707) 200000)), ((mkRat (106003) 1000000), (mkRat (90221) 500000)), ((mkRat (24197) 40000), (mkRat (740591) 1000000)), ((mkRat (64299) 200000), (mkRat (551043) 1000000)), ((mkRat (461697) 500000), 1), ((mkRat (782327) 1000000), (mkRat (854123) 1000000)), ((mkRat (53013) 100000), (mkRat (699569) 1000000)), ((mkRat (118027) 125000), 1), ((mkRat (442531) 1000000), (mkRat (165437) 250000)), ((mkRat (338317) 500000), (mkRat (420553) 500000))]
theorem bittt_node_rpmppmpmpStage0Cut20_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox19 bittt_node_rpmppmpmpStage0CutData20 = some bittt_node_rpmppmpmpStage0CutBox20 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData21 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 100).take 5
def bittt_node_rpmppmpmpStage0CutBox21 : Box := [((mkRat (395909) 500000), (mkRat (1381) 1600)), ((mkRat (198009) 250000), (mkRat (54833) 62500)), ((mkRat (314509) 1000000), (mkRat (91249) 226750)), ((mkRat (25721) 250000), (mkRat (170907) 1000000)), ((mkRat (247257) 500000), (mkRat (128707) 200000)), ((mkRat (106003) 1000000), (mkRat (162729) 1000000)), ((mkRat (24197) 40000), (mkRat (740591) 1000000)), ((mkRat (64299) 200000), (mkRat (551043) 1000000)), ((mkRat (235769) 250000), 1), ((mkRat (782327) 1000000), (mkRat (854123) 1000000)), ((mkRat (53013) 100000), (mkRat (699569) 1000000)), ((mkRat (118027) 125000), 1), ((mkRat (442531) 1000000), (mkRat (165437) 250000)), ((mkRat (338317) 500000), (mkRat (420553) 500000))]
theorem bittt_node_rpmppmpmpStage0Cut21_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox20 bittt_node_rpmppmpmpStage0CutData21 = some bittt_node_rpmppmpmpStage0CutBox21 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData22 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 105).take 5
def bittt_node_rpmppmpmpStage0CutBox22 : Box := [((mkRat (198009) 250000), (mkRat (1381) 1600)), ((mkRat (198009) 250000), (mkRat (1381) 1600)), ((mkRat (314509) 1000000), (mkRat (197919) 500000)), ((mkRat (25721) 250000), (mkRat (170907) 1000000)), ((mkRat (247257) 500000), (mkRat (128707) 200000)), ((mkRat (106003) 1000000), (mkRat (162729) 1000000)), ((mkRat (24197) 40000), (mkRat (740591) 1000000)), ((mkRat (173397) 500000), (mkRat (551043) 1000000)), ((mkRat (235769) 250000), 1), ((mkRat (782327) 1000000), (mkRat (854123) 1000000)), ((mkRat (53013) 100000), (mkRat (699569) 1000000)), ((mkRat (118027) 125000), 1), ((mkRat (442531) 1000000), (mkRat (39463) 62500)), ((mkRat (338317) 500000), (mkRat (420553) 500000))]
theorem bittt_node_rpmppmpmpStage0Cut22_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox21 bittt_node_rpmppmpmpStage0CutData22 = some bittt_node_rpmppmpmpStage0CutBox22 := by
  decide +kernel

def bittt_node_rpmppmpmpStage0CutData23 : List Cut := (bittt_node_rpmppmpmpStage0.coordinate.updates.drop 110).take 2
def bittt_node_rpmppmpmpStage0CutBox23 : Box := [((mkRat (198009) 250000), (mkRat (1381) 1600)), ((mkRat (198009) 250000), (mkRat (1381) 1600)), ((mkRat (314509) 1000000), (mkRat (197919) 500000)), ((mkRat (25721) 250000), (mkRat (170907) 1000000)), ((mkRat (247257) 500000), (mkRat (611111) 1000000)), ((mkRat (106003) 1000000), (mkRat (162729) 1000000)), ((mkRat (24197) 40000), (mkRat (740591) 1000000)), ((mkRat (173397) 500000), (mkRat (65309) 125000)), ((mkRat (235769) 250000), 1), ((mkRat (782327) 1000000), (mkRat (854123) 1000000)), ((mkRat (53013) 100000), (mkRat (699569) 1000000)), ((mkRat (118027) 125000), 1), ((mkRat (442531) 1000000), (mkRat (39463) 62500)), ((mkRat (338317) 500000), (mkRat (420553) 500000))]
theorem bittt_node_rpmppmpmpStage0Cut23_checked : fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0CutBox22 bittt_node_rpmppmpmpStage0CutData23 = some bittt_node_rpmppmpmpStage0CutBox23 := by
  decide +kernel

theorem bittt_node_rpmppmpmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0.coordinate.updates = some bittt_node_rpmppmpmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmppmpmpStage0CutData1 ++ (bittt_node_rpmppmpmpStage0CutData2 ++ (bittt_node_rpmppmpmpStage0CutData3 ++ (bittt_node_rpmppmpmpStage0CutData4 ++ (bittt_node_rpmppmpmpStage0CutData5 ++ (bittt_node_rpmppmpmpStage0CutData6 ++ (bittt_node_rpmppmpmpStage0CutData7 ++ (bittt_node_rpmppmpmpStage0CutData8 ++ (bittt_node_rpmppmpmpStage0CutData9 ++ (bittt_node_rpmppmpmpStage0CutData10 ++ (bittt_node_rpmppmpmpStage0CutData11 ++ (bittt_node_rpmppmpmpStage0CutData12 ++ (bittt_node_rpmppmpmpStage0CutData13 ++ (bittt_node_rpmppmpmpStage0CutData14 ++ (bittt_node_rpmppmpmpStage0CutData15 ++ (bittt_node_rpmppmpmpStage0CutData16 ++ (bittt_node_rpmppmpmpStage0CutData17 ++ (bittt_node_rpmppmpmpStage0CutData18 ++ (bittt_node_rpmppmpmpStage0CutData19 ++ (bittt_node_rpmppmpmpStage0CutData20 ++ (bittt_node_rpmppmpmpStage0CutData21 ++ (bittt_node_rpmppmpmpStage0CutData22 ++ (bittt_node_rpmppmpmpStage0CutData23))))))))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmppmpmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmppmpmpStage0CutBox23 = bittt_node_rpmppmpmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0Input updates = some bittt_node_rpmppmpmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut16_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut17_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut18_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut19_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut20_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut21_checked (fastRefineBox_compose bittt_node_rpmppmpmpStage0Cut22_checked (bittt_node_rpmppmpmpStage0Cut23_checked))))))))))))))))))))))))

theorem bittt_node_rpmppmpmpStage0Coordinate_checked :
    bittt_node_rpmppmpmpStage0.coordinate.check .bittt bittt_node_rpmppmpmpStage0Input bittt_node_rpmppmpmpStage0Facts5 bittt_node_rpmppmpmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmppmpmpStage0Factors_checked bittt_node_rpmppmpmpStage0Cuts_checked

theorem bittt_node_rpmppmpmpStage0_checked : bittt_node_rpmppmpmpStage0.check .bittt bittt_node_rpmppmpmpStage0Input (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmppmpmpStage0Signs_checked bittt_node_rpmppmpmpStage0Area_checked (bittt_node_rpmppmpmpStage0Records_eq ▸ bittt_node_rpmppmpmpStage0Coordinate_checked)

def bittt_node_rpmppmpmpEndInput : Box := [((mkRat (198009) 250000), (mkRat (1381) 1600)), ((mkRat (198009) 250000), (mkRat (1381) 1600)), ((mkRat (314509) 1000000), (mkRat (197919) 500000)), ((mkRat (25721) 250000), (mkRat (170907) 1000000)), ((mkRat (247257) 500000), (mkRat (611111) 1000000)), ((mkRat (106003) 1000000), (mkRat (162729) 1000000)), ((mkRat (24197) 40000), (mkRat (740591) 1000000)), ((mkRat (173397) 500000), (mkRat (65309) 125000)), ((mkRat (235769) 250000), 1), ((mkRat (782327) 1000000), (mkRat (854123) 1000000)), ((mkRat (53013) 100000), (mkRat (699569) 1000000)), ((mkRat (118027) 125000), 1), ((mkRat (442531) 1000000), (mkRat (39463) 62500)), ((mkRat (338317) 500000), (mkRat (420553) 500000))]

def bittt_node_rpmppmpmpEndFacts0 : List SFact := (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmppmpmpEndSignData1 : List SignStep := (bittt_node_rpmppmpmpEnd.signs.drop 0).take 8
def bittt_node_rpmppmpmpEndFacts1 : List SFact := bittt_node_rpmppmpmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmpEndFacts0
theorem bittt_node_rpmppmpmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmppmpmpEndInput bittt_node_rpmppmpmpEndFacts0 bittt_node_rpmppmpmpEndSignData1 = some bittt_node_rpmppmpmpEndFacts1 := by
  decide +kernel

def bittt_node_rpmppmpmpEndSignData2 : List SignStep := (bittt_node_rpmppmpmpEnd.signs.drop 8).take 8
def bittt_node_rpmppmpmpEndFacts2 : List SFact := bittt_node_rpmppmpmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmpEndFacts1
theorem bittt_node_rpmppmpmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmppmpmpEndInput bittt_node_rpmppmpmpEndFacts1 bittt_node_rpmppmpmpEndSignData2 = some bittt_node_rpmppmpmpEndFacts2 := by
  decide +kernel

def bittt_node_rpmppmpmpEndSignData3 : List SignStep := (bittt_node_rpmppmpmpEnd.signs.drop 16).take 8
def bittt_node_rpmppmpmpEndFacts3 : List SFact := bittt_node_rpmppmpmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmpEndFacts2
theorem bittt_node_rpmppmpmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmppmpmpEndInput bittt_node_rpmppmpmpEndFacts2 bittt_node_rpmppmpmpEndSignData3 = some bittt_node_rpmppmpmpEndFacts3 := by
  decide +kernel

def bittt_node_rpmppmpmpEndSignData4 : List SignStep := (bittt_node_rpmppmpmpEnd.signs.drop 24).take 8
def bittt_node_rpmppmpmpEndFacts4 : List SFact := bittt_node_rpmppmpmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmpEndFacts3
theorem bittt_node_rpmppmpmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmppmpmpEndInput bittt_node_rpmppmpmpEndFacts3 bittt_node_rpmppmpmpEndSignData4 = some bittt_node_rpmppmpmpEndFacts4 := by
  decide +kernel

def bittt_node_rpmppmpmpEndSignData5 : List SignStep := (bittt_node_rpmppmpmpEnd.signs.drop 32).take 8
def bittt_node_rpmppmpmpEndFacts5 : List SFact := bittt_node_rpmppmpmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmpEndFacts4
theorem bittt_node_rpmppmpmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmppmpmpEndInput bittt_node_rpmppmpmpEndFacts4 bittt_node_rpmppmpmpEndSignData5 = some bittt_node_rpmppmpmpEndFacts5 := by
  decide +kernel

def bittt_node_rpmppmpmpEndSignData6 : List SignStep := (bittt_node_rpmppmpmpEnd.signs.drop 40).take 7
def bittt_node_rpmppmpmpEndFacts6 : List SFact := bittt_node_rpmppmpmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmpEndFacts5
theorem bittt_node_rpmppmpmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmppmpmpEndInput bittt_node_rpmppmpmpEndFacts5 bittt_node_rpmppmpmpEndSignData6 = some bittt_node_rpmppmpmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmppmpmpEndSigns_checked :
    replaySigns .bittt bittt_node_rpmppmpmpEndInput bittt_node_rpmppmpmpEndFacts0 bittt_node_rpmppmpmpEnd.signs = some bittt_node_rpmppmpmpEndFacts6 := by
  let chunks := bittt_node_rpmppmpmpEndSignData1 ++ (bittt_node_rpmppmpmpEndSignData2 ++ (bittt_node_rpmppmpmpEndSignData3 ++ (bittt_node_rpmppmpmpEndSignData4 ++ (bittt_node_rpmppmpmpEndSignData5 ++ (bittt_node_rpmppmpmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmppmpmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmpmpEndInput bittt_node_rpmppmpmpEndFacts0 steps = some bittt_node_rpmppmpmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmppmpmpEndSigns1_checked (replaySigns_compose bittt_node_rpmppmpmpEndSigns2_checked (replaySigns_compose bittt_node_rpmppmpmpEndSigns3_checked (replaySigns_compose bittt_node_rpmppmpmpEndSigns4_checked (replaySigns_compose bittt_node_rpmppmpmpEndSigns5_checked (bittt_node_rpmppmpmpEndSigns6_checked))))))

theorem bittt_node_rpmppmpmpEnd_checked : bittt_node_rpmppmpmpEnd.check .bittt bittt_node_rpmppmpmpEndInput (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rpmppmpmpEndSigns_checked
  decide +kernel

def bittt_node_rpmppmpmp : Branch :=
  .refine bittt_node_rpmppmpmpStage0 (.geometry bittt_node_rpmppmpmpEnd)

theorem bittt_node_rpmppmpmp_checked : bittt_node_rpmppmpmp.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  change bittt_node_rpmppmpmpStage0.check .bittt bittt_node_rpmppmpmpStage0Input (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) && (bittt_node_rpmppmpmpEnd.check .bittt bittt_node_rpmppmpmpEndInput (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmppmpmpStage0_checked, bittt_node_rpmppmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
