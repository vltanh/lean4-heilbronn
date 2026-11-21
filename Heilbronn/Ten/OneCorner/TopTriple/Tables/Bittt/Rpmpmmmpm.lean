module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmmpmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (14255421721) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-13462689029) 226750000000)),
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
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 2, false⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), false),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨2, 0, 6, 7, 8⟩ ((2, 6, 7), false),
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 2, 7, 9⟩ ((6, 7, 9), false),
    .plucker ⟨6, 0, 2, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨7, 0, 1, 3, 9⟩ ((1, 7, 9), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false),
    .capacity ⟨(0, 5, 7), [6], 9, ((5, 7, 9), false)⟩ true ((mkRat (661967341) 1000000000)),
    .plucker ⟨5, 0, 7, 8, 9⟩ ((5, 8, 9), false)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (307607) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [5], ((mkRat (279) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (307607) 1000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 7) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 8) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (5631180741) 22675000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 5, 7) true .box, ((mkRat (661967341) 1000000000))),
    (.cap (0, 7, 9) false .box, ((mkRat (589124739957) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (176582786893) 226750000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 2, 7) 6), [42, 24, 15], ⟨areaIndex (0, 2, 6), false, ((mkRat (4351) 6250))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [45, 33, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (9081) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 1, 10, 0, 41], ⟨areaIndex (0, 1, 5), true, ((mkRat (27113) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 10, 5, 9, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (66191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [11, 16, 13, 15, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (31059) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 8⟩), [23, 8, 25, 5, 54], ⟨areaIndex (2, 5, 8), true, ((mkRat (21027) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 6, 7⟩), [21, 58, 29, 3, 45], ⟨areaIndex (2, 3, 6), true, ((mkRat (108219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [28, 11, 33, 9, 55], ⟨areaIndex (3, 4, 7), true, ((mkRat (1569) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [28, 12, 34, 9, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (1569) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [28, 12, 34, 9, 53], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [62, 2, 19, 9, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (129681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [62, 2, 19, 9, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (34389) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 14, 36, 11, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (61219) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 5 6 8), [23, 66, 37, 7, 59, 15, 49], ⟨areaIndex (2, 6, 8), true, ((mkRat (2023) 15625))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [62, 17, 34, 14, 28, 66, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (14773) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [64, 5, 9, 18, 2, 20, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (12331) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [61, 5, 14, 20, 11, 69, 44], ⟨areaIndex (2, 5, 7), true, ((mkRat (60897) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [11, 67, 32, 6, 66, 60, 46], ⟨areaIndex (2, 6, 7), true, ((mkRat (33511) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 39, 62, 17, 65, 33, 46], ⟨areaIndex (4, 7, 9), true, ((mkRat (185181) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [18, 5, 56], ⟨areaIndex (0, 1, 2), true, ((mkRat (64313) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [41, 7, 45], ⟨areaIndex (2, 3, 7), false, ((mkRat (534471) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [69, 5, 57], ⟨areaIndex (0, 2, 4), true, ((mkRat (114103) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [71, 42, 15], ⟨areaIndex (0, 2, 6), false, ((mkRat (163779) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [61, 9, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (20363) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [62, 9, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (189113) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 46, 63], ⟨areaIndex (0, 8, 9), false, ((mkRat (335341) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 72], ⟨areaIndex (3, 4, 7), true, ((mkRat (371181) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 34, 68], ⟨areaIndex (3, 4, 8), true, ((mkRat (33373) 100000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [5, 6, 9] true), [42], ⟨areaIndex (2, 3, 7), true, ((mkRat (69909) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 9, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [6, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (5289) 31250))⟩⟩,
    ⟨.relation (.contact 0), [75], ⟨areaIndex (0, 1, 3), true, ((mkRat (114103) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [41, 20, 10, 5, 73, 84], ⟨areaIndex (0, 1, 5), true, ((mkRat (179791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [41, 20, 10, 5, 75, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (299153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [41, 20, 10, 5, 6, 83], ⟨areaIndex (0, 5, 6), true, ((mkRat (10359) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 8, false⟩, [41, 20, 10, 5, 43, 46], ⟨areaIndex (0, 5, 8), false, ((mkRat (760289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 7, true⟩, [41, 20, 10, 5, 45, 74], ⟨areaIndex (3, 5, 7), false, ((mkRat (113553) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [76, 23, 87, 5, 63, 22, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (13507) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [42, 71, 15, 6, 8, 66], ⟨areaIndex (0, 6, 8), true, ((mkRat (55943) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 2, true⟩, [45, 29, 15, 83, 41, 42], ⟨areaIndex (0, 2, 6), false, ((mkRat (265099) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [45, 29, 15, 83, 9, 77], ⟨areaIndex (0, 4, 6), true, ((mkRat (80553) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [45, 33, 17, 63, 78, 81, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (185127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [48, 35, 16, 93, 66, 36, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (96209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [88, 37, 91, 87, 7, 70, 26], ⟨areaIndex (2, 6, 7), true, ((mkRat (2668) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 7, 9, true⟩, [88, 37, 91, 87, 17, 38, 39], ⟨areaIndex (6, 7, 9), true, ((mkRat (115751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [53, 94, 34, 28, 44, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (168213) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [89, 38, 33, 90, 30, 37, 95], ⟨areaIndex (6, 8, 9), true, ((mkRat (124077) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [18, 5, 85], ⟨areaIndex (0, 1, 2), true, ((mkRat (365791) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [69, 5, 86], ⟨areaIndex (0, 2, 4), true, ((mkRat (490801) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [23, 5, 87], ⟨areaIndex (0, 2, 6), true, ((mkRat (28959) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [15, 16, 97], ⟨areaIndex (0, 7, 9), true, ((mkRat (301751) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [79, 16, 99], ⟨areaIndex (0, 6, 8), false, ((mkRat (90721) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 94], ⟨areaIndex (3, 4, 8), true, ((mkRat (371127) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [33, 31, 97], ⟨areaIndex (3, 6, 7), true, ((mkRat (301751) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 99], ⟨areaIndex (3, 6, 8), true, ((mkRat (310077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 84, 10, 100, 41], ⟨areaIndex (0, 1, 5), true, ((mkRat (47503) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [101, 10, 5, 9, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (3071) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 83, 102, 10, 41], ⟨areaIndex (0, 5, 6), true, ((mkRat (106037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 7⟩), [23, 7, 96, 5, 92], ⟨areaIndex (2, 5, 7), true, ((mkRat (75841) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [82, 12, 32, 3, 45], ⟨areaIndex (2, 3, 8), true, ((mkRat (74439) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [105, 2, 19, 9, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (27227) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [82, 66, 32, 7, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (98857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 77, 36, 11, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (16563) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [105, 103, 34, 77, 28, 115, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (187169) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [113, 5, 9, 18, 2, 20, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (6203) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 39, 105, 103, 78, 33, 46], ⟨areaIndex (4, 7, 9), true, ((mkRat (43109) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [18, 5, 108], ⟨areaIndex (0, 1, 2), true, ((mkRat (94003) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [117, 5, 109], ⟨areaIndex (0, 2, 4), true, ((mkRat (124837) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [23, 5, 110], ⟨areaIndex (0, 2, 6), true, ((mkRat (292037) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [80, 9, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (383189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [105, 9, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (6161) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 118], ⟨areaIndex (3, 4, 7), true, ((mkRat (80309) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 34, 116], ⟨areaIndex (3, 4, 8), true, ((mkRat (373169) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 9, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [121, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (177157) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [120], ⟨areaIndex (0, 1, 3), true, ((mkRat (124837) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [41, 20, 10, 5, 119, 127], ⟨areaIndex (0, 1, 5), true, ((mkRat (25287) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [41, 20, 10, 5, 120, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (12363) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [41, 20, 10, 5, 121, 126], ⟨areaIndex (0, 5, 6), true, ((mkRat (108431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 0, 8, false⟩, [92, 23, 130, 5, 43, 104], ⟨areaIndex (0, 5, 8), false, ((mkRat (728753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [92, 23, 130, 5, 63, 22, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (111603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 4, true⟩, [42, 96, 15, 121, 120, 122], ⟨areaIndex (0, 4, 6), true, ((mkRat (22437) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [42, 96, 15, 121, 8, 115], ⟨areaIndex (0, 6, 8), true, ((mkRat (29257) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 2, true⟩, [45, 106, 15, 126, 41, 42], ⟨areaIndex (0, 2, 6), false, ((mkRat (252951) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [45, 33, 103, 63, 123, 125, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (212619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [98, 35, 16, 133, 115, 36, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (12171) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [131, 37, 134, 130, 7, 111, 114], ⟨areaIndex (2, 6, 7), true, ((mkRat (183289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 7, 9, true⟩, [131, 37, 134, 130, 103, 38, 39], ⟨areaIndex (6, 7, 9), true, ((mkRat (119639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [89, 38, 33, 132, 107, 37, 137], ⟨areaIndex (6, 8, 9), true, ((mkRat (25883) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [18, 5, 128], ⟨areaIndex (0, 1, 2), true, ((mkRat (48537) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [117, 5, 129], ⟨areaIndex (0, 2, 4), true, ((mkRat (501323) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [23, 5, 130], ⟨areaIndex (0, 2, 6), true, ((mkRat (294431) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [15, 16, 139], ⟨areaIndex (0, 7, 9), true, ((mkRat (305639) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [79, 16, 140], ⟨areaIndex (0, 6, 8), false, ((mkRat (448267) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 136], ⟨areaIndex (3, 4, 8), true, ((mkRat (398619) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [33, 31, 139], ⟨areaIndex (3, 6, 7), true, ((mkRat (305639) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 140], ⟨areaIndex (3, 6, 8), true, ((mkRat (63083) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 127, 10, 141, 41], ⟨areaIndex (0, 1, 5), true, ((mkRat (41027) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [142, 10, 5, 9, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (77383) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 126, 143, 10, 41], ⟨areaIndex (0, 5, 6), true, ((mkRat (13623) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 7⟩), [23, 7, 138, 5, 135], ⟨areaIndex (2, 5, 7), true, ((mkRat (20159) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [146, 2, 19, 9, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (139231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [82, 115, 32, 7, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (100561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 122, 36, 11, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (139959) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [153, 5, 9, 18, 2, 20, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (6221) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 39, 146, 144, 123, 33, 46], ⟨areaIndex (4, 7, 9), true, ((mkRat (231309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [18, 5, 149], ⟨areaIndex (0, 1, 2), true, ((mkRat (78227) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [156, 5, 150], ⟨areaIndex (0, 2, 4), true, ((mkRat (125517) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [23, 5, 151], ⟨areaIndex (0, 2, 6), true, ((mkRat (36873) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [124, 9, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (413553) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [146, 9, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (68483) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 157], ⟨areaIndex (3, 4, 7), true, ((mkRat (417309) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 9, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [160, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (35789) 200000))⟩⟩,
    ⟨.relation (.contact 0), [159], ⟨areaIndex (0, 1, 3), true, ((mkRat (125517) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [41, 20, 10, 5, 158, 165], ⟨areaIndex (0, 1, 5), true, ((mkRat (10321) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [41, 20, 10, 5, 159, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (38713) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [41, 20, 10, 5, 160, 164], ⟨areaIndex (0, 5, 6), true, ((mkRat (4381) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 0, 8, false⟩, [135, 23, 168, 5, 43, 145], ⟨areaIndex (0, 5, 8), false, ((mkRat (142949) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [135, 23, 168, 5, 63, 22, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (112497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 4, true⟩, [42, 138, 15, 160, 159, 161], ⟨areaIndex (0, 4, 6), true, ((mkRat (11951) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [42, 138, 15, 160, 8, 155], ⟨areaIndex (0, 6, 8), true, ((mkRat (29991) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 2, true⟩, [45, 147, 15, 164, 41, 42], ⟨areaIndex (0, 2, 6), false, ((mkRat (501749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [45, 33, 144, 63, 162, 146, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (226449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [98, 35, 16, 171, 155, 36, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (6137) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [169, 37, 172, 168, 7, 152, 154], ⟨areaIndex (2, 6, 7), true, ((mkRat (93983) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 7, 9, true⟩, [169, 37, 172, 168, 144, 38, 39], ⟨areaIndex (6, 7, 9), true, ((mkRat (120667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [89, 38, 33, 170, 148, 37, 175], ⟨areaIndex (6, 8, 9), true, ((mkRat (6523) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [18, 5, 166], ⟨areaIndex (0, 1, 2), true, ((mkRat (19621) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [156, 5, 167], ⟨areaIndex (0, 2, 4), true, ((mkRat (3139) 6250))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [23, 5, 168], ⟨areaIndex (0, 2, 6), true, ((mkRat (11821) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [15, 16, 177], ⟨areaIndex (0, 7, 9), true, ((mkRat (306667) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [79, 16, 178], ⟨areaIndex (0, 6, 8), false, ((mkRat (223611) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 174], ⟨areaIndex (3, 4, 8), true, ((mkRat (412449) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [33, 31, 177], ⟨areaIndex (3, 6, 7), true, ((mkRat (306667) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 178], ⟨areaIndex (3, 6, 8), true, ((mkRat (15823) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 165, 10, 179, 41], ⟨areaIndex (0, 1, 5), true, ((mkRat (206717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [180, 10, 5, 9, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (19359) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 164, 181, 10, 41], ⟨areaIndex (0, 5, 6), true, ((mkRat (2193) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 7⟩), [23, 7, 176, 5, 173], ⟨areaIndex (2, 5, 7), true, ((mkRat (163473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [184, 2, 19, 9, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (35197) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [82, 155, 32, 7, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (50911) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 161, 36, 11, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (4497) 31250))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [191, 5, 9, 18, 2, 20, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (99681) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 39, 184, 182, 162, 33, 46], ⟨areaIndex (4, 7, 9), true, ((mkRat (59699) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [18, 5, 187], ⟨areaIndex (0, 1, 2), true, ((mkRat (392717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [194, 5, 188], ⟨areaIndex (0, 2, 4), true, ((mkRat (20097) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [23, 5, 189], ⟨areaIndex (0, 2, 6), true, ((mkRat (5913) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [163, 9, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (429317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [184, 9, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (143881) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 195], ⟨areaIndex (3, 4, 7), true, ((mkRat (106199) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 9, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [198, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (179349) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [197], ⟨areaIndex (0, 1, 3), true, ((mkRat (20097) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [41, 20, 10, 5, 196, 203], ⟨areaIndex (0, 1, 5), true, ((mkRat (51717) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [41, 20, 10, 5, 197, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (154893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [41, 20, 10, 5, 198, 202], ⟨areaIndex (0, 5, 6), true, ((mkRat (27443) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 0, 8, false⟩, [173, 23, 206, 5, 43, 183], ⟨areaIndex (0, 5, 8), false, ((mkRat (712191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [173, 23, 206, 5, 63, 22, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (56329) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 4, true⟩, [42, 176, 15, 198, 197, 199], ⟨areaIndex (0, 4, 6), true, ((mkRat (196849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [42, 176, 15, 198, 8, 193], ⟨areaIndex (0, 6, 8), true, ((mkRat (7587) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 2, true⟩, [45, 185, 15, 202, 41, 42], ⟨areaIndex (0, 2, 6), false, ((mkRat (125163) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [45, 33, 182, 63, 200, 184, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (233521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [98, 35, 16, 209, 193, 36, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (24657) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [207, 37, 210, 206, 7, 190, 192], ⟨areaIndex (2, 6, 7), true, ((mkRat (94829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 7, 9, true⟩, [207, 37, 210, 206, 182, 38, 39], ⟨areaIndex (6, 7, 9), true, ((mkRat (120901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [89, 38, 33, 208, 186, 37, 213], ⟨areaIndex (6, 8, 9), true, ((mkRat (130719) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [18, 5, 204], ⟨areaIndex (0, 1, 2), true, ((mkRat (98217) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [194, 5, 205], ⟨areaIndex (0, 2, 4), true, ((mkRat (502467) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [23, 5, 206], ⟨areaIndex (0, 2, 6), true, ((mkRat (73943) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [15, 16, 215], ⟨areaIndex (0, 7, 9), true, ((mkRat (306901) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [79, 16, 216], ⟨areaIndex (0, 6, 8), false, ((mkRat (446963) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 212], ⟨areaIndex (3, 4, 8), true, ((mkRat (419521) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [33, 31, 215], ⟨areaIndex (3, 6, 7), true, ((mkRat (306901) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 216], ⟨areaIndex (3, 6, 8), true, ((mkRat (316719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 203, 10, 217, 41], ⟨areaIndex (0, 1, 5), true, ((mkRat (206903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [218, 10, 5, 9, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (77449) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 202, 219, 10, 41], ⟨areaIndex (0, 5, 6), true, ((mkRat (109801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 7⟩), [23, 7, 214, 5, 211], ⟨areaIndex (2, 5, 7), true, ((mkRat (82073) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [222, 2, 19, 9, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (8849) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [82, 193, 32, 7, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (10249) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 199, 36, 11, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (4561) 31250))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [27, 220, 31, 199, 28, 15, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (23339) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [229, 5, 9, 18, 2, 20, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (19951) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 39, 222, 220, 200, 33, 46], ⟨areaIndex (4, 7, 9), true, ((mkRat (121243) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [18, 5, 225], ⟨areaIndex (0, 1, 2), true, ((mkRat (392903) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [233, 5, 226], ⟨areaIndex (0, 2, 4), true, ((mkRat (502551) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [23, 5, 227], ⟨areaIndex (0, 2, 6), true, ((mkRat (295801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [201, 9, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (109201) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [222, 9, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (147417) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 234], ⟨areaIndex (3, 4, 7), true, ((mkRat (214243) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 9, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [237, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (2243) 12500))⟩⟩,
    ⟨.relation (.contact 0), [236], ⟨areaIndex (0, 1, 3), true, ((mkRat (502551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [41, 20, 10, 5, 235, 242], ⟨areaIndex (0, 1, 5), true, ((mkRat (10347) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [41, 20, 10, 5, 236, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (38727) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [41, 20, 10, 5, 237, 241], ⟨areaIndex (0, 5, 6), true, ((mkRat (27457) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 0, 8, false⟩, [211, 23, 245, 5, 43, 221], ⟨areaIndex (0, 5, 8), false, ((mkRat (88939) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [211, 23, 245, 5, 63, 22, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (112701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 4, true⟩, [42, 214, 15, 237, 236, 238], ⟨areaIndex (0, 4, 6), true, ((mkRat (199447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [42, 214, 15, 237, 8, 231], ⟨areaIndex (0, 6, 8), true, ((mkRat (122103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 2, true⟩, [45, 223, 15, 241, 41, 42], ⟨areaIndex (0, 2, 6), false, ((mkRat (250201) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [45, 33, 220, 63, 239, 222, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (47407) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [98, 232, 16, 248, 231, 36, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (98877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [246, 37, 249, 245, 7, 228, 230], ⟨areaIndex (2, 6, 7), true, ((mkRat (38077) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 7, 9, true⟩, [246, 37, 249, 245, 220, 38, 39], ⟨areaIndex (6, 7, 9), true, ((mkRat (60479) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [89, 38, 33, 247, 224, 37, 252], ⟨areaIndex (6, 8, 9), true, ((mkRat (130811) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [18, 5, 243], ⟨areaIndex (0, 1, 2), true, ((mkRat (19647) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [233, 5, 244], ⟨areaIndex (0, 2, 4), true, ((mkRat (502571) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [23, 5, 245], ⟨areaIndex (0, 2, 6), true, ((mkRat (73957) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [15, 16, 254], ⟨areaIndex (0, 7, 9), true, ((mkRat (153479) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [79, 16, 255], ⟨areaIndex (0, 6, 8), false, ((mkRat (446871) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 251], ⟨areaIndex (3, 4, 8), true, ((mkRat (84607) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [33, 31, 254], ⟨areaIndex (3, 6, 7), true, ((mkRat (153479) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 255], ⟨areaIndex (3, 6, 8), true, ((mkRat (316811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 242, 10, 256, 41], ⟨areaIndex (0, 1, 5), true, ((mkRat (206949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [257, 10, 5, 9, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (15491) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 241, 258, 10, 41], ⟨areaIndex (0, 5, 6), true, ((mkRat (54917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 7⟩), [23, 7, 253, 5, 250], ⟨areaIndex (2, 5, 7), true, ((mkRat (164363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [261, 2, 19, 9, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (141979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [82, 231, 32, 7, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (102837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 238, 36, 11, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (5877) 40000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [27, 259, 31, 238, 28, 15, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (47103) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [268, 5, 9, 18, 2, 20, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (6237) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 39, 261, 259, 239, 33, 46], ⟨areaIndex (4, 7, 9), true, ((mkRat (48863) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [18, 5, 264], ⟨areaIndex (0, 1, 2), true, ((mkRat (392949) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [272, 5, 265], ⟨areaIndex (0, 2, 4), true, ((mkRat (125653) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [23, 5, 266], ⟨areaIndex (0, 2, 6), true, ((mkRat (147917) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [240, 9, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (220247) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [261, 9, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (74587) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 273], ⟨areaIndex (3, 4, 7), true, ((mkRat (86063) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 9, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [276, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (8973) 50000))⟩⟩,
    ⟨.relation (.contact 0), [275], ⟨areaIndex (0, 1, 3), true, ((mkRat (125653) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [41, 20, 10, 5, 274, 281], ⟨areaIndex (0, 1, 5), true, ((mkRat (41393) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [41, 20, 10, 5, 275, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (30983) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [41, 20, 10, 5, 276, 280], ⟨areaIndex (0, 5, 6), true, ((mkRat (1373) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 0, 8, false⟩, [250, 23, 284, 5, 43, 260], ⟨areaIndex (0, 5, 8), false, ((mkRat (711351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [250, 23, 284, 5, 63, 22, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (112711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 4, true⟩, [42, 253, 15, 276, 275, 277], ⟨areaIndex (0, 4, 6), true, ((mkRat (200707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [42, 253, 15, 276, 8, 270], ⟨areaIndex (0, 6, 8), true, ((mkRat (24487) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 2, true⟩, [45, 262, 15, 280, 41, 42], ⟨areaIndex (0, 2, 6), false, ((mkRat (500341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [45, 33, 259, 63, 278, 261, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (238759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [98, 271, 16, 287, 270, 36, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (619) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [285, 37, 288, 284, 7, 267, 269], ⟨areaIndex (2, 6, 7), true, ((mkRat (190713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 7, 9, true⟩, [285, 37, 288, 284, 259, 38, 39], ⟨areaIndex (6, 7, 9), true, ((mkRat (30243) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [89, 38, 33, 286, 263, 37, 291], ⟨areaIndex (6, 8, 9), true, ((mkRat (130859) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [18, 5, 282], ⟨areaIndex (0, 1, 2), true, ((mkRat (78593) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [272, 5, 283], ⟨areaIndex (0, 2, 4), true, ((mkRat (251311) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [23, 5, 284], ⟨areaIndex (0, 2, 6), true, ((mkRat (1849) 6250))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [15, 16, 293], ⟨areaIndex (0, 7, 9), true, ((mkRat (76743) 250000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [79, 16, 294], ⟨areaIndex (0, 6, 8), false, ((mkRat (446823) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 290], ⟨areaIndex (3, 4, 8), true, ((mkRat (424759) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [33, 31, 293], ⟨areaIndex (3, 6, 7), true, ((mkRat (76743) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 294], ⟨areaIndex (3, 6, 8), true, ((mkRat (316859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 281, 10, 295, 41], ⟨areaIndex (0, 1, 5), true, ((mkRat (25871) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [296, 10, 5, 9, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (38729) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 280, 297, 10, 41], ⟨areaIndex (0, 5, 6), true, ((mkRat (54921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 7⟩), [23, 7, 292, 5, 289], ⟨areaIndex (2, 5, 7), true, ((mkRat (41111) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [300, 2, 19, 9, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (71087) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [82, 270, 32, 7, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (51501) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 277, 36, 11, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (29481) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [27, 298, 31, 277, 28, 15, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (94623) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [307, 5, 9, 18, 2, 20, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (9981) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 39, 300, 298, 278, 33, 46], ⟨areaIndex (4, 7, 9), true, ((mkRat (24521) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [18, 5, 303], ⟨areaIndex (0, 1, 2), true, ((mkRat (49121) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [311, 5, 304], ⟨areaIndex (0, 2, 4), true, ((mkRat (251321) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [23, 5, 305], ⟨areaIndex (0, 2, 6), true, ((mkRat (147921) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [279, 9, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (442323) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [300, 9, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (37509) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 312], ⟨areaIndex (3, 4, 7), true, ((mkRat (43121) 100000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 9, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [315, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (35893) 200000))⟩⟩,
    ⟨.relation (.contact 0), [314], ⟨areaIndex (0, 1, 3), true, ((mkRat (251321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [41, 20, 10, 5, 313, 320], ⟨areaIndex (0, 1, 5), true, ((mkRat (3234) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [41, 20, 10, 5, 314, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (309837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [41, 20, 10, 5, 315, 319], ⟨areaIndex (0, 5, 6), true, ((mkRat (27461) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 0, 8, false⟩, [289, 23, 323, 5, 43, 299], ⟨areaIndex (0, 5, 8), false, ((mkRat (355653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [289, 23, 323, 5, 63, 22, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (56357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 4, true⟩, [42, 292, 15, 315, 314, 316], ⟨areaIndex (0, 4, 6), true, ((mkRat (201327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [42, 292, 15, 315, 8, 309], ⟨areaIndex (0, 6, 8), true, ((mkRat (122597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 2, true⟩, [45, 301, 15, 319, 41, 42], ⟨areaIndex (0, 2, 6), false, ((mkRat (250163) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [45, 33, 298, 63, 317, 300, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (239599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [98, 310, 16, 326, 309, 36, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (1239) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [324, 37, 327, 323, 7, 306, 308], ⟨areaIndex (2, 6, 7), true, ((mkRat (95431) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 7, 9, true⟩, [324, 37, 327, 323, 298, 38, 39], ⟨areaIndex (6, 7, 9), true, ((mkRat (4839) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [89, 38, 33, 325, 302, 37, 330], ⟨areaIndex (6, 8, 9), true, ((mkRat (130883) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [18, 5, 321], ⟨areaIndex (0, 1, 2), true, ((mkRat (24561) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [311, 5, 322], ⟨areaIndex (0, 2, 4), true, ((mkRat (502647) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [23, 5, 323], ⟨areaIndex (0, 2, 6), true, ((mkRat (73961) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [15, 16, 332], ⟨areaIndex (0, 7, 9), true, ((mkRat (12279) 40000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [79, 16, 333], ⟨areaIndex (0, 6, 8), false, ((mkRat (446799) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 329], ⟨areaIndex (3, 4, 8), true, ((mkRat (425599) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [33, 31, 332], ⟨areaIndex (3, 6, 7), true, ((mkRat (12279) 40000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 333], ⟨areaIndex (3, 6, 8), true, ((mkRat (316883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 320, 10, 334, 41], ⟨areaIndex (0, 1, 5), true, ((mkRat (103489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [335, 10, 5, 9, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (154919) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 7⟩), [23, 7, 331, 5, 328], ⟨areaIndex (2, 5, 7), true, ((mkRat (164477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [339, 2, 19, 9, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (35567) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [82, 309, 32, 7, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (103083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 316, 36, 11, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (73821) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [27, 337, 31, 316, 28, 15, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (94829) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [345, 5, 9, 18, 2, 20, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (99819) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 39, 339, 337, 317, 33, 46], ⟨areaIndex (4, 7, 9), true, ((mkRat (122823) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [18, 5, 342], ⟨areaIndex (0, 1, 2), true, ((mkRat (196489) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [349, 5, 343], ⟨areaIndex (0, 2, 4), true, ((mkRat (502657) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [318, 9, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (221609) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [339, 9, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (18807) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 350], ⟨areaIndex (3, 4, 7), true, ((mkRat (215823) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 9, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [336, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (89733) 500000))⟩⟩,
    ⟨.relation (.contact 0), [352], ⟨areaIndex (0, 1, 3), true, ((mkRat (502657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [41, 20, 10, 5, 351, 357], ⟨areaIndex (0, 1, 5), true, ((mkRat (103491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [41, 20, 10, 5, 352, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (3873) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 0, 8, false⟩, [328, 23, 323, 5, 43, 338], ⟨areaIndex (0, 5, 8), false, ((mkRat (711293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 4, true⟩, [42, 331, 15, 336, 352, 353], ⟨areaIndex (0, 4, 6), true, ((mkRat (20163) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [42, 331, 15, 336, 8, 347], ⟨areaIndex (0, 6, 8), true, ((mkRat (122677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 2, true⟩, [45, 340, 15, 356, 41, 42], ⟨areaIndex (0, 2, 6), false, ((mkRat (500323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [45, 33, 337, 63, 354, 339, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (240007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [98, 348, 16, 361, 347, 36, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (2479) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [360, 37, 362, 323, 7, 344, 346], ⟨areaIndex (2, 6, 7), true, ((mkRat (47733) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 7, 9, true⟩, [360, 37, 362, 323, 337, 38, 39], ⟨areaIndex (6, 7, 9), true, ((mkRat (7561) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [89, 38, 33, 325, 341, 37, 365], ⟨areaIndex (6, 8, 9), true, ((mkRat (65447) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [18, 5, 358], ⟨areaIndex (0, 1, 2), true, ((mkRat (196491) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [349, 5, 359], ⟨areaIndex (0, 2, 4), true, ((mkRat (502659) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [15, 16, 367], ⟨areaIndex (0, 7, 9), true, ((mkRat (9593) 31250))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [79, 16, 368], ⟨areaIndex (0, 6, 8), false, ((mkRat (111697) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 364], ⟨areaIndex (3, 4, 8), true, ((mkRat (426007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 357, 10, 369, 41], ⟨areaIndex (0, 1, 5), true, ((mkRat (206983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [370, 10, 5, 9, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (309841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [373, 2, 19, 9, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (71157) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 353, 36, 11, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (147759) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [376, 5, 9, 18, 2, 20, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (99823) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 39, 373, 371, 354, 33, 46], ⟨areaIndex (4, 7, 9), true, ((mkRat (245857) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [18, 5, 374], ⟨areaIndex (0, 1, 2), true, ((mkRat (392983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [378, 5, 375], ⟨areaIndex (0, 2, 4), true, ((mkRat (62833) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [355, 9, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (221827) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [373, 9, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (7533) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 379], ⟨areaIndex (3, 4, 7), true, ((mkRat (431857) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [381], ⟨areaIndex (0, 1, 3), true, ((mkRat (62833) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [41, 20, 10, 5, 380, 385], ⟨areaIndex (0, 1, 5), true, ((mkRat (41397) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [41, 20, 10, 5, 381, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (154921) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 0, 8, false⟩, [363, 23, 323, 5, 43, 372], ⟨areaIndex (0, 5, 8), false, ((mkRat (71129) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [42, 366, 15, 336, 8, 377], ⟨areaIndex (0, 6, 8), true, ((mkRat (30679) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [45, 33, 371, 63, 383, 373, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (48041) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 7, 9, true⟩, [388, 37, 389, 323, 371, 38, 39], ⟨areaIndex (6, 7, 9), true, ((mkRat (120977) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [18, 5, 386], ⟨areaIndex (0, 1, 2), true, ((mkRat (78597) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [15, 16, 391], ⟨areaIndex (0, 7, 9), true, ((mkRat (306977) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 390], ⟨areaIndex (3, 4, 8), true, ((mkRat (85241) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [394, 2, 19, 9, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (2224) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [82, 377, 32, 7, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (103143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 382, 36, 11, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (29563) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 4⟩), [112, 383, 394, 8, 46], ⟨areaIndex (2, 4, 8), true, ((mkRat (88457) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [395, 5, 9, 18, 2, 20, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (3993) 40000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [9, 396, 394, 7, 383, 82, 46], ⟨areaIndex (2, 4, 7), true, ((mkRat (440777) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 39, 394, 393, 383, 33, 46], ⟨areaIndex (4, 7, 9), true, ((mkRat (6149) 25000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [399, 5, 387], ⟨areaIndex (0, 2, 4), true, ((mkRat (502667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [384, 9, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (88773) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 401], ⟨areaIndex (3, 4, 7), true, ((mkRat (10799) 25000))⟩⟩,
    ⟨.relation (.contact 0), [402], ⟨areaIndex (0, 1, 3), true, ((mkRat (502667) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-279) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 7 (0, 2, 7) true, [((mkRat (-347) 500), []), (1, [1, 9])]⟩,
    ⟨.endpoint 8 (0, 2, 8) true, [((mkRat (-347) 500), []), (1, [1, 11])]⟩,
    ⟨.endpoint 392 (0, 1, 2) false, [((mkRat (-78597) 200000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 11 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 12 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 405 (0, 1, 3) false, [((mkRat (-502667) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 397 (0, 7, 8) true, [((mkRat (-29563) 200000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 403 (0, 4, 7) false, [((mkRat (-88773) 200000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 82 (2, 3, 7) true, [((mkRat (-69909) 500000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 396 (2, 7, 8) true, [((mkRat (-103143) 1000000), []), (1, [1, 9]), (-1, [1, 11]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 400 (2, 4, 7) false, [((mkRat (-440777) 1000000), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 398 (2, 4, 8) false, [((mkRat (-88457) 250000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 32 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 404 (3, 4, 7) false, [((mkRat (-35799) 25000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩],
    [⟨0, 1, true, ((mkRat (693303) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (279) 1000))⟩,
    ⟨1, 1, true, ((mkRat (157341) 200000))⟩,
    ⟨1, 9, true, ((mkRat (347) 500))⟩,
    ⟨2, 11, true, ((mkRat (347) 500))⟩,
    ⟨3, 0, true, ((mkRat (78597) 200000))⟩,
    ⟨4, 2, false, ((mkRat (311863) 1000000))⟩,
    ⟨4, 8, false, ((mkRat (674409) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (215583) 250000))⟩,
    ⟨5, 11, true, ((mkRat (805769) 1000000))⟩,
    ⟨6, 0, true, ((mkRat (502667) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (610663) 1000000))⟩,
    ⟨8, 3, false, ((mkRat (5347) 20000))⟩,
    ⟨9, 1, false, ((mkRat (971743) 1000000))⟩,
    ⟨10, 10, false, ((mkRat (145809) 250000))⟩,
    ⟨11, 3, false, ((mkRat (19969) 125000))⟩,
    ⟨11, 8, true, ((mkRat (615523) 1000000))⟩,
    ⟨12, 10, true, ((mkRat (111707) 250000))⟩,
    ⟨13, 10, false, ((mkRat (280729) 500000))⟩],
    [((mkRat (502667) 1000000), 1), ((mkRat (157341) 200000), (mkRat (971743) 1000000)), ((mkRat (279) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (19969) 125000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (615523) 1000000), (mkRat (674409) 1000000)), ((mkRat (215583) 250000), (mkRat (11027) 12500)), ((mkRat (111707) 250000), (mkRat (280729) 500000)), ((mkRat (805769) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]⟩⟩

def bittt_node_rpmpmmmpmEnd : CoordinateLeaf := ⟨bittt_node_rpmpmmmpmStage0, 14⟩

def bittt_node_rpmpmmmpmStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]

def bittt_node_rpmpmmmpmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpmmmpmStage0SignData1 : List SignStep := (bittt_node_rpmpmmmpmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmmpmStage0Facts1 : List SFact := bittt_node_rpmpmmmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmpmStage0Facts0
theorem bittt_node_rpmpmmmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts0 bittt_node_rpmpmmmpmStage0SignData1 = some bittt_node_rpmpmmmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmmpmStage0SignData2 : List SignStep := (bittt_node_rpmpmmmpmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmmpmStage0Facts2 : List SFact := bittt_node_rpmpmmmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmpmStage0Facts1
theorem bittt_node_rpmpmmmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts1 bittt_node_rpmpmmmpmStage0SignData2 = some bittt_node_rpmpmmmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmmpmStage0SignData3 : List SignStep := (bittt_node_rpmpmmmpmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmmpmStage0Facts3 : List SFact := bittt_node_rpmpmmmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmpmStage0Facts2
theorem bittt_node_rpmpmmmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts2 bittt_node_rpmpmmmpmStage0SignData3 = some bittt_node_rpmpmmmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmmpmStage0SignData4 : List SignStep := (bittt_node_rpmpmmmpmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmmpmStage0Facts4 : List SFact := bittt_node_rpmpmmmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmpmStage0Facts3
theorem bittt_node_rpmpmmmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts3 bittt_node_rpmpmmmpmStage0SignData4 = some bittt_node_rpmpmmmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmmpmStage0SignData5 : List SignStep := (bittt_node_rpmpmmmpmStage0.signs.drop 32).take 8
def bittt_node_rpmpmmmpmStage0Facts5 : List SFact := bittt_node_rpmpmmmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmpmStage0Facts4
theorem bittt_node_rpmpmmmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts4 bittt_node_rpmpmmmpmStage0SignData5 = some bittt_node_rpmpmmmpmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpmmmpmStage0SignData6 : List SignStep := (bittt_node_rpmpmmmpmStage0.signs.drop 40).take 5
def bittt_node_rpmpmmmpmStage0Facts6 : List SFact := bittt_node_rpmpmmmpmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmpmStage0Facts5
theorem bittt_node_rpmpmmmpmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts5 bittt_node_rpmpmmmpmStage0SignData6 = some bittt_node_rpmpmmmpmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts0 bittt_node_rpmpmmmpmStage0.signs = some bittt_node_rpmpmmmpmStage0Facts6 := by
  let chunks := bittt_node_rpmpmmmpmStage0SignData1 ++ (bittt_node_rpmpmmmpmStage0SignData2 ++ (bittt_node_rpmpmmmpmStage0SignData3 ++ (bittt_node_rpmpmmmpmStage0SignData4 ++ (bittt_node_rpmpmmmpmStage0SignData5 ++ (bittt_node_rpmpmmmpmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts0 steps = some bittt_node_rpmpmmmpmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmmpmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmmpmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmmpmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmmpmStage0Signs4_checked (replaySigns_compose bittt_node_rpmpmmmpmStage0Signs5_checked (bittt_node_rpmpmmmpmStage0Signs6_checked))))))

theorem bittt_node_rpmpmmmpmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmmpmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmmpmStage0.area.seeds (48,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Seeds_checked : bittt_node_rpmpmmmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmpmStage0Seeds0_checked, bittt_node_rpmpmmmpmStage0Seeds1_checked, bittt_node_rpmpmmmpmStage0Seeds2_checked, bittt_node_rpmpmmmpmStage0Seeds3_checked, bittt_node_rpmpmmmpmStage0Seeds4_checked, bittt_node_rpmpmmmpmStage0Seeds5_checked, bittt_node_rpmpmmmpmStage0Seeds6_checked]

def bittt_node_rpmpmmmpmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (307607) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (279) 1000))⟩,
    ⟨24, true, ((mkRat (307607) 1000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨27, true, ((mkRat (347) 500))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (5631180741) 22675000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨28, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨57, false, ((mkRat (661967341) 1000000000))⟩,
    ⟨79, false, ((mkRat (589124739957) 1000000000000))⟩,
    ⟨134, false, ((mkRat (176582786893) 226750000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨26, false, ((mkRat (4351) 6250))⟩,
    ⟨39, false, ((mkRat (9081) 20000))⟩,
    ⟨15, true, ((mkRat (27113) 200000))⟩,
    ⟨45, true, ((mkRat (66191) 250000))⟩,
    ⟨36, true, ((mkRat (31059) 250000))⟩,
    ⟨258, true, ((mkRat (21027) 200000))⟩,
    ⟨236, true, ((mkRat (108219) 1000000))⟩,
    ⟨347, true, ((mkRat (1569) 5000))⟩,
    ⟨348, true, ((mkRat (1569) 5000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨134, true, ((mkRat (129681) 1000000))⟩,
    ⟨48, true, ((mkRat (34389) 250000))⟩,
    ⟨78, true, ((mkRat (61219) 500000))⟩,
    ⟨268, true, ((mkRat (2023) 15625))⟩,
    ⟨489, true, ((mkRat (14773) 100000))⟩,
    ⟨245, true, ((mkRat (12331) 125000))⟩,
    ⟨257, true, ((mkRat (60897) 500000))⟩,
    ⟨267, true, ((mkRat (33511) 250000))⟩,
    ⟨479, true, ((mkRat (185181) 1000000))⟩,
    ⟨12, true, ((mkRat (64313) 200000))⟩,
    ⟨237, false, ((mkRat (534471) 1000000))⟩,
    ⟨24, true, ((mkRat (114103) 250000))⟩,
    ⟨26, false, ((mkRat (163779) 250000))⟩,
    ⟨47, true, ((mkRat (20363) 62500))⟩,
    ⟨48, true, ((mkRat (189113) 1000000))⟩,
    ⟨89, false, ((mkRat (335341) 500000))⟩,
    ⟨347, true, ((mkRat (371181) 1000000))⟩,
    ⟨348, true, ((mkRat (33373) 100000))⟩,
    ⟨237, true, ((mkRat (69909) 500000))⟩,
    ⟨36, true, ((mkRat (5289) 31250))⟩,
    ⟨13, true, ((mkRat (114103) 250000))⟩,
    ⟨15, true, ((mkRat (179791) 1000000))⟩,
    ⟨45, true, ((mkRat (299153) 1000000))⟩,
    ⟨56, true, ((mkRat (10359) 100000))⟩,
    ⟨58, false, ((mkRat (760289) 1000000))⟩,
    ⟨357, false, ((mkRat (113553) 200000))⟩,
    ⟨359, true, ((mkRat (13507) 125000))⟩,
    ⟨68, true, ((mkRat (55943) 500000))⟩,
    ⟨26, false, ((mkRat (265099) 500000))⟩,
    ⟨46, true, ((mkRat (80553) 500000))⟩,
    ⟨489, true, ((mkRat (185127) 1000000))⟩,
    ⟨678, true, ((mkRat (96209) 1000000))⟩,
    ⟨267, true, ((mkRat (2668) 15625))⟩,
    ⟨679, true, ((mkRat (115751) 1000000))⟩,
    ⟨49, false, ((mkRat (168213) 200000))⟩,
    ⟨689, true, ((mkRat (124077) 1000000))⟩,
    ⟨12, true, ((mkRat (365791) 1000000))⟩,
    ⟨24, true, ((mkRat (490801) 1000000))⟩,
    ⟨26, true, ((mkRat (28959) 100000))⟩,
    ⟨79, true, ((mkRat (301751) 1000000))⟩,
    ⟨68, false, ((mkRat (90721) 200000))⟩,
    ⟨348, true, ((mkRat (371127) 1000000))⟩,
    ⟨367, true, ((mkRat (301751) 1000000))⟩,
    ⟨368, true, ((mkRat (310077) 1000000))⟩,
    ⟨15, true, ((mkRat (47503) 250000))⟩,
    ⟨45, true, ((mkRat (3071) 10000))⟩,
    ⟨56, true, ((mkRat (106037) 1000000))⟩,
    ⟨257, true, ((mkRat (75841) 500000))⟩,
    ⟨238, true, ((mkRat (74439) 500000))⟩,
    ⟨134, true, ((mkRat (27227) 200000))⟩,
    ⟨278, true, ((mkRat (98857) 1000000))⟩,
    ⟨78, true, ((mkRat (16563) 125000))⟩,
    ⟨489, true, ((mkRat (187169) 1000000))⟩,
    ⟨245, true, ((mkRat (6203) 62500))⟩,
    ⟨479, true, ((mkRat (43109) 200000))⟩,
    ⟨12, true, ((mkRat (94003) 250000))⟩,
    ⟨24, true, ((mkRat (124837) 250000))⟩,
    ⟨26, true, ((mkRat (292037) 1000000))⟩,
    ⟨47, true, ((mkRat (383189) 1000000))⟩,
    ⟨48, true, ((mkRat (6161) 25000))⟩,
    ⟨347, true, ((mkRat (80309) 200000))⟩,
    ⟨348, true, ((mkRat (373169) 1000000))⟩,
    ⟨36, true, ((mkRat (177157) 1000000))⟩,
    ⟨13, true, ((mkRat (124837) 250000))⟩,
    ⟨15, true, ((mkRat (25287) 125000))⟩,
    ⟨45, true, ((mkRat (12363) 40000))⟩,
    ⟨56, true, ((mkRat (108431) 1000000))⟩,
    ⟨58, false, ((mkRat (728753) 1000000))⟩,
    ⟨359, true, ((mkRat (111603) 1000000))⟩,
    ⟨46, true, ((mkRat (22437) 125000))⟩,
    ⟨68, true, ((mkRat (29257) 250000))⟩,
    ⟨26, false, ((mkRat (252951) 500000))⟩,
    ⟨489, true, ((mkRat (212619) 1000000))⟩,
    ⟨678, true, ((mkRat (12171) 125000))⟩,
    ⟨267, true, ((mkRat (183289) 1000000))⟩,
    ⟨679, true, ((mkRat (119639) 1000000))⟩,
    ⟨689, true, ((mkRat (25883) 200000))⟩,
    ⟨12, true, ((mkRat (48537) 125000))⟩,
    ⟨24, true, ((mkRat (501323) 1000000))⟩,
    ⟨26, true, ((mkRat (294431) 1000000))⟩,
    ⟨79, true, ((mkRat (305639) 1000000))⟩,
    ⟨68, false, ((mkRat (448267) 1000000))⟩,
    ⟨348, true, ((mkRat (398619) 1000000))⟩,
    ⟨367, true, ((mkRat (305639) 1000000))⟩,
    ⟨368, true, ((mkRat (63083) 200000))⟩,
    ⟨15, true, ((mkRat (41027) 200000))⟩,
    ⟨45, true, ((mkRat (77383) 250000))⟩,
    ⟨56, true, ((mkRat (13623) 125000))⟩,
    ⟨257, true, ((mkRat (20159) 125000))⟩,
    ⟨134, true, ((mkRat (139231) 1000000))⟩,
    ⟨278, true, ((mkRat (100561) 1000000))⟩,
    ⟨78, true, ((mkRat (139959) 1000000))⟩,
    ⟨245, true, ((mkRat (6221) 62500))⟩,
    ⟨479, true, ((mkRat (231309) 1000000))⟩,
    ⟨12, true, ((mkRat (78227) 200000))⟩,
    ⟨24, true, ((mkRat (125517) 250000))⟩,
    ⟨26, true, ((mkRat (36873) 125000))⟩,
    ⟨47, true, ((mkRat (413553) 1000000))⟩,
    ⟨48, true, ((mkRat (68483) 250000))⟩,
    ⟨347, true, ((mkRat (417309) 1000000))⟩,
    ⟨36, true, ((mkRat (35789) 200000))⟩,
    ⟨13, true, ((mkRat (125517) 250000))⟩,
    ⟨15, true, ((mkRat (10321) 50000))⟩,
    ⟨45, true, ((mkRat (38713) 125000))⟩,
    ⟨56, true, ((mkRat (4381) 40000))⟩,
    ⟨58, false, ((mkRat (142949) 200000))⟩,
    ⟨359, true, ((mkRat (112497) 1000000))⟩,
    ⟨46, true, ((mkRat (11951) 62500))⟩,
    ⟨68, true, ((mkRat (29991) 250000))⟩,
    ⟨26, false, ((mkRat (501749) 1000000))⟩,
    ⟨489, true, ((mkRat (226449) 1000000))⟩,
    ⟨678, true, ((mkRat (6137) 62500))⟩,
    ⟨267, true, ((mkRat (93983) 500000))⟩,
    ⟨679, true, ((mkRat (120667) 1000000))⟩,
    ⟨689, true, ((mkRat (6523) 50000))⟩,
    ⟨12, true, ((mkRat (19621) 50000))⟩,
    ⟨24, true, ((mkRat (3139) 6250))⟩,
    ⟨26, true, ((mkRat (11821) 40000))⟩,
    ⟨79, true, ((mkRat (306667) 1000000))⟩,
    ⟨68, false, ((mkRat (223611) 500000))⟩,
    ⟨348, true, ((mkRat (412449) 1000000))⟩,
    ⟨367, true, ((mkRat (306667) 1000000))⟩,
    ⟨368, true, ((mkRat (15823) 50000))⟩,
    ⟨15, true, ((mkRat (206717) 1000000))⟩,
    ⟨45, true, ((mkRat (19359) 62500))⟩,
    ⟨56, true, ((mkRat (2193) 20000))⟩,
    ⟨257, true, ((mkRat (163473) 1000000))⟩,
    ⟨134, true, ((mkRat (35197) 250000))⟩,
    ⟨278, true, ((mkRat (50911) 500000))⟩,
    ⟨78, true, ((mkRat (4497) 31250))⟩,
    ⟨245, true, ((mkRat (99681) 1000000))⟩,
    ⟨479, true, ((mkRat (59699) 250000))⟩,
    ⟨12, true, ((mkRat (392717) 1000000))⟩,
    ⟨24, true, ((mkRat (20097) 40000))⟩,
    ⟨26, true, ((mkRat (5913) 20000))⟩,
    ⟨47, true, ((mkRat (429317) 1000000))⟩,
    ⟨48, true, ((mkRat (143881) 500000))⟩,
    ⟨347, true, ((mkRat (106199) 250000))⟩,
    ⟨36, true, ((mkRat (179349) 1000000))⟩,
    ⟨13, true, ((mkRat (20097) 40000))⟩,
    ⟨15, true, ((mkRat (51717) 250000))⟩,
    ⟨45, true, ((mkRat (154893) 500000))⟩,
    ⟨56, true, ((mkRat (27443) 250000))⟩,
    ⟨58, false, ((mkRat (712191) 1000000))⟩,
    ⟨359, true, ((mkRat (56329) 500000))⟩,
    ⟨46, true, ((mkRat (196849) 1000000))⟩,
    ⟨68, true, ((mkRat (7587) 62500))⟩,
    ⟨26, false, ((mkRat (125163) 250000))⟩,
    ⟨489, true, ((mkRat (233521) 1000000))⟩,
    ⟨678, true, ((mkRat (24657) 250000))⟩,
    ⟨267, true, ((mkRat (94829) 500000))⟩,
    ⟨679, true, ((mkRat (120901) 1000000))⟩,
    ⟨689, true, ((mkRat (130719) 1000000))⟩,
    ⟨12, true, ((mkRat (98217) 250000))⟩,
    ⟨24, true, ((mkRat (502467) 1000000))⟩,
    ⟨26, true, ((mkRat (73943) 250000))⟩,
    ⟨79, true, ((mkRat (306901) 1000000))⟩,
    ⟨68, false, ((mkRat (446963) 1000000))⟩,
    ⟨348, true, ((mkRat (419521) 1000000))⟩,
    ⟨367, true, ((mkRat (306901) 1000000))⟩,
    ⟨368, true, ((mkRat (316719) 1000000))⟩,
    ⟨15, true, ((mkRat (206903) 1000000))⟩,
    ⟨45, true, ((mkRat (77449) 250000))⟩,
    ⟨56, true, ((mkRat (109801) 1000000))⟩,
    ⟨257, true, ((mkRat (82073) 500000))⟩,
    ⟨134, true, ((mkRat (8849) 62500))⟩,
    ⟨278, true, ((mkRat (10249) 100000))⟩,
    ⟨78, true, ((mkRat (4561) 31250))⟩,
    ⟨469, true, ((mkRat (23339) 250000))⟩,
    ⟨245, true, ((mkRat (19951) 200000))⟩,
    ⟨479, true, ((mkRat (121243) 500000))⟩,
    ⟨12, true, ((mkRat (392903) 1000000))⟩,
    ⟨24, true, ((mkRat (502551) 1000000))⟩,
    ⟨26, true, ((mkRat (295801) 1000000))⟩,
    ⟨47, true, ((mkRat (109201) 250000))⟩,
    ⟨48, true, ((mkRat (147417) 500000))⟩,
    ⟨347, true, ((mkRat (214243) 500000))⟩,
    ⟨36, true, ((mkRat (2243) 12500))⟩,
    ⟨13, true, ((mkRat (502551) 1000000))⟩,
    ⟨15, true, ((mkRat (10347) 50000))⟩,
    ⟨45, true, ((mkRat (38727) 125000))⟩,
    ⟨56, true, ((mkRat (27457) 250000))⟩,
    ⟨58, false, ((mkRat (88939) 125000))⟩,
    ⟨359, true, ((mkRat (112701) 1000000))⟩,
    ⟨46, true, ((mkRat (199447) 1000000))⟩,
    ⟨68, true, ((mkRat (122103) 1000000))⟩,
    ⟨26, false, ((mkRat (250201) 500000))⟩,
    ⟨489, true, ((mkRat (47407) 200000))⟩,
    ⟨678, true, ((mkRat (98877) 1000000))⟩,
    ⟨267, true, ((mkRat (38077) 200000))⟩,
    ⟨679, true, ((mkRat (60479) 500000))⟩,
    ⟨689, true, ((mkRat (130811) 1000000))⟩,
    ⟨12, true, ((mkRat (19647) 50000))⟩,
    ⟨24, true, ((mkRat (502571) 1000000))⟩,
    ⟨26, true, ((mkRat (73957) 250000))⟩,
    ⟨79, true, ((mkRat (153479) 500000))⟩,
    ⟨68, false, ((mkRat (446871) 1000000))⟩,
    ⟨348, true, ((mkRat (84607) 200000))⟩,
    ⟨367, true, ((mkRat (153479) 500000))⟩,
    ⟨368, true, ((mkRat (316811) 1000000))⟩,
    ⟨15, true, ((mkRat (206949) 1000000))⟩,
    ⟨45, true, ((mkRat (15491) 50000))⟩,
    ⟨56, true, ((mkRat (54917) 500000))⟩,
    ⟨257, true, ((mkRat (164363) 1000000))⟩,
    ⟨134, true, ((mkRat (141979) 1000000))⟩,
    ⟨278, true, ((mkRat (102837) 1000000))⟩,
    ⟨78, true, ((mkRat (5877) 40000))⟩,
    ⟨469, true, ((mkRat (47103) 500000))⟩,
    ⟨245, true, ((mkRat (6237) 62500))⟩,
    ⟨479, true, ((mkRat (48863) 200000))⟩,
    ⟨12, true, ((mkRat (392949) 1000000))⟩,
    ⟨24, true, ((mkRat (125653) 250000))⟩,
    ⟨26, true, ((mkRat (147917) 500000))⟩,
    ⟨47, true, ((mkRat (220247) 500000))⟩,
    ⟨48, true, ((mkRat (74587) 250000))⟩,
    ⟨347, true, ((mkRat (86063) 200000))⟩,
    ⟨36, true, ((mkRat (8973) 50000))⟩,
    ⟨13, true, ((mkRat (125653) 250000))⟩,
    ⟨15, true, ((mkRat (41393) 200000))⟩,
    ⟨45, true, ((mkRat (30983) 100000))⟩,
    ⟨56, true, ((mkRat (1373) 12500))⟩,
    ⟨58, false, ((mkRat (711351) 1000000))⟩,
    ⟨359, true, ((mkRat (112711) 1000000))⟩,
    ⟨46, true, ((mkRat (200707) 1000000))⟩,
    ⟨68, true, ((mkRat (24487) 200000))⟩,
    ⟨26, false, ((mkRat (500341) 1000000))⟩,
    ⟨489, true, ((mkRat (238759) 1000000))⟩,
    ⟨678, true, ((mkRat (619) 6250))⟩,
    ⟨267, true, ((mkRat (190713) 1000000))⟩,
    ⟨679, true, ((mkRat (30243) 250000))⟩,
    ⟨689, true, ((mkRat (130859) 1000000))⟩,
    ⟨12, true, ((mkRat (78593) 200000))⟩,
    ⟨24, true, ((mkRat (251311) 500000))⟩,
    ⟨26, true, ((mkRat (1849) 6250))⟩,
    ⟨79, true, ((mkRat (76743) 250000))⟩,
    ⟨68, false, ((mkRat (446823) 1000000))⟩,
    ⟨348, true, ((mkRat (424759) 1000000))⟩,
    ⟨367, true, ((mkRat (76743) 250000))⟩,
    ⟨368, true, ((mkRat (316859) 1000000))⟩,
    ⟨15, true, ((mkRat (25871) 125000))⟩,
    ⟨45, true, ((mkRat (38729) 125000))⟩,
    ⟨56, true, ((mkRat (54921) 500000))⟩,
    ⟨257, true, ((mkRat (41111) 250000))⟩,
    ⟨134, true, ((mkRat (71087) 500000))⟩,
    ⟨278, true, ((mkRat (51501) 500000))⟩,
    ⟨78, true, ((mkRat (29481) 200000))⟩,
    ⟨469, true, ((mkRat (94623) 1000000))⟩,
    ⟨245, true, ((mkRat (9981) 100000))⟩,
    ⟨479, true, ((mkRat (24521) 100000))⟩,
    ⟨12, true, ((mkRat (49121) 125000))⟩,
    ⟨24, true, ((mkRat (251321) 500000))⟩,
    ⟨26, true, ((mkRat (147921) 500000))⟩,
    ⟨47, true, ((mkRat (442323) 1000000))⟩,
    ⟨48, true, ((mkRat (37509) 125000))⟩,
    ⟨347, true, ((mkRat (43121) 100000))⟩,
    ⟨36, true, ((mkRat (35893) 200000))⟩,
    ⟨13, true, ((mkRat (251321) 500000))⟩,
    ⟨15, true, ((mkRat (3234) 15625))⟩,
    ⟨45, true, ((mkRat (309837) 1000000))⟩,
    ⟨56, true, ((mkRat (27461) 250000))⟩,
    ⟨58, false, ((mkRat (355653) 500000))⟩,
    ⟨359, true, ((mkRat (56357) 500000))⟩,
    ⟨46, true, ((mkRat (201327) 1000000))⟩,
    ⟨68, true, ((mkRat (122597) 1000000))⟩,
    ⟨26, false, ((mkRat (250163) 500000))⟩,
    ⟨489, true, ((mkRat (239599) 1000000))⟩,
    ⟨678, true, ((mkRat (1239) 12500))⟩,
    ⟨267, true, ((mkRat (95431) 500000))⟩,
    ⟨679, true, ((mkRat (4839) 40000))⟩,
    ⟨689, true, ((mkRat (130883) 1000000))⟩,
    ⟨12, true, ((mkRat (24561) 62500))⟩,
    ⟨24, true, ((mkRat (502647) 1000000))⟩,
    ⟨26, true, ((mkRat (73961) 250000))⟩,
    ⟨79, true, ((mkRat (12279) 40000))⟩,
    ⟨68, false, ((mkRat (446799) 1000000))⟩,
    ⟨348, true, ((mkRat (425599) 1000000))⟩,
    ⟨367, true, ((mkRat (12279) 40000))⟩,
    ⟨368, true, ((mkRat (316883) 1000000))⟩,
    ⟨15, true, ((mkRat (103489) 500000))⟩,
    ⟨45, true, ((mkRat (154919) 500000))⟩,
    ⟨257, true, ((mkRat (164477) 1000000))⟩,
    ⟨134, true, ((mkRat (35567) 250000))⟩,
    ⟨278, true, ((mkRat (103083) 1000000))⟩,
    ⟨78, true, ((mkRat (73821) 500000))⟩,
    ⟨469, true, ((mkRat (94829) 1000000))⟩,
    ⟨245, true, ((mkRat (99819) 1000000))⟩,
    ⟨479, true, ((mkRat (122823) 500000))⟩,
    ⟨12, true, ((mkRat (196489) 500000))⟩,
    ⟨24, true, ((mkRat (502657) 1000000))⟩,
    ⟨47, true, ((mkRat (221609) 500000))⟩,
    ⟨48, true, ((mkRat (18807) 62500))⟩,
    ⟨347, true, ((mkRat (215823) 500000))⟩,
    ⟨36, true, ((mkRat (89733) 500000))⟩,
    ⟨13, true, ((mkRat (502657) 1000000))⟩,
    ⟨15, true, ((mkRat (103491) 500000))⟩,
    ⟨45, true, ((mkRat (3873) 12500))⟩,
    ⟨58, false, ((mkRat (711293) 1000000))⟩,
    ⟨46, true, ((mkRat (20163) 100000))⟩,
    ⟨68, true, ((mkRat (122677) 1000000))⟩,
    ⟨26, false, ((mkRat (500323) 1000000))⟩,
    ⟨489, true, ((mkRat (240007) 1000000))⟩,
    ⟨678, true, ((mkRat (2479) 25000))⟩,
    ⟨267, true, ((mkRat (47733) 250000))⟩,
    ⟨679, true, ((mkRat (7561) 62500))⟩,
    ⟨689, true, ((mkRat (65447) 500000))⟩,
    ⟨12, true, ((mkRat (196491) 500000))⟩,
    ⟨24, true, ((mkRat (502659) 1000000))⟩,
    ⟨79, true, ((mkRat (9593) 31250))⟩,
    ⟨68, false, ((mkRat (111697) 250000))⟩,
    ⟨348, true, ((mkRat (426007) 1000000))⟩,
    ⟨15, true, ((mkRat (206983) 1000000))⟩,
    ⟨45, true, ((mkRat (309841) 1000000))⟩,
    ⟨134, true, ((mkRat (71157) 500000))⟩,
    ⟨78, true, ((mkRat (147759) 1000000))⟩,
    ⟨245, true, ((mkRat (99823) 1000000))⟩,
    ⟨479, true, ((mkRat (245857) 1000000))⟩,
    ⟨12, true, ((mkRat (392983) 1000000))⟩,
    ⟨24, true, ((mkRat (62833) 125000))⟩,
    ⟨47, true, ((mkRat (221827) 500000))⟩,
    ⟨48, true, ((mkRat (7533) 25000))⟩,
    ⟨347, true, ((mkRat (431857) 1000000))⟩,
    ⟨13, true, ((mkRat (62833) 125000))⟩,
    ⟨15, true, ((mkRat (41397) 200000))⟩,
    ⟨45, true, ((mkRat (154921) 500000))⟩,
    ⟨58, false, ((mkRat (71129) 100000))⟩,
    ⟨68, true, ((mkRat (30679) 250000))⟩,
    ⟨489, true, ((mkRat (48041) 200000))⟩,
    ⟨679, true, ((mkRat (120977) 1000000))⟩,
    ⟨12, true, ((mkRat (78597) 200000))⟩,
    ⟨79, true, ((mkRat (306977) 1000000))⟩,
    ⟨348, true, ((mkRat (85241) 200000))⟩,
    ⟨134, true, ((mkRat (2224) 15625))⟩,
    ⟨278, true, ((mkRat (103143) 1000000))⟩,
    ⟨78, true, ((mkRat (29563) 200000))⟩,
    ⟨248, true, ((mkRat (88457) 250000))⟩,
    ⟨245, true, ((mkRat (3993) 40000))⟩,
    ⟨247, true, ((mkRat (440777) 1000000))⟩,
    ⟨479, true, ((mkRat (6149) 25000))⟩,
    ⟨24, true, ((mkRat (502667) 1000000))⟩,
    ⟨47, true, ((mkRat (88773) 200000))⟩,
    ⟨347, true, ((mkRat (10799) 25000))⟩,
    ⟨13, true, ((mkRat (502667) 1000000))⟩]
theorem bittt_node_rpmpmmmpmStage0Records_eq : bittt_node_rpmpmmmpmStage0Records = bittt_node_rpmpmmmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmmpmStage0Area0_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area1_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area2_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area3_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area4_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area5_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area6_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area7_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area8_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area9_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area10_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area11_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area12_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area13_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area14_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area15_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area16_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area17_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area18_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area19_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area20_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area21_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area22_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area23_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area24_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area25_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area26_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area27_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area28_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area29_checked :
    bittt_node_rpmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records (348,4) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Area_checked :
    bittt_node_rpmpmmmpmStage0.area.check .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 4)] bittt_node_rpmpmmmpmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmpmStage0Area0_checked, bittt_node_rpmpmmmpmStage0Area1_checked, bittt_node_rpmpmmmpmStage0Area2_checked, bittt_node_rpmpmmmpmStage0Area3_checked, bittt_node_rpmpmmmpmStage0Area4_checked, bittt_node_rpmpmmmpmStage0Area5_checked, bittt_node_rpmpmmmpmStage0Area6_checked, bittt_node_rpmpmmmpmStage0Area7_checked, bittt_node_rpmpmmmpmStage0Area8_checked, bittt_node_rpmpmmmpmStage0Area9_checked, bittt_node_rpmpmmmpmStage0Area10_checked, bittt_node_rpmpmmmpmStage0Area11_checked, bittt_node_rpmpmmmpmStage0Area12_checked, bittt_node_rpmpmmmpmStage0Area13_checked, bittt_node_rpmpmmmpmStage0Area14_checked, bittt_node_rpmpmmmpmStage0Area15_checked, bittt_node_rpmpmmmpmStage0Area16_checked, bittt_node_rpmpmmmpmStage0Area17_checked, bittt_node_rpmpmmmpmStage0Area18_checked, bittt_node_rpmpmmmpmStage0Area19_checked, bittt_node_rpmpmmmpmStage0Area20_checked, bittt_node_rpmpmmmpmStage0Area21_checked, bittt_node_rpmpmmmpmStage0Area22_checked, bittt_node_rpmpmmmpmStage0Area23_checked, bittt_node_rpmpmmmpmStage0Area24_checked, bittt_node_rpmpmmmpmStage0Area25_checked, bittt_node_rpmpmmmpmStage0Area26_checked, bittt_node_rpmpmmmpmStage0Area27_checked, bittt_node_rpmpmmmpmStage0Area28_checked, bittt_node_rpmpmmmpmStage0Area29_checked]

theorem bittt_node_rpmpmmmpmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmmpmStage0.coordinate.factors (8,7)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Factors_checked : bittt_node_rpmpmmmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmpmStage0Factors0_checked, bittt_node_rpmpmmmpmStage0Factors1_checked]

def bittt_node_rpmpmmmpmStage0CutData1 : List Cut := (bittt_node_rpmpmmmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmmpmStage0CutBox1 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (157341) 200000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (347) 500), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (347) 500), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmmpmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0CutData1 = some bittt_node_rpmpmmmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmmpmStage0CutData2 : List Cut := (bittt_node_rpmpmmmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmmpmStage0CutBox2 : Box := [((mkRat (78597) 200000), 1), ((mkRat (157341) 200000), 1), ((mkRat (279) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), (mkRat (674409) 1000000)), ((mkRat (215583) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (805769) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmmpmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmpmStage0CutBox1 bittt_node_rpmpmmmpmStage0CutData2 = some bittt_node_rpmpmmmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmmpmStage0CutData3 : List Cut := (bittt_node_rpmpmmmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmmpmStage0CutBox3 : Box := [((mkRat (502667) 1000000), 1), ((mkRat (157341) 200000), (mkRat (971743) 1000000)), ((mkRat (279) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (5347) 20000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), (mkRat (674409) 1000000)), ((mkRat (215583) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (145809) 250000)), ((mkRat (805769) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmmpmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmpmStage0CutBox2 bittt_node_rpmpmmmpmStage0CutData3 = some bittt_node_rpmpmmmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmmpmStage0CutData4 : List Cut := (bittt_node_rpmpmmmpmStage0.coordinate.updates.drop 15).take 4
def bittt_node_rpmpmmmpmStage0CutBox4 : Box := [((mkRat (502667) 1000000), 1), ((mkRat (157341) 200000), (mkRat (971743) 1000000)), ((mkRat (279) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (19969) 125000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (615523) 1000000), (mkRat (674409) 1000000)), ((mkRat (215583) 250000), (mkRat (11027) 12500)), ((mkRat (111707) 250000), (mkRat (280729) 500000)), ((mkRat (805769) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmmpmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmpmStage0CutBox3 bittt_node_rpmpmmmpmStage0CutData4 = some bittt_node_rpmpmmmpmStage0CutBox4 := by
  decide +kernel

theorem bittt_node_rpmpmmmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0.coordinate.updates = some bittt_node_rpmpmmmpmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmmpmStage0CutData1 ++ (bittt_node_rpmpmmmpmStage0CutData2 ++ (bittt_node_rpmpmmmpmStage0CutData3 ++ (bittt_node_rpmpmmmpmStage0CutData4)))
  have hUpdates : chunks = bittt_node_rpmpmmmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmmpmStage0CutBox4 = bittt_node_rpmpmmmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmpmStage0Input updates = some bittt_node_rpmpmmmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmmpmStage0Cut3_checked (bittt_node_rpmpmmmpmStage0Cut4_checked)))))

theorem bittt_node_rpmpmmmpmStage0Coordinate_checked :
    bittt_node_rpmpmmmpmStage0.coordinate.check .bittt bittt_node_rpmpmmmpmStage0Input bittt_node_rpmpmmmpmStage0Facts6 bittt_node_rpmpmmmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmmpmStage0Factors_checked bittt_node_rpmpmmmpmStage0Cuts_checked

theorem bittt_node_rpmpmmmpmStage0_checked : bittt_node_rpmpmmmpmStage0.check .bittt bittt_node_rpmpmmmpmStage0Input (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmmpmStage0Signs_checked bittt_node_rpmpmmmpmStage0Area_checked (bittt_node_rpmpmmmpmStage0Records_eq ▸ bittt_node_rpmpmmmpmStage0Coordinate_checked)

theorem bittt_node_rpmpmmmpmEnd_checked : bittt_node_rpmpmmmpmEnd.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))] (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rpmpmmmpmStage0_checked
  decide +kernel

def bittt_node_rpmpmmmpm : Branch :=
  .coordinateEnd bittt_node_rpmpmmmpmEnd

theorem bittt_node_rpmpmmmpm_checked : bittt_node_rpmpmmmpm.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))] (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  change bittt_node_rpmpmmmpmEnd.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))] (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true
  rw [bittt_node_rpmpmmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
