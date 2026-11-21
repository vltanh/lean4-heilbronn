module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppmmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppmmppStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (21499) 250000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 4, ((2, 4, 5), true)⟩ 8 4 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 4, 5), [], 0, ((0, 3, 5), true)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 0, ((0, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 0, ((0, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨3, 0, 2, 5, 6⟩ ((0, 3, 6), true),
    .plucker ⟨5, 0, 6, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨6, 0, 3, 5, 7⟩ ((0, 6, 7), false),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 0, 3, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (307607) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [], ((mkRat (93) 1000))),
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
    (.cost (4, 5, 7) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (5, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (176582786893) 226750000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (440854711739) 500000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (21367) 31250))),
    (.cap (1, 4, 9) false .box, ((mkRat (305130136261) 500000000000))),
    (.cap (1, 8, 9) false .box, ((mkRat (76060518713) 125000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (709690549) 1000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (90743717747) 113375000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (51141158089) 62500000000))),
    (.cap (5, 8, 9) false .box, ((mkRat (630031424701) 1000000000000)))], #[⟨.relation (.fan (0, 1, 4) 5), [49, 10, 3], ⟨areaIndex (1, 4, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [49, 17, 10], ⟨areaIndex (0, 1, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [55, 34, 13], ⟨areaIndex (0, 3, 9), false, ((mkRat (73843) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [67, 34, 45], ⟨areaIndex (3, 5, 9), false, ((mkRat (446259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [6, 3, 10, 0, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (64477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 10, 1, 49], ⟨areaIndex (0, 3, 5), true, ((mkRat (66191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [15, 2, 18, 1, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (30167) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [26, 1, 75, 8, 53], ⟨areaIndex (1, 3, 7), true, ((mkRat (97891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 7, 28, 5, 71], ⟨areaIndex (2, 3, 4), true, ((mkRat (5863) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [28, 9, 34, 7, 66], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [28, 29, 24, 34, 66], ⟨areaIndex (3, 5, 9), true, ((mkRat (126423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [27, 2, 18, 7, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (94293) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [27, 2, 18, 7, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (200037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 7⟩), [36, 3, 20, 10, 69], ⟨areaIndex (0, 5, 7), true, ((mkRat (79927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 9⟩), [38, 3, 21, 10, 69], ⟨areaIndex (0, 5, 9), true, ((mkRat (79927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [29, 10, 37, 74, 65], ⟨areaIndex (0, 5, 8), true, ((mkRat (55701) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [29, 12, 30, 84, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (99323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 7⟩), [32, 85, 30, 44, 67], ⟨areaIndex (6, 7, 8), true, ((mkRat (53209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 8⟩), [28, 45, 34, 38, 72], ⟨areaIndex (4, 8, 9), true, ((mkRat (58143) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 17, 77, 3, 7, 14, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (100219) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [27, 3, 81, 88, 9, 17, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (223) 2000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 26, 42, 7, 82, 25, 65], ⟨areaIndex (0, 6, 7), true, ((mkRat (148369) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 9), [7, 43, 28, 11, 78, 35, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (30803) 250000))⟩⟩,
    ⟨.relation (.six 5 9 0 3 6 8), [30, 83, 12, 79, 9, 43, 68], ⟨areaIndex (0, 3, 6), true, ((mkRat (47973) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [7, 43, 10, 31, 74, 40, 65], ⟨areaIndex (0, 6, 9), true, ((mkRat (138947) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 87, 80, 13, 2, 34, 53], ⟨areaIndex (1, 8, 9), true, ((mkRat (11533) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 73, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (157477) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [88, 74, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (457983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [89, 3, 84], ⟨areaIndex (0, 1, 8), true, ((mkRat (157951) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [26, 7, 56], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 55, 78], ⟨areaIndex (0, 8, 9), false, ((mkRat (335341) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [12, 93, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (324947) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [34, 16, 94], ⟨areaIndex (1, 3, 8), true, ((mkRat (30133) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [25, 91, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (77303) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 34, 87], ⟨areaIndex (3, 4, 8), true, ((mkRat (151143) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [42, 85, 86], ⟨areaIndex (5, 7, 8), true, ((mkRat (298741) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [4, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (5289) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 88, 74, 3, 81, 18, 103], ⟨areaIndex (4, 5, 8), true, ((mkRat (12319) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 8, 9, false⟩, [48, 88, 74, 3, 99, 63, 34], ⟨areaIndex (5, 8, 9), false, ((mkRat (72899) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [49, 17, 10, 3, 95, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (137263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [49, 17, 10, 3, 96, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (74879) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, true⟩, [49, 17, 10, 3, 48, 53], ⟨areaIndex (0, 3, 5), false, ((mkRat (766901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [49, 17, 10, 3, 4, 105], ⟨areaIndex (0, 5, 6), true, ((mkRat (10359) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 8, false⟩, [49, 17, 10, 3, 97, 81], ⟨areaIndex (0, 5, 8), true, ((mkRat (59617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 4, true⟩, [49, 17, 10, 3, 53, 59], ⟨areaIndex (3, 4, 5), false, ((mkRat (356559) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [49, 17, 10, 3, 98, 76, 26], ⟨areaIndex (3, 5, 7), true, ((mkRat (9549) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 4, 9, false⟩, [49, 17, 10, 3, 58, 62], ⟨areaIndex (4, 5, 9), false, ((mkRat (599779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [55, 30, 12, 92, 112, 29], ⟨areaIndex (5, 6, 8), true, ((mkRat (101593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 1, false⟩, [55, 34, 100, 78, 48, 50], ⟨areaIndex (0, 1, 9), false, ((mkRat (175807) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 34, 100, 78, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (544797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [55, 34, 100, 78, 97, 101], ⟨areaIndex (1, 8, 9), true, ((mkRat (132221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 5, false⟩, [55, 34, 100, 78, 109, 67], ⟨areaIndex (3, 5, 9), false, ((mkRat (434103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [55, 34, 100, 78, 81, 103], ⟨areaIndex (4, 8, 9), true, ((mkRat (121351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 6, 4, 5, false⟩, [99, 46, 93, 12, 10, 106, 38], ⟨areaIndex (4, 5, 6), true, ((mkRat (62523) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [60, 34, 119, 16, 2, 53, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (839923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [66, 121, 34, 28, 102, 29], ⟨areaIndex (3, 5, 9), true, ((mkRat (32587) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [115, 43, 40, 122, 7, 109, 78], ⟨areaIndex (0, 3, 6), true, ((mkRat (156859) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [115, 43, 40, 122, 26, 114, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (13111) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [115, 43, 40, 122, 41, 104, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (124901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 3, 5, true⟩, [107, 46, 43, 116, 29, 124], ⟨areaIndex (3, 5, 6), true, ((mkRat (133377) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 3, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (277) 500), (mkRat (66) 125)), ⟨.seed (.cost (0, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 1, 3) false), ((mkRat (307607) 1000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 7) true .box), ((mkRat (19729) 25000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (176582786893) 226750000000))⟩⟩) ⟨areaIndex (3, 4, 7), areaIndex (1, 4, 7), areaIndex (1, 3, 7), (mkRat (480249) 250000)⟩, [26, 61], ⟨areaIndex (1, 3, 7), true, ((mkRat (89847) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 5, 4, 7, 3), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (0, 4, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 5, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (0, 5, 7) false .box), ((mkRat (776743549) 1000000000))⟩, ⟨.seed (.cost (0, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 5, 7) false .box), ((mkRat (17894203) 25000000))⟩⟩) ⟨areaIndex (0, 3, 5), areaIndex (0, 3, 7), areaIndex (0, 5, 7), (mkRat (1156) 625)⟩, [109, 54], ⟨areaIndex (0, 5, 7), true, ((mkRat (165749) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 108, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (323263) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [88, 109, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (98547) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [19, 3, 111], ⟨areaIndex (0, 1, 6), true, ((mkRat (28959) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [20, 3, 130], ⟨areaIndex (0, 1, 7), true, ((mkRat (351749) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [55, 125, 12], ⟨areaIndex (3, 6, 8), false, ((mkRat (278013) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [39, 105, 90], ⟨areaIndex (0, 4, 7), true, ((mkRat (410617) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 121], ⟨areaIndex (3, 4, 8), true, ((mkRat (307351) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [122, 40, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (155523) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [42, 116, 127], ⟨areaIndex (5, 7, 8), true, ((mkRat (159747) 500000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [116, 43, 46], ⟨areaIndex (5, 8, 9), true, ((mkRat (287593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 131, 48], ⟨areaIndex (0, 2, 4), true, ((mkRat (296859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [141, 3, 10, 131, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (14331) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 10, 132, 49], ⟨areaIndex (0, 3, 5), true, ((mkRat (307547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [10, 133, 105, 3, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (106037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [136, 3, 10, 134, 49], ⟨areaIndex (0, 5, 7), true, ((mkRat (176183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 7, 28, 5, 118], ⟨areaIndex (2, 3, 4), true, ((mkRat (19867) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [34, 128, 29, 31, 135], ⟨areaIndex (3, 5, 9), true, ((mkRat (27677) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [137, 2, 18, 7, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (198161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [137, 2, 18, 7, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (105097) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [29, 10, 106, 143, 113], ⟨areaIndex (0, 5, 8), true, ((mkRat (28727) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [29, 12, 30, 150, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (13583) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 8⟩), [28, 140, 34, 138, 120], ⟨areaIndex (4, 8, 9), true, ((mkRat (128249) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 9), [43, 9, 31, 150, 147, 12, 99], ⟨areaIndex (3, 5, 6), true, ((mkRat (135339) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 17, 146, 3, 7, 14, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (101369) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [137, 3, 149, 154, 9, 17, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (115431) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [144, 26, 42, 7, 145, 25, 113], ⟨areaIndex (0, 6, 7), true, ((mkRat (43439) 250000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 6 7), [25, 139, 126, 106, 26, 151, 67], ⟨areaIndex (4, 6, 7), true, ((mkRat (46551) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [7, 43, 10, 31, 143, 40, 113], ⟨areaIndex (0, 6, 9), true, ((mkRat (16153) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 142, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (32931) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [154, 143, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (125479) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [19, 3, 144], ⟨areaIndex (0, 1, 6), true, ((mkRat (292037) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [20, 3, 145], ⟨areaIndex (0, 1, 7), true, ((mkRat (362183) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [155, 3, 150], ⟨areaIndex (0, 1, 8), true, ((mkRat (176033) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [157, 105, 156], ⟨areaIndex (0, 4, 7), true, ((mkRat (218053) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [12, 158, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (34753) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 34, 152], ⟨areaIndex (3, 4, 8), true, ((mkRat (314249) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [42, 151, 127], ⟨areaIndex (5, 7, 8), true, ((mkRat (65313) 200000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [151, 43, 46], ⟨areaIndex (5, 8, 9), true, ((mkRat (36833) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [161, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (177157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 154, 143, 3, 149, 18, 166], ⟨areaIndex (4, 5, 8), true, ((mkRat (25091) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 8, 9, false⟩, [48, 154, 143, 3, 99, 63, 34], ⟨areaIndex (5, 8, 9), false, ((mkRat (580531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [49, 17, 10, 3, 159, 141], ⟨areaIndex (0, 2, 5), true, ((mkRat (36177) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [49, 17, 10, 3, 160, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (309669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [49, 17, 10, 3, 161, 169], ⟨areaIndex (0, 5, 6), true, ((mkRat (108431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [49, 17, 10, 3, 162, 164], ⟨areaIndex (0, 5, 7), true, ((mkRat (36897) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 1, 3, false⟩, [49, 17, 10, 3, 48, 148], ⟨areaIndex (1, 3, 5), false, ((mkRat (492003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [49, 17, 10, 3, 98, 129, 26], ⟨areaIndex (3, 5, 7), true, ((mkRat (188993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 4, 9, false⟩, [49, 17, 10, 3, 123, 62], ⟨areaIndex (4, 5, 9), false, ((mkRat (592741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 34, 165, 78, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (261107) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [55, 34, 165, 78, 149, 166], ⟨areaIndex (4, 8, 9), true, ((mkRat (133741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 6, 4, 5, false⟩, [99, 46, 158, 12, 10, 170, 138], ⟨areaIndex (4, 5, 6), true, ((mkRat (131051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [135, 46, 34, 31, 153, 29], ⟨areaIndex (3, 5, 9), true, ((mkRat (138713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [178, 43, 40, 181, 7, 173, 78], ⟨areaIndex (0, 3, 6), true, ((mkRat (316673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [178, 43, 40, 181, 26, 177, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (34311) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [178, 43, 40, 181, 41, 167, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (25929) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 3, 5, true⟩, [171, 46, 43, 151, 29, 182], ⟨areaIndex (3, 5, 6), true, ((mkRat (137141) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 1, 5), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 8) true .box), ((mkRat (440854711739) 500000000000))⟩, ⟨.seed (.cost (1, 3, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 5, 8) true .box), ((mkRat (23976504643) 31250000000))⟩⟩) ⟨areaIndex (3, 5, 8), areaIndex (1, 3, 5), areaIndex (1, 3, 8), (mkRat (20164) 15625)⟩, [29, 176], ⟨areaIndex (1, 3, 8), true, ((mkRat (429411) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 172, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (82677) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [154, 173, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (252019) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [19, 3, 174], ⟨areaIndex (0, 1, 6), true, ((mkRat (294431) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [20, 3, 175], ⟨areaIndex (0, 1, 7), true, ((mkRat (74097) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [55, 183, 12], ⟨areaIndex (3, 6, 8), false, ((mkRat (553071) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [157, 169, 156], ⟨areaIndex (0, 4, 7), true, ((mkRat (88803) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [40, 169, 158], ⟨areaIndex (0, 4, 9), true, ((mkRat (431687) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 180], ⟨areaIndex (3, 4, 8), true, ((mkRat (319741) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [181, 40, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (317051) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [42, 151, 185], ⟨areaIndex (5, 7, 8), true, ((mkRat (331309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 188, 48], ⟨areaIndex (0, 2, 4), true, ((mkRat (303099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [198, 3, 10, 188, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (146473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 10, 189, 49], ⟨areaIndex (0, 3, 5), true, ((mkRat (310159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [10, 190, 169, 3, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (13623) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [193, 3, 10, 191, 49], ⟨areaIndex (0, 5, 7), true, ((mkRat (188231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 7, 28, 5, 179], ⟨areaIndex (2, 3, 4), true, ((mkRat (16581) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [34, 186, 29, 31, 192], ⟨areaIndex (3, 5, 9), true, ((mkRat (69879) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [195, 2, 18, 7, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (101173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [195, 2, 18, 7, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (214633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [29, 10, 170, 200, 113], ⟨areaIndex (0, 5, 8), true, ((mkRat (145071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [29, 43, 204, 151, 171], ⟨areaIndex (3, 5, 6), true, ((mkRat (137337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [29, 12, 30, 207, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (2727) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [28, 165, 34, 194, 179], ⟨areaIndex (4, 8, 9), true, ((mkRat (138769) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 17, 203, 3, 7, 14, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (12751) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [195, 3, 206, 211, 9, 17, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (23437) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [201, 26, 42, 7, 202, 25, 113], ⟨areaIndex (0, 6, 7), true, ((mkRat (1103) 6250))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [209, 28, 168, 25, 43, 195, 113], ⟨areaIndex (6, 8, 9), true, ((mkRat (94351) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [2, 34, 18, 78, 163, 28, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (93459) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 6 7), [25, 197, 184, 170, 26, 209, 67], ⟨areaIndex (4, 6, 7), true, ((mkRat (9589) 100000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [7, 43, 10, 31, 200, 40, 113], ⟨areaIndex (0, 6, 9), true, ((mkRat (16187) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 199, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (332473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [211, 200, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (505167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [19, 3, 201], ⟨areaIndex (0, 1, 6), true, ((mkRat (36873) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [20, 3, 202], ⟨areaIndex (0, 1, 7), true, ((mkRat (374231) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [212, 3, 207], ⟨areaIndex (0, 1, 8), true, ((mkRat (44407) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [216, 169, 213], ⟨areaIndex (0, 4, 7), true, ((mkRat (449527) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [12, 217, 214], ⟨areaIndex (0, 8, 9), true, ((mkRat (349221) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 34, 210], ⟨areaIndex (3, 4, 8), true, ((mkRat (324769) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 214], ⟨areaIndex (3, 6, 8), true, ((mkRat (280351) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [42, 209, 185], ⟨areaIndex (5, 7, 8), true, ((mkRat (13269) 40000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [220, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (35789) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 211, 200, 3, 206, 18, 225], ⟨areaIndex (4, 5, 8), true, ((mkRat (63481) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 8, 9, false⟩, [48, 211, 200, 3, 99, 63, 34], ⟨areaIndex (5, 8, 9), false, ((mkRat (580369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [49, 17, 10, 3, 218, 198], ⟨areaIndex (0, 2, 5), true, ((mkRat (146881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [49, 17, 10, 3, 219, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (15521) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [49, 17, 10, 3, 220, 228], ⟨areaIndex (0, 5, 6), true, ((mkRat (4381) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [49, 17, 10, 3, 221, 223], ⟨areaIndex (0, 5, 7), true, ((mkRat (190371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 1, 3, false⟩, [49, 17, 10, 3, 48, 205], ⟨areaIndex (1, 3, 5), false, ((mkRat (122759) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [55, 226, 12, 183, 207, 29], ⟨areaIndex (5, 6, 8), true, ((mkRat (27321) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 34, 224, 78, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (520523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [55, 34, 224, 78, 222, 187], ⟨areaIndex (1, 8, 9), true, ((mkRat (190079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 6, 4, 5, false⟩, [99, 214, 217, 12, 10, 229, 196], ⟨areaIndex (4, 5, 6), true, ((mkRat (16533) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [60, 34, 238, 215, 2, 53, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (839837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [192, 214, 34, 31, 208, 29], ⟨areaIndex (3, 5, 9), true, ((mkRat (13979) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [178, 43, 40, 239, 7, 232, 78], ⟨areaIndex (0, 3, 6), true, ((mkRat (316791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [178, 43, 40, 239, 41, 227, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (26091) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 3, 5, true⟩, [230, 214, 43, 236, 29, 241], ⟨areaIndex (3, 5, 6), true, ((mkRat (137531) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 1, 5), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 8) true .box), ((mkRat (440854711739) 500000000000))⟩, ⟨.seed (.cost (1, 3, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 5, 8) true .box), ((mkRat (23976504643) 31250000000))⟩⟩) ⟨areaIndex (3, 5, 8), areaIndex (1, 3, 5), areaIndex (1, 3, 8), (mkRat (20164) 15625)⟩, [29, 235], ⟨areaIndex (1, 3, 8), true, ((mkRat (429931) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 231, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (332881) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [211, 232, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (126357) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [19, 3, 233], ⟨areaIndex (0, 1, 6), true, ((mkRat (11821) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [20, 3, 234], ⟨areaIndex (0, 1, 7), true, ((mkRat (376371) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [55, 242, 12], ⟨areaIndex (3, 6, 8), false, ((mkRat (552953) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [216, 228, 213], ⟨areaIndex (0, 4, 7), true, ((mkRat (90263) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [40, 228, 217], ⟨areaIndex (0, 4, 9), true, ((mkRat (86763) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [239, 40, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (39783) 125000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [42, 236, 243], ⟨areaIndex (5, 7, 8), true, ((mkRat (332739) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [236, 43, 214], ⟨areaIndex (5, 8, 9), true, ((mkRat (59327) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 246, 48], ⟨areaIndex (0, 2, 4), true, ((mkRat (7623) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [256, 3, 10, 246, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (36849) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 10, 247, 49], ⟨areaIndex (0, 3, 5), true, ((mkRat (3881) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [10, 248, 228, 3, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (2193) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [251, 3, 10, 249, 49], ⟨areaIndex (0, 5, 7), true, ((mkRat (191279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 7, 28, 5, 237], ⟨areaIndex (2, 3, 4), true, ((mkRat (41587) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [34, 244, 29, 31, 250], ⟨areaIndex (3, 5, 9), true, ((mkRat (139853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [225, 2, 18, 7, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (51011) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [225, 2, 18, 7, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (108217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [29, 10, 229, 258, 113], ⟨areaIndex (0, 5, 8), true, ((mkRat (145783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 8, 9⟩), [29, 43, 262, 236, 230], ⟨areaIndex (3, 5, 6), true, ((mkRat (137543) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [29, 12, 226, 265, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (109491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [28, 224, 34, 252, 237], ⟨areaIndex (4, 8, 9), true, ((mkRat (69951) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 17, 261, 3, 7, 14, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (51029) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [225, 3, 264, 269, 9, 17, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (117853) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [259, 26, 42, 7, 260, 25, 113], ⟨areaIndex (0, 6, 7), true, ((mkRat (88569) 500000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [267, 28, 255, 25, 43, 225, 113], ⟨areaIndex (6, 8, 9), true, ((mkRat (47659) 500000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [2, 34, 18, 78, 222, 28, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (93819) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 6 7), [25, 254, 184, 229, 26, 267, 67], ⟨areaIndex (4, 6, 7), true, ((mkRat (19289) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [7, 43, 10, 31, 258, 40, 113], ⟨areaIndex (0, 6, 9), true, ((mkRat (20239) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 257, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (83349) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [269, 258, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (252769) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [19, 3, 259], ⟨areaIndex (0, 1, 6), true, ((mkRat (5913) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [20, 3, 260], ⟨areaIndex (0, 1, 7), true, ((mkRat (377279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [270, 3, 265], ⟨areaIndex (0, 1, 8), true, ((mkRat (89159) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [274, 228, 271], ⟨areaIndex (0, 4, 7), true, ((mkRat (28283) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [12, 275, 272], ⟨areaIndex (0, 8, 9), true, ((mkRat (35023) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 34, 268], ⟨areaIndex (3, 4, 8), true, ((mkRat (162951) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 272], ⟨areaIndex (3, 6, 8), true, ((mkRat (140659) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [42, 267, 243], ⟨areaIndex (5, 7, 8), true, ((mkRat (166473) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [278, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (179349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 269, 258, 3, 264, 18, 283], ⟨areaIndex (4, 5, 8), true, ((mkRat (127257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 8, 9, false⟩, [48, 269, 258, 3, 99, 63, 34], ⟨areaIndex (5, 8, 9), false, ((mkRat (580349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [49, 17, 10, 3, 276, 256], ⟨areaIndex (0, 2, 5), true, ((mkRat (29503) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [49, 17, 10, 3, 277, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (155253) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [49, 17, 10, 3, 278, 286], ⟨areaIndex (0, 5, 6), true, ((mkRat (27443) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [49, 17, 10, 3, 279, 281], ⟨areaIndex (0, 5, 7), true, ((mkRat (191769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 1, 3, false⟩, [49, 17, 10, 3, 48, 263], ⟨areaIndex (1, 3, 5), false, ((mkRat (490643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 4, 9, false⟩, [49, 17, 10, 3, 240, 62], ⟨areaIndex (4, 5, 9), false, ((mkRat (118539) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [55, 284, 12, 242, 265, 29], ⟨areaIndex (5, 6, 8), true, ((mkRat (54819) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 34, 282, 78, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (259757) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [55, 34, 282, 78, 280, 245], ⟨areaIndex (1, 8, 9), true, ((mkRat (47713) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 6, 4, 5, false⟩, [99, 272, 275, 12, 10, 287, 253], ⟨areaIndex (4, 5, 6), true, ((mkRat (66253) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [60, 34, 297, 273, 2, 53, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (839769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [250, 272, 34, 31, 266, 29], ⟨areaIndex (3, 5, 9), true, ((mkRat (27971) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [294, 43, 40, 298, 7, 290, 78], ⟨areaIndex (0, 3, 6), true, ((mkRat (316813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [294, 43, 40, 298, 26, 177, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (137247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [294, 43, 40, 298, 41, 285, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (2613) 20000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 3, 5, true⟩, [288, 272, 43, 295, 29, 300], ⟨areaIndex (3, 5, 6), true, ((mkRat (137633) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 1, 5), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 8) true .box), ((mkRat (440854711739) 500000000000))⟩, ⟨.seed (.cost (1, 3, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 5, 8) true .box), ((mkRat (23976504643) 31250000000))⟩⟩) ⟨areaIndex (3, 5, 8), areaIndex (1, 3, 5), areaIndex (1, 3, 8), (mkRat (20164) 15625)⟩, [29, 293], ⟨areaIndex (1, 3, 8), true, ((mkRat (430143) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 289, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (66703) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [269, 290, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (126391) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [19, 3, 291], ⟨areaIndex (0, 1, 6), true, ((mkRat (73943) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [20, 3, 292], ⟨areaIndex (0, 1, 7), true, ((mkRat (377769) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [55, 301, 12], ⟨areaIndex (3, 6, 8), false, ((mkRat (552931) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [274, 286, 271], ⟨areaIndex (0, 4, 7), true, ((mkRat (113233) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [40, 286, 275], ⟨areaIndex (0, 4, 9), true, ((mkRat (434261) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [298, 40, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (159253) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [42, 295, 303], ⟨areaIndex (5, 7, 8), true, ((mkRat (41661) 125000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [295, 43, 272], ⟨areaIndex (5, 8, 9), true, ((mkRat (74489) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 306, 48], ⟨areaIndex (0, 2, 4), true, ((mkRat (305451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [316, 3, 10, 306, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (29533) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 10, 307, 49], ⟨areaIndex (0, 3, 5), true, ((mkRat (19407) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [10, 308, 286, 3, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (109801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [311, 3, 10, 309, 49], ⟨areaIndex (0, 5, 7), true, ((mkRat (7679) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 7, 28, 5, 296], ⟨areaIndex (2, 3, 4), true, ((mkRat (166671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [34, 304, 29, 31, 310], ⟨areaIndex (3, 5, 9), true, ((mkRat (34969) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [283, 2, 18, 7, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (204427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [283, 2, 18, 7, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (5421) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [29, 10, 287, 318, 113], ⟨areaIndex (0, 5, 8), true, ((mkRat (72959) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [29, 12, 284, 325, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (109677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [28, 282, 34, 312, 296], ⟨areaIndex (4, 8, 9), true, ((mkRat (70217) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 17, 321, 3, 7, 14, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (12761) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [283, 3, 324, 328, 9, 17, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (14751) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [319, 26, 42, 7, 320, 25, 113], ⟨areaIndex (0, 6, 7), true, ((mkRat (22161) 125000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [326, 28, 315, 25, 43, 283, 113], ⟨areaIndex (6, 8, 9), true, ((mkRat (47831) 500000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [2, 34, 18, 78, 280, 28, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (46987) 500000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 6 7), [25, 314, 302, 287, 26, 326, 67], ⟨areaIndex (4, 6, 7), true, ((mkRat (96621) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [7, 43, 10, 31, 318, 40, 113], ⟨areaIndex (0, 6, 9), true, ((mkRat (161917) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 317, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (66733) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [328, 318, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (316) 625))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [19, 3, 319], ⟨areaIndex (0, 1, 6), true, ((mkRat (295801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [20, 3, 320], ⟨areaIndex (0, 1, 7), true, ((mkRat (15119) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [329, 3, 325], ⟨areaIndex (0, 1, 8), true, ((mkRat (178463) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [333, 286, 330], ⟨areaIndex (0, 4, 7), true, ((mkRat (226629) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [12, 334, 331], ⟨areaIndex (0, 8, 9), true, ((mkRat (350579) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 34, 327], ⟨areaIndex (3, 4, 8), true, ((mkRat (163217) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 331], ⟨areaIndex (3, 6, 8), true, ((mkRat (140831) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [42, 326, 303], ⟨areaIndex (5, 7, 8), true, ((mkRat (333327) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [337, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (2243) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 328, 318, 3, 324, 18, 342], ⟨areaIndex (4, 5, 8), true, ((mkRat (127351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 8, 9, false⟩, [48, 328, 318, 3, 99, 63, 34], ⟨areaIndex (5, 8, 9), false, ((mkRat (580347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [49, 17, 10, 3, 335, 316], ⟨areaIndex (0, 2, 5), true, ((mkRat (1477) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [49, 17, 10, 3, 336, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (7763) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [49, 17, 10, 3, 337, 345], ⟨areaIndex (0, 5, 6), true, ((mkRat (27457) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [49, 17, 10, 3, 338, 340], ⟨areaIndex (0, 5, 7), true, ((mkRat (96049) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 1, 3, false⟩, [49, 17, 10, 3, 48, 323], ⟨areaIndex (1, 3, 5), false, ((mkRat (98111) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 4, 9, false⟩, [49, 17, 10, 3, 299, 62], ⟨areaIndex (4, 5, 9), false, ((mkRat (296329) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [55, 343, 12, 301, 325, 29], ⟨areaIndex (5, 6, 8), true, ((mkRat (109729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 34, 341, 78, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (103833) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [55, 34, 341, 78, 339, 305], ⟨areaIndex (1, 8, 9), true, ((mkRat (191113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 6, 4, 5, false⟩, [99, 331, 334, 12, 10, 346, 313], ⟨areaIndex (4, 5, 6), true, ((mkRat (66281) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [60, 34, 356, 332, 2, 53, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (41987) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [353, 43, 40, 357, 7, 349, 78], ⟨areaIndex (0, 3, 6), true, ((mkRat (316823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [353, 43, 40, 357, 26, 177, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (549) 4000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [353, 43, 40, 357, 41, 344, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (16339) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 3, 5, true⟩, [347, 331, 43, 354, 29, 322], ⟨areaIndex (3, 5, 6), true, ((mkRat (137659) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 1, 5), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 8) true .box), ((mkRat (440854711739) 500000000000))⟩, ⟨.seed (.cost (1, 3, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 5, 8) true .box), ((mkRat (23976504643) 31250000000))⟩⟩) ⟨areaIndex (3, 5, 8), areaIndex (1, 3, 5), areaIndex (1, 3, 8), (mkRat (20164) 15625)⟩, [29, 352], ⟨areaIndex (1, 3, 8), true, ((mkRat (43019) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 348, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (3337) 10000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [328, 349, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (63201) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [19, 3, 350], ⟨areaIndex (0, 1, 6), true, ((mkRat (73957) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [20, 3, 351], ⟨areaIndex (0, 1, 7), true, ((mkRat (189049) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [55, 359, 12], ⟨areaIndex (3, 6, 8), false, ((mkRat (552921) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [333, 345, 330], ⟨areaIndex (0, 4, 7), true, ((mkRat (453349) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [40, 345, 334], ⟨areaIndex (0, 4, 9), true, ((mkRat (434357) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [357, 40, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (159281) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [42, 354, 361], ⟨areaIndex (5, 7, 8), true, ((mkRat (333441) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [354, 43, 331], ⟨areaIndex (5, 8, 9), true, ((mkRat (298391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 364, 48], ⟨areaIndex (0, 2, 4), true, ((mkRat (152803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [374, 3, 10, 364, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (4617) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 10, 365, 49], ⟨areaIndex (0, 3, 5), true, ((mkRat (155261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [10, 366, 345, 3, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (54917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [369, 3, 10, 367, 49], ⟨areaIndex (0, 5, 7), true, ((mkRat (48037) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 7, 28, 5, 355], ⟨areaIndex (2, 3, 4), true, ((mkRat (166783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [34, 362, 29, 31, 368], ⟨areaIndex (3, 5, 9), true, ((mkRat (139883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [342, 2, 18, 7, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (204607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [342, 2, 18, 7, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (217031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [29, 10, 346, 376, 113], ⟨areaIndex (0, 5, 8), true, ((mkRat (3649) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [29, 12, 343, 383, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (109741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [28, 341, 34, 370, 355], ⟨areaIndex (4, 8, 9), true, ((mkRat (2197) 15625))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 17, 379, 3, 7, 14, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (102099) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [342, 3, 382, 386, 9, 17, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (369) 3125))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [377, 26, 42, 7, 378, 25, 113], ⟨areaIndex (0, 6, 7), true, ((mkRat (177323) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [384, 28, 373, 25, 43, 342, 113], ⟨areaIndex (6, 8, 9), true, ((mkRat (95797) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [2, 34, 18, 78, 339, 28, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (94007) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 6 7), [25, 372, 360, 346, 26, 384, 67], ⟨areaIndex (4, 6, 7), true, ((mkRat (24169) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [7, 43, 10, 31, 376, 40, 113], ⟨areaIndex (0, 6, 9), true, ((mkRat (80959) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 375, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (20859) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [386, 376, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (505621) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [19, 3, 377], ⟨areaIndex (0, 1, 6), true, ((mkRat (147917) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [20, 3, 378], ⟨areaIndex (0, 1, 7), true, ((mkRat (94537) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [387, 3, 383], ⟨areaIndex (0, 1, 8), true, ((mkRat (4463) 12500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [391, 345, 388], ⟨areaIndex (0, 4, 7), true, ((mkRat (453439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [12, 392, 389], ⟨areaIndex (0, 8, 9), true, ((mkRat (70143) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 34, 385], ⟨areaIndex (3, 4, 8), true, ((mkRat (20413) 62500))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 389], ⟨areaIndex (3, 6, 8), true, ((mkRat (281797) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [42, 384, 361], ⟨areaIndex (5, 7, 8), true, ((mkRat (333453) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [395, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (8973) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 386, 376, 3, 382, 18, 400], ⟨areaIndex (4, 5, 8), true, ((mkRat (31847) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 8, 9, false⟩, [48, 386, 376, 3, 99, 63, 34], ⟨areaIndex (5, 8, 9), false, ((mkRat (290173) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [49, 17, 10, 3, 393, 374], ⟨areaIndex (0, 2, 5), true, ((mkRat (73877) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [49, 17, 10, 3, 394, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (12421) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [49, 17, 10, 3, 395, 403], ⟨areaIndex (0, 5, 6), true, ((mkRat (1373) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [49, 17, 10, 3, 396, 398], ⟨areaIndex (0, 5, 7), true, ((mkRat (9609) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 1, 3, false⟩, [49, 17, 10, 3, 48, 381], ⟨areaIndex (1, 3, 5), false, ((mkRat (490513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 4, 9, false⟩, [49, 17, 10, 3, 358, 62], ⟨areaIndex (4, 5, 9), false, ((mkRat (592643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [55, 401, 12, 359, 383, 29], ⟨areaIndex (5, 6, 8), true, ((mkRat (54881) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 34, 399, 78, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (519029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [55, 34, 399, 78, 397, 363], ⟨areaIndex (1, 8, 9), true, ((mkRat (95601) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 6, 4, 5, false⟩, [99, 389, 392, 12, 10, 404, 371], ⟨areaIndex (4, 5, 6), true, ((mkRat (132579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [60, 34, 414, 390, 2, 53, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (419867) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [411, 43, 40, 415, 7, 407, 78], ⟨areaIndex (0, 3, 6), true, ((mkRat (316827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [411, 43, 40, 415, 26, 177, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (137251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [411, 43, 40, 415, 41, 402, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (32683) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 3, 5, true⟩, [405, 389, 43, 412, 29, 380], ⟨areaIndex (3, 5, 6), true, ((mkRat (137669) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 1, 5), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 8) true .box), ((mkRat (440854711739) 500000000000))⟩, ⟨.seed (.cost (1, 3, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 5, 8) true .box), ((mkRat (23976504643) 31250000000))⟩⟩) ⟨areaIndex (3, 5, 8), areaIndex (1, 3, 5), areaIndex (1, 3, 8), (mkRat (20164) 15625)⟩, [29, 410], ⟨areaIndex (1, 3, 8), true, ((mkRat (430213) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 406, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (166877) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [386, 407, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (63203) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [19, 3, 408], ⟨areaIndex (0, 1, 6), true, ((mkRat (1849) 6250))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [20, 3, 409], ⟨areaIndex (0, 1, 7), true, ((mkRat (18909) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [55, 417, 12], ⟨areaIndex (3, 6, 8), false, ((mkRat (552917) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [391, 403, 388], ⟨areaIndex (0, 4, 7), true, ((mkRat (453459) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [40, 403, 392], ⟨areaIndex (0, 4, 9), true, ((mkRat (217189) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [415, 40, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (318579) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [42, 412, 419], ⟨areaIndex (5, 7, 8), true, ((mkRat (166747) 500000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [412, 43, 389], ⟨areaIndex (5, 8, 9), true, ((mkRat (298559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 422, 48], ⟨areaIndex (0, 2, 4), true, ((mkRat (305651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [432, 3, 10, 422, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (147767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 10, 423, 49], ⟨areaIndex (0, 3, 5), true, ((mkRat (155263) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [10, 424, 403, 3, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (54921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [427, 3, 10, 425, 49], ⟨areaIndex (0, 5, 7), true, ((mkRat (3003) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 7, 28, 5, 413], ⟨areaIndex (2, 3, 4), true, ((mkRat (166827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [34, 420, 29, 31, 426], ⟨areaIndex (3, 5, 9), true, ((mkRat (27977) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [400, 2, 18, 7, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (217093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [29, 10, 404, 434, 113], ⟨areaIndex (0, 5, 8), true, ((mkRat (145977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [29, 12, 401, 440, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (109767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [28, 399, 34, 428, 413], ⟨areaIndex (4, 8, 9), true, ((mkRat (140673) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 17, 437, 3, 7, 14, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (102103) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [400, 3, 439, 443, 9, 17, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (118103) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [435, 26, 42, 7, 436, 25, 113], ⟨areaIndex (0, 6, 7), true, ((mkRat (44333) 250000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [441, 28, 431, 25, 43, 400, 113], ⟨areaIndex (6, 8, 9), true, ((mkRat (19169) 200000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [2, 34, 18, 78, 397, 28, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (94019) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 6 7), [25, 430, 418, 404, 26, 441, 67], ⟨areaIndex (4, 6, 7), true, ((mkRat (48349) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 433, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (333767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [443, 434, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (505629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [19, 3, 435], ⟨areaIndex (0, 1, 6), true, ((mkRat (147921) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [20, 3, 436], ⟨areaIndex (0, 1, 7), true, ((mkRat (23637) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [444, 3, 440], ⟨areaIndex (0, 1, 8), true, ((mkRat (8927) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [448, 403, 445], ⟨areaIndex (0, 4, 7), true, ((mkRat (45349) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [12, 392, 446], ⟨areaIndex (0, 8, 9), true, ((mkRat (350763) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 34, 442], ⟨areaIndex (3, 4, 8), true, ((mkRat (326673) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 446], ⟨areaIndex (3, 6, 8), true, ((mkRat (56369) 200000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [42, 441, 419], ⟨areaIndex (5, 7, 8), true, ((mkRat (333499) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [451, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (35893) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 443, 434, 3, 439, 18, 456], ⟨areaIndex (4, 5, 8), true, ((mkRat (127401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [49, 17, 10, 3, 449, 432], ⟨areaIndex (0, 2, 5), true, ((mkRat (14777) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [49, 17, 10, 3, 450, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (310527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [49, 17, 10, 3, 451, 459], ⟨areaIndex (0, 5, 6), true, ((mkRat (27461) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [49, 17, 10, 3, 452, 454], ⟨areaIndex (0, 5, 7), true, ((mkRat (96101) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 4, 9, false⟩, [49, 17, 10, 3, 416, 62], ⟨areaIndex (4, 5, 9), false, ((mkRat (592639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [55, 457, 12, 417, 440, 29], ⟨areaIndex (5, 6, 8), true, ((mkRat (54887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 34, 455, 78, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (518981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [55, 34, 455, 78, 453, 421], ⟨areaIndex (1, 8, 9), true, ((mkRat (47809) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 6, 4, 5, false⟩, [99, 446, 392, 12, 10, 460, 429], ⟨areaIndex (4, 5, 6), true, ((mkRat (26517) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [60, 34, 468, 447, 2, 53, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (209933) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [465, 43, 40, 469, 7, 462, 78], ⟨areaIndex (0, 3, 6), true, ((mkRat (79207) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [465, 43, 40, 469, 41, 458, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (6537) 50000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 3, 5, true⟩, [405, 446, 43, 466, 29, 438], ⟨areaIndex (3, 5, 6), true, ((mkRat (17209) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 461, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (33377) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [19, 3, 463], ⟨areaIndex (0, 1, 6), true, ((mkRat (73961) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [20, 3, 464], ⟨areaIndex (0, 1, 7), true, ((mkRat (189101) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [55, 471, 12], ⟨areaIndex (3, 6, 8), false, ((mkRat (138229) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [448, 459, 445], ⟨areaIndex (0, 4, 7), true, ((mkRat (90699) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [40, 459, 392], ⟨areaIndex (0, 4, 9), true, ((mkRat (434383) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [469, 40, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (63717) 200000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [466, 43, 446], ⟨areaIndex (5, 8, 9), true, ((mkRat (298619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 474, 48], ⟨areaIndex (0, 2, 4), true, ((mkRat (61133) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [482, 3, 10, 474, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (73887) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [478, 3, 10, 476, 49], ⟨areaIndex (0, 5, 7), true, ((mkRat (96103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 7, 28, 5, 467], ⟨areaIndex (2, 3, 4), true, ((mkRat (83421) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [34, 473, 29, 31, 477], ⟨areaIndex (3, 5, 9), true, ((mkRat (69943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [456, 2, 18, 7, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (217117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [29, 10, 460, 462, 113], ⟨areaIndex (0, 5, 8), true, ((mkRat (145983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [29, 12, 457, 488, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (6861) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [28, 455, 34, 479, 467], ⟨areaIndex (4, 8, 9), true, ((mkRat (17587) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 17, 485, 3, 7, 14, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (12763) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [463, 26, 42, 7, 484, 25, 113], ⟨areaIndex (0, 6, 7), true, ((mkRat (35467) 200000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [489, 28, 481, 25, 43, 456, 113], ⟨areaIndex (6, 8, 9), true, ((mkRat (47931) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 483, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (166887) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [12, 392, 493], ⟨areaIndex (0, 8, 9), true, ((mkRat (17539) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 34, 490], ⟨areaIndex (3, 4, 8), true, ((mkRat (40837) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 493], ⟨areaIndex (3, 6, 8), true, ((mkRat (140931) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [42, 489, 472], ⟨areaIndex (5, 7, 8), true, ((mkRat (83379) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [475, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (89733) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 491, 462, 3, 487, 18, 496], ⟨areaIndex (4, 5, 8), true, ((mkRat (63703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [49, 17, 10, 3, 494, 482], ⟨areaIndex (0, 2, 5), true, ((mkRat (5911) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 4, 9, false⟩, [49, 17, 10, 3, 470, 62], ⟨areaIndex (4, 5, 9), false, ((mkRat (296319) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 1, false⟩, [55, 497, 12, 471, 48, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (668449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [55, 497, 12, 471, 488, 29], ⟨areaIndex (5, 6, 8), true, ((mkRat (109779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 34, 495, 78, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (129741) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 6, 4, 5, false⟩, [99, 493, 392, 12, 10, 500, 480], ⟨areaIndex (4, 5, 6), true, ((mkRat (132587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [502, 43, 40, 506, 41, 498, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (130743) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 501, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (13351) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [40, 499, 392], ⟨areaIndex (0, 4, 9), true, ((mkRat (27149) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [506, 40, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (318587) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [42, 504, 507], ⟨areaIndex (5, 7, 8), true, ((mkRat (166761) 500000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [504, 43, 493], ⟨areaIndex (5, 8, 9), true, ((mkRat (298641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 508, 48], ⟨areaIndex (0, 2, 4), true, ((mkRat (305669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [513, 3, 10, 508, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (2309) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 7, 28, 5, 505], ⟨areaIndex (2, 3, 4), true, ((mkRat (2607) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [496, 2, 18, 7, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (1737) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [29, 10, 500, 462, 113], ⟨areaIndex (0, 5, 8), true, ((mkRat (29197) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [28, 495, 34, 509, 505], ⟨areaIndex (4, 8, 9), true, ((mkRat (140703) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 17, 515, 3, 7, 14, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (20421) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [496, 3, 516, 519, 9, 17, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (23623) 200000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [504, 28, 512, 25, 43, 496, 113], ⟨areaIndex (6, 8, 9), true, ((mkRat (23967) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 514, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (20861) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [519, 462, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (15801) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [520, 3, 517], ⟨areaIndex (0, 1, 8), true, ((mkRat (3571) 10000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [12, 392, 521], ⟨areaIndex (0, 8, 9), true, ((mkRat (175393) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 34, 518], ⟨areaIndex (3, 4, 8), true, ((mkRat (326703) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 521], ⟨areaIndex (3, 6, 8), true, ((mkRat (70467) 250000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [504, 43, 521], ⟨areaIndex (5, 8, 9), true, ((mkRat (298647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 519, 462, 3, 516, 18, 526], ⟨areaIndex (4, 5, 8), true, ((mkRat (7963) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [49, 17, 10, 3, 523, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (4852) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 8, true⟩, [503, 19, 463, 3, 50, 12], ⟨areaIndex (0, 5, 8), false, ((mkRat (623751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [55, 527, 12, 471, 517, 29], ⟨areaIndex (5, 6, 8), true, ((mkRat (5489) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 34, 525, 78, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (259479) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 5, false⟩, [67, 528, 34, 486, 110, 531], ⟨areaIndex (0, 5, 9), false, ((mkRat (327633) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [502, 43, 40, 506, 41, 511, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (16343) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 9, 8), 6, 3, 5, true⟩, [405, 521, 43, 532, 29, 486], ⟨areaIndex (3, 5, 6), true, ((mkRat (68837) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [519, 530, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (505633) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [492, 12, 535], ⟨areaIndex (0, 7, 8), true, ((mkRat (401079) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [42, 532, 535], ⟨areaIndex (5, 7, 8), true, ((mkRat (83381) 250000))⟩⟩,
    ⟨.relation (.fan (5, 8, 9) 6), [532, 43, 521], ⟨areaIndex (5, 8, 9), true, ((mkRat (37331) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 522, 48], ⟨areaIndex (0, 2, 4), true, ((mkRat (30567) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 8⟩), [5, 524, 9, 522, 48], ⟨areaIndex (0, 2, 8), true, ((mkRat (5297) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [526, 2, 18, 7, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (102349) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [526, 2, 18, 7, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (217127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [28, 525, 34, 509, 533], ⟨areaIndex (4, 8, 9), true, ((mkRat (70353) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [475, 526, 12, 543, 524, 25, 53], ⟨areaIndex (1, 6, 8), true, ((mkRat (150199) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [532, 28, 540, 25, 43, 526, 113], ⟨areaIndex (6, 8, 9), true, ((mkRat (9587) 100000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 6 7), [25, 539, 418, 529, 26, 532, 67], ⟨areaIndex (4, 6, 7), true, ((mkRat (96709) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [7, 43, 10, 31, 530, 40, 113], ⟨areaIndex (0, 6, 9), true, ((mkRat (161919) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [12, 549, 547], ⟨areaIndex (0, 8, 9), true, ((mkRat (350789) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 34, 545], ⟨areaIndex (3, 4, 8), true, ((mkRat (163353) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 547], ⟨areaIndex (3, 6, 8), true, ((mkRat (28187) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [506, 548, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (40287) 125000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [532, 43, 547], ⟨areaIndex (5, 8, 9), true, ((mkRat (5973) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [55, 552, 12, 471, 55], ⟨areaIndex (0, 3, 6), false, ((mkRat (293937) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 8, true⟩, [55, 552, 12, 471, 544, 551], ⟨areaIndex (4, 6, 8), true, ((mkRat (95129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 34, 550, 78, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (103791) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 3, true⟩, [55, 34, 550, 78, 537, 60], ⟨areaIndex (1, 3, 9), false, ((mkRat (426431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [55, 34, 550, 78, 2, 543, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (75833) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 5, false⟩, [55, 34, 550, 78, 530, 67], ⟨areaIndex (3, 5, 9), false, ((mkRat (102769) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 4, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 4, 8) false .box), ((mkRat (394577) 500000))⟩, ⟨.seed (.cost (2, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (22557383) 28343750))⟩⟩) ⟨areaIndex (3, 4, 8), areaIndex (2, 3, 8), areaIndex (2, 4, 8), (mkRat (20164) 15625)⟩, [551, 64], ⟨areaIndex (2, 4, 8), true, ((mkRat (73519) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 541 (0, 2, 4) true, [((mkRat (-30567) 100000), []), (1, [1])]⟩,
    ⟨.endpoint 522 (0, 1, 2) false, [((mkRat (-20861) 62500), []), (1, [0, 1])]⟩,
    ⟨.endpoint 9 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 537 (0, 1, 3) false, [((mkRat (-505633) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 561 (2, 4, 8) false, [((mkRat (-73519) 500000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 26 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 551 (3, 4, 8) false, [((mkRat (-663353) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 41 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 70 (0, 1, 5) false, [((mkRat (108211) 500000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 514 (0, 2, 5) true, [((mkRat (-2309) 15625), []), (1, [1, 5])]⟩,
    ⟨.endpoint 17 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 418 (3, 6, 7) false, [((mkRat (-137251) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 556 (4, 6, 8) true, [((mkRat (-95129) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 475 (0, 1, 6) false, [((mkRat (-73961) 250000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 33 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 545 (4, 8, 9) false, [((mkRat (-70353) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 28 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 34 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 463 (0, 5, 6) false, [((mkRat (-27461) 250000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 536 (3, 5, 6) false, [((mkRat (-68837) 500000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 42 (5, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 9]), (1, [5, 6]), (-1, [5, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 43 (5, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 13]), (1, [5, 6]), (-1, [5, 12]), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 10 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 546 (1, 6, 8) true, [((mkRat (-150199) 1000000), []), (-1, [0, 6]), (1, [0, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 553 (4, 5, 7) true, [((mkRat (-40287) 125000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 29 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 552 (3, 6, 8) false, [((mkRat (-28187) 100000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 510 (4, 5, 9) true, [((mkRat (-318587) 1000000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 471 (0, 3, 6) true, [((mkRat (-79207) 250000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 555 (0, 3, 6) true, [((mkRat (293937) 500000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 554 (5, 8, 9) false, [((mkRat (-5973) 20000), []), (-1, [4, 11]), (1, [4, 13]), (1, [5, 10]), (-1, [5, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.pentagon ⟨⟨(3, 9, 4, 1, 0), true, ((mkRat (3049) 10000), (mkRat (1947) 5000), (mkRat (2641) 5000)), ⟨.record 28, (mkRat (93) 1000)⟩, ⟨.record 559, (mkRat (75833) 500000)⟩, ⟨.record 2, (mkRat (279) 1000)⟩, ⟨.record 78, (mkRat (99531) 500000)⟩, ⟨.record 558, (mkRat (426431) 1000000)⟩, ⟨.record 537, (mkRat (505633) 1000000)⟩, ⟨.record 117, (mkRat (175807) 200000)⟩⟩, true, ⟨.record 557, (mkRat (103791) 200000)⟩⟩, [((mkRat (-780441) 800000), [0]), ((mkRat (239121) 160000), [0, 12])]⟩,
    ⟨.pentagon ⟨⟨(2, 3, 7, 8, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (6333) 10000)), ⟨.record 22, (mkRat (93) 1000)⟩, ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 538, (mkRat (401079) 1000000)⟩, ⟨.record 5, (mkRat (93) 1000)⟩, ⟨.record 64, (mkRat (709690549) 1000000000)⟩, ⟨.record 542, (mkRat (5297) 20000)⟩, ⟨.record 55, (mkRat (962743549) 1000000000)⟩⟩, false, ⟨.record 52, 1⟩⟩, [(1, [1, 2]), ((mkRat (-154529761) 100000000), [1, 11]), ((mkRat (-154529761) 100000000), [2, 10]), ((mkRat (154529761) 100000000), [11])]⟩,
    ⟨.pentagon ⟨⟨(3, 9, 4, 5, 0), true, ((mkRat (3049) 10000), (mkRat (1411) 2500), (mkRat (3049) 10000)), ⟨.record 28, (mkRat (93) 1000)⟩, ⟨.record 510, (mkRat (318587) 1000000)⟩, ⟨.record 10, (mkRat (93) 1000)⟩, ⟨.record 78, (mkRat (99531) 500000)⟩, ⟨.record 560, (mkRat (102769) 250000)⟩, ⟨.record 530, (mkRat (4852) 15625)⟩, ⟨.record 534, (mkRat (327633) 500000)⟩⟩, true, ⟨.record 557, (mkRat (103791) 200000)⟩⟩, [((mkRat (10747383) 12500000), [2, 4]), ((mkRat (-34468641) 25000000), [4, 13]), ((mkRat (-10747383) 12500000), [5]), ((mkRat (34468641) 25000000), [5, 12])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 22 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 32 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 18 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 14 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 539 (5, 7, 8) true, [((mkRat (-83381) 250000), []), (1, [4, 9]), (-1, [4, 11]), (-1, [5, 8]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 47 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 12 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 4, 6) [9] false), [((mkRat (-449) 1000), []), (1, [2, 6]), (-1, [2, 8]), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (-1, [7]), (1, [8]), (1, [9])]⟩,
    ⟨.relation (.quad (3, 7, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    ⟨.relation (.quad (3, 7, 8, 6) [9] false), [((mkRat (-449) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    ⟨.endpoint 31 (3, 6, 9) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 12]), (-1, [6, 13]), (-1, [7]), (1, [7, 12]), (1, [13])]⟩,
    ⟨.endpoint 40 (4, 6, 9) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 13]), (-1, [6]), (1, [6, 13]), (-1, [7, 12]), (1, [12])]⟩],
    [⟨0, 1, true, ((mkRat (30567) 100000))⟩,
    ⟨1, 0, true, ((mkRat (20861) 62500))⟩,
    ⟨1, 1, true, ((mkRat (20861) 62500))⟩,
    ⟨2, 11, true, ((mkRat (91407) 125000))⟩,
    ⟨3, 0, true, ((mkRat (505633) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (693303) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (279) 1000))⟩,
    ⟨5, 10, true, ((mkRat (213019) 500000))⟩,
    ⟨6, 8, true, ((mkRat (680281) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (239981) 500000))⟩,
    ⟨7, 10, true, ((mkRat (127841) 200000))⟩,
    ⟨8, 9, false, ((mkRat (845811) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (312161) 1000000))⟩,
    ⟨10, 5, true, ((mkRat (2309) 15625))⟩,
    ⟨11, 5, false, ((mkRat (768899) 1000000))⟩,
    ⟨12, 6, false, ((mkRat (408841) 500000))⟩,
    ⟨13, 7, false, ((mkRat (174169) 200000))⟩,
    ⟨14, 6, true, ((mkRat (73961) 250000))⟩,
    ⟨15, 12, false, ((mkRat (54779) 62500))⟩,
    ⟨16, 13, false, ((mkRat (766717) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (566979) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (23587) 62500))⟩,
    ⟨18, 12, false, ((mkRat (430257) 500000))⟩,
    ⟨19, 5, true, ((mkRat (163039) 1000000))⟩,
    ⟨20, 7, true, ((mkRat (258869) 1000000))⟩,
    ⟨21, 7, true, ((mkRat (4407) 15625))⟩,
    ⟨22, 7, true, ((mkRat (157337) 500000))⟩,
    ⟨23, 4, false, ((mkRat (108211) 500000))⟩,
    ⟨23, 5, true, ((mkRat (231101) 500000))⟩,
    ⟨24, 7, false, ((mkRat (425329) 500000))⟩,
    ⟨25, 5, false, ((mkRat (145987) 200000))⟩,
    ⟨25, 8, true, ((mkRat (69843) 100000))⟩,
    ⟨26, 2, false, ((mkRat (25111) 125000))⟩,
    ⟨26, 4, false, ((mkRat (18687) 100000))⟩,
    ⟨26, 10, true, ((mkRat (162887) 250000))⟩,
    ⟨26, 11, true, ((mkRat (90613) 100000))⟩,
    ⟨27, 6, false, ((mkRat (660427) 1000000))⟩,
    ⟨28, 5, false, ((mkRat (18127) 25000))⟩,
    ⟨28, 12, true, ((mkRat (159149) 250000))⟩,
    ⟨29, 7, true, ((mkRat (344341) 1000000))⟩,
    ⟨30, 7, false, ((mkRat (360273) 500000))⟩,
    ⟨31, 13, false, ((mkRat (666513) 1000000))⟩,
    ⟨32, 5, false, ((mkRat (711911) 1000000))⟩,
    ⟨33, 5, false, ((mkRat (140419) 200000))⟩,
    ⟨34, 8, true, ((mkRat (99259) 125000))⟩,
    ⟨35, 12, true, ((mkRat (326379) 500000))⟩,
    ⟨36, 1, false, ((mkRat (999563) 1000000))⟩,
    ⟨37, 12, true, ((mkRat (656999) 1000000))⟩,
    ⟨38, 1, true, ((mkRat (14467) 31250))⟩,
    ⟨38, 2, true, ((mkRat (1163) 12500))⟩,
    ⟨39, 1, false, ((mkRat (459971) 500000))⟩,
    ⟨40, 10, false, ((mkRat (876457) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (240001) 500000))⟩,
    ⟨8, 9, false, ((mkRat (844341) 1000000))⟩,
    ⟨41, 0, false, ((mkRat (55511) 62500))⟩,
    ⟨42, 4, true, ((mkRat (26177) 250000))⟩,
    ⟨43, 5, false, ((mkRat (685991) 1000000))⟩,
    ⟨44, 9, false, ((mkRat (732779) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (333091) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (854629) 1000000))⟩,
    ⟨45, 8, true, ((mkRat (803259) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (101223) 250000))⟩,
    ⟨20, 7, true, ((mkRat (193417) 500000))⟩,
    ⟨21, 7, true, ((mkRat (570619) 1000000))⟩,
    ⟨23, 3, true, ((mkRat (288207) 1000000))⟩,
    ⟨23, 4, false, ((mkRat (91529) 500000))⟩,
    ⟨23, 5, true, ((mkRat (15353) 31250))⟩,
    ⟨46, 6, true, ((mkRat (92957) 200000))⟩,
    ⟨26, 2, false, ((mkRat (182179) 1000000))⟩,
    ⟨26, 4, false, ((mkRat (90279) 500000))⟩,
    ⟨26, 10, true, ((mkRat (703723) 1000000))⟩,
    ⟨26, 11, true, ((mkRat (461581) 500000))⟩,
    ⟨27, 6, false, ((mkRat (624161) 1000000))⟩,
    ⟨28, 12, true, ((mkRat (170103) 250000))⟩,
    ⟨30, 7, false, ((mkRat (43849) 62500))⟩,
    ⟨31, 13, false, ((mkRat (629587) 1000000))⟩,
    ⟨47, 1, false, ((mkRat (55511) 62500))⟩,
    ⟨48, 3, false, ((mkRat (80479) 200000))⟩,
    ⟨32, 5, false, ((mkRat (672509) 1000000))⟩,
    ⟨33, 5, false, ((mkRat (128593) 200000))⟩,
    ⟨49, 8, true, ((mkRat (41629) 50000))⟩,
    ⟨49, 9, true, ((mkRat (254839) 500000))⟩,
    ⟨50, 8, true, ((mkRat (169229) 200000))⟩,
    ⟨51, 6, false, ((mkRat (557913) 1000000))⟩,
    ⟨51, 8, true, ((mkRat (113359) 125000))⟩,
    ⟨38, 1, true, ((mkRat (255243) 500000))⟩,
    ⟨38, 2, true, ((mkRat (26177) 250000))⟩,
    ⟨4, 0, true, ((mkRat (173337) 250000))⟩,
    ⟨4, 3, true, ((mkRat (157063) 500000))⟩,
    ⟨39, 1, false, ((mkRat (433727) 500000))⟩,
    ⟨40, 10, false, ((mkRat (106491) 125000))⟩,
    ⟨6, 9, true, ((mkRat (7992) 15625))⟩,
    ⟨41, 0, false, ((mkRat (174391) 200000))⟩,
    ⟨42, 4, true, ((mkRat (3333) 31250))⟩,
    ⟨44, 9, false, ((mkRat (346913) 500000))⟩,
    ⟨15, 12, false, ((mkRat (842137) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (175443) 250000))⟩,
    ⟨17, 13, true, ((mkRat (111591) 250000))⟩,
    ⟨18, 12, false, ((mkRat (839617) 1000000))⟩,
    ⟨21, 7, true, ((mkRat (603493) 1000000))⟩,
    ⟨23, 4, false, ((mkRat (82863) 500000))⟩,
    ⟨23, 5, true, ((mkRat (496169) 1000000))⟩,
    ⟨46, 6, true, ((mkRat (517691) 1000000))⟩,
    ⟨46, 7, false, ((mkRat (82581) 125000))⟩,
    ⟨46, 10, false, ((mkRat (770371) 1000000))⟩,
    ⟨46, 11, true, ((mkRat (927907) 1000000))⟩,
    ⟨26, 2, false, ((mkRat (32171) 250000))⟩,
    ⟨26, 4, false, ((mkRat (124431) 1000000))⟩,
    ⟨26, 5, false, ((mkRat (141367) 250000))⟩,
    ⟨26, 10, true, ((mkRat (18243) 25000))⟩,
    ⟨26, 11, true, ((mkRat (982187) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (278617) 500000))⟩,
    ⟨52, 13, true, ((mkRat (14481) 31250))⟩,
    ⟨28, 12, true, ((mkRat (143949) 200000))⟩,
    ⟨53, 12, true, ((mkRat (369421) 500000))⟩,
    ⟨30, 7, false, ((mkRat (329791) 500000))⟩,
    ⟨31, 13, false, ((mkRat (304771) 500000))⟩,
    ⟨48, 3, false, ((mkRat (394607) 1000000))⟩,
    ⟨49, 8, true, ((mkRat (19) 20))⟩,
    ⟨49, 9, true, ((mkRat (628559) 1000000))⟩,
    ⟨51, 2, false, ((mkRat (29921) 250000))⟩,
    ⟨51, 6, false, ((mkRat (525759) 1000000))⟩,
    ⟨51, 7, false, ((mkRat (78777) 125000))⟩,
    ⟨51, 8, true, ((mkRat (247983) 250000))⟩,
    ⟨51, 9, true, ((mkRat (667103) 1000000))⟩,
    ⟨51, 11, true, ((mkRat (15391) 15625))⟩],
    [((mkRat (173337) 250000), (mkRat (174391) 200000)), ((mkRat (255243) 500000), (mkRat (433727) 500000)), ((mkRat (26177) 250000), (mkRat (29921) 250000)), ((mkRat (157063) 500000), (mkRat (394607) 1000000)), ((mkRat (3333) 31250), (mkRat (124431) 1000000)), ((mkRat (496169) 1000000), (mkRat (141367) 250000)), ((mkRat (517691) 1000000), (mkRat (525759) 1000000)), ((mkRat (603493) 1000000), (mkRat (78777) 125000)), ((mkRat (247983) 250000), 1), ((mkRat (667103) 1000000), (mkRat (346913) 500000)), ((mkRat (18243) 25000), (mkRat (770371) 1000000)), ((mkRat (15391) 15625), 1), ((mkRat (369421) 500000), (mkRat (839617) 1000000)), ((mkRat (14481) 31250), (mkRat (304771) 500000))]⟩⟩

def bittt_node_rmmppmmppEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-120319150049) 250000000000)),
    .box (0, 3, 6) true ((mkRat (-135142014961) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-90725819743) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-33625419361) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-249156230003) 500000000000)),
    .box (0, 5, 7) false ((mkRat (-202916222751) 500000000000)),
    .box (0, 5, 8) false ((mkRat (-5940836067) 25000000000)),
    .box (0, 5, 9) false ((mkRat (-18171535981) 62500000000)),
    .box (0, 6, 7) false ((mkRat (-116919377271) 500000000000)),
    .box (0, 6, 9) false ((mkRat (-15676722841) 125000000000)),
    .box (0, 8, 9) false ((mkRat (-129101811063) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-72456841877) 250000000000)),
    .box (1, 3, 5) false ((mkRat (-341468351) 6250000000)),
    .box (1, 3, 6) true ((mkRat (-120981926261) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-73623205091) 500000000000)),
    .box (1, 5, 6) true ((mkRat (-2200863103) 40000000000)),
    .box (1, 5, 7) true ((mkRat (-24716514513) 200000000000)),
    .box (1, 5, 8) true ((mkRat (-1944149829) 15625000000)),
    .box (1, 5, 9) true ((mkRat (-16467364981) 250000000000)),
    .box (1, 6, 7) true ((mkRat (-48824106069) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-49266680789) 250000000000))],
   .unsigned (1, 6, 9) ((mkRat (89556410671) 1000000000000)) ((mkRat (3712843173) 50000000000))⟩

def bittt_node_rmmppmmppStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmppmmppStage0Facts0 : List SFact := (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmppmmppStage0SignData1 : List SignStep := (bittt_node_rmmppmmppStage0.signs.drop 0).take 8
def bittt_node_rmmppmmppStage0Facts1 : List SFact := bittt_node_rmmppmmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmppStage0Facts0
theorem bittt_node_rmmppmmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts0 bittt_node_rmmppmmppStage0SignData1 = some bittt_node_rmmppmmppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppmmppStage0SignData2 : List SignStep := (bittt_node_rmmppmmppStage0.signs.drop 8).take 8
def bittt_node_rmmppmmppStage0Facts2 : List SFact := bittt_node_rmmppmmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmppStage0Facts1
theorem bittt_node_rmmppmmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts1 bittt_node_rmmppmmppStage0SignData2 = some bittt_node_rmmppmmppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppmmppStage0SignData3 : List SignStep := (bittt_node_rmmppmmppStage0.signs.drop 16).take 8
def bittt_node_rmmppmmppStage0Facts3 : List SFact := bittt_node_rmmppmmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmppStage0Facts2
theorem bittt_node_rmmppmmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts2 bittt_node_rmmppmmppStage0SignData3 = some bittt_node_rmmppmmppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppmmppStage0SignData4 : List SignStep := (bittt_node_rmmppmmppStage0.signs.drop 24).take 8
def bittt_node_rmmppmmppStage0Facts4 : List SFact := bittt_node_rmmppmmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmppStage0Facts3
theorem bittt_node_rmmppmmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts3 bittt_node_rmmppmmppStage0SignData4 = some bittt_node_rmmppmmppStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppmmppStage0SignData5 : List SignStep := (bittt_node_rmmppmmppStage0.signs.drop 32).take 7
def bittt_node_rmmppmmppStage0Facts5 : List SFact := bittt_node_rmmppmmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmppStage0Facts4
theorem bittt_node_rmmppmmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts4 bittt_node_rmmppmmppStage0SignData5 = some bittt_node_rmmppmmppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts0 bittt_node_rmmppmmppStage0.signs = some bittt_node_rmmppmmppStage0Facts5 := by
  let chunks := bittt_node_rmmppmmppStage0SignData1 ++ (bittt_node_rmmppmmppStage0SignData2 ++ (bittt_node_rmmppmmppStage0SignData3 ++ (bittt_node_rmmppmmppStage0SignData4 ++ (bittt_node_rmmppmmppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppmmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts0 steps = some bittt_node_rmmppmmppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppmmppStage0Signs1_checked (replaySigns_compose bittt_node_rmmppmmppStage0Signs2_checked (replaySigns_compose bittt_node_rmmppmmppStage0Signs3_checked (replaySigns_compose bittt_node_rmmppmmppStage0Signs4_checked (bittt_node_rmmppmmppStage0Signs5_checked)))))

theorem bittt_node_rmmppmmppStage0Seeds0_checked :
    (listSlice bittt_node_rmmppmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Seeds1_checked :
    (listSlice bittt_node_rmmppmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Seeds2_checked :
    (listSlice bittt_node_rmmppmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Seeds3_checked :
    (listSlice bittt_node_rmmppmmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Seeds4_checked :
    (listSlice bittt_node_rmmppmmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Seeds5_checked :
    (listSlice bittt_node_rmmppmmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Seeds6_checked :
    (listSlice bittt_node_rmmppmmppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Seeds7_checked :
    (listSlice bittt_node_rmmppmmppStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Seeds8_checked :
    (listSlice bittt_node_rmmppmmppStage0.area.seeds (64,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Seeds_checked : bittt_node_rmmppmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmppStage0Seeds0_checked, bittt_node_rmmppmmppStage0Seeds1_checked, bittt_node_rmmppmmppStage0Seeds2_checked, bittt_node_rmmppmmppStage0Seeds3_checked, bittt_node_rmmppmmppStage0Seeds4_checked, bittt_node_rmmppmmppStage0Seeds5_checked, bittt_node_rmmppmmppStage0Seeds6_checked, bittt_node_rmmppmmppStage0Seeds7_checked, bittt_node_rmmppmmppStage0Seeds8_checked]

def bittt_node_rmmppmmppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (307607) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (93) 1000))⟩,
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
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨458, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨589, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨28, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨134, false, ((mkRat (176582786893) 226750000000))⟩,
    ⟨138, false, ((mkRat (440854711739) 500000000000))⟩,
    ⟨147, false, ((mkRat (21367) 31250))⟩,
    ⟨149, false, ((mkRat (305130136261) 500000000000))⟩,
    ⟨189, false, ((mkRat (76060518713) 125000000000))⟩,
    ⟨238, false, ((mkRat (709690549) 1000000000))⟩,
    ⟨345, false, ((mkRat (90743717747) 113375000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨358, false, ((mkRat (51141158089) 62500000000))⟩,
    ⟨589, false, ((mkRat (630031424701) 1000000000000))⟩,
    ⟨145, false, ((mkRat (108211) 500000))⟩,
    ⟨15, false, ((mkRat (108211) 500000))⟩,
    ⟨39, false, ((mkRat (73843) 125000))⟩,
    ⟨359, false, ((mkRat (446259) 1000000))⟩,
    ⟨25, true, ((mkRat (64477) 500000))⟩,
    ⟨35, true, ((mkRat (66191) 250000))⟩,
    ⟨134, true, ((mkRat (30167) 250000))⟩,
    ⟨137, true, ((mkRat (97891) 1000000))⟩,
    ⟨234, true, ((mkRat (5863) 40000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨359, true, ((mkRat (126423) 1000000))⟩,
    ⟨134, true, ((mkRat (94293) 500000))⟩,
    ⟨48, true, ((mkRat (200037) 1000000))⟩,
    ⟨57, true, ((mkRat (79927) 500000))⟩,
    ⟨59, true, ((mkRat (79927) 500000))⟩,
    ⟨58, true, ((mkRat (55701) 500000))⟩,
    ⟨568, true, ((mkRat (99323) 1000000))⟩,
    ⟨678, true, ((mkRat (53209) 500000))⟩,
    ⟨489, true, ((mkRat (58143) 500000))⟩,
    ⟨135, true, ((mkRat (100219) 1000000))⟩,
    ⟨158, true, ((mkRat (223) 2000))⟩,
    ⟨67, true, ((mkRat (148369) 1000000))⟩,
    ⟨356, true, ((mkRat (30803) 250000))⟩,
    ⟨36, true, ((mkRat (47973) 250000))⟩,
    ⟨69, true, ((mkRat (138947) 1000000))⟩,
    ⟨189, true, ((mkRat (11533) 100000))⟩,
    ⟨12, true, ((mkRat (157477) 500000))⟩,
    ⟨13, true, ((mkRat (457983) 1000000))⟩,
    ⟨18, true, ((mkRat (157951) 500000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨89, false, ((mkRat (335341) 500000))⟩,
    ⟨89, true, ((mkRat (324947) 1000000))⟩,
    ⟨138, true, ((mkRat (30133) 100000))⟩,
    ⟨345, true, ((mkRat (77303) 250000))⟩,
    ⟨348, true, ((mkRat (151143) 500000))⟩,
    ⟨578, true, ((mkRat (298741) 1000000))⟩,
    ⟨46, true, ((mkRat (5289) 31250))⟩,
    ⟨458, true, ((mkRat (12319) 100000))⟩,
    ⟨589, false, ((mkRat (72899) 125000))⟩,
    ⟨25, true, ((mkRat (137263) 1000000))⟩,
    ⟨35, true, ((mkRat (74879) 250000))⟩,
    ⟨35, false, ((mkRat (766901) 1000000))⟩,
    ⟨56, true, ((mkRat (10359) 100000))⟩,
    ⟨58, true, ((mkRat (59617) 500000))⟩,
    ⟨345, false, ((mkRat (356559) 500000))⟩,
    ⟨357, true, ((mkRat (9549) 62500))⟩,
    ⟨459, false, ((mkRat (599779) 1000000))⟩,
    ⟨568, true, ((mkRat (101593) 1000000))⟩,
    ⟨19, false, ((mkRat (175807) 200000))⟩,
    ⟨39, false, ((mkRat (544797) 1000000))⟩,
    ⟨189, true, ((mkRat (132221) 1000000))⟩,
    ⟨359, false, ((mkRat (434103) 1000000))⟩,
    ⟨489, true, ((mkRat (121351) 1000000))⟩,
    ⟨456, true, ((mkRat (62523) 500000))⟩,
    ⟨49, false, ((mkRat (839923) 1000000))⟩,
    ⟨359, true, ((mkRat (32587) 250000))⟩,
    ⟨36, true, ((mkRat (156859) 500000))⟩,
    ⟨367, true, ((mkRat (13111) 100000))⟩,
    ⟨678, true, ((mkRat (124901) 1000000))⟩,
    ⟨356, true, ((mkRat (133377) 1000000))⟩,
    ⟨137, true, ((mkRat (89847) 500000))⟩,
    ⟨57, true, ((mkRat (165749) 1000000))⟩,
    ⟨12, true, ((mkRat (323263) 1000000))⟩,
    ⟨13, true, ((mkRat (98547) 200000))⟩,
    ⟨16, true, ((mkRat (28959) 100000))⟩,
    ⟨17, true, ((mkRat (351749) 1000000))⟩,
    ⟨368, false, ((mkRat (278013) 500000))⟩,
    ⟨47, true, ((mkRat (410617) 1000000))⟩,
    ⟨348, true, ((mkRat (307351) 1000000))⟩,
    ⟨459, true, ((mkRat (155523) 500000))⟩,
    ⟨578, true, ((mkRat (159747) 500000))⟩,
    ⟨589, true, ((mkRat (287593) 1000000))⟩,
    ⟨24, true, ((mkRat (296859) 1000000))⟩,
    ⟨25, true, ((mkRat (14331) 100000))⟩,
    ⟨35, true, ((mkRat (307547) 1000000))⟩,
    ⟨56, true, ((mkRat (106037) 1000000))⟩,
    ⟨57, true, ((mkRat (176183) 1000000))⟩,
    ⟨234, true, ((mkRat (19867) 125000))⟩,
    ⟨359, true, ((mkRat (27677) 200000))⟩,
    ⟨134, true, ((mkRat (198161) 1000000))⟩,
    ⟨48, true, ((mkRat (105097) 500000))⟩,
    ⟨58, true, ((mkRat (28727) 200000))⟩,
    ⟨568, true, ((mkRat (13583) 125000))⟩,
    ⟨489, true, ((mkRat (128249) 1000000))⟩,
    ⟨356, true, ((mkRat (135339) 1000000))⟩,
    ⟨135, true, ((mkRat (101369) 1000000))⟩,
    ⟨158, true, ((mkRat (115431) 1000000))⟩,
    ⟨67, true, ((mkRat (43439) 250000))⟩,
    ⟨467, true, ((mkRat (46551) 500000))⟩,
    ⟨69, true, ((mkRat (16153) 100000))⟩,
    ⟨12, true, ((mkRat (32931) 100000))⟩,
    ⟨13, true, ((mkRat (125479) 250000))⟩,
    ⟨16, true, ((mkRat (292037) 1000000))⟩,
    ⟨17, true, ((mkRat (362183) 1000000))⟩,
    ⟨18, true, ((mkRat (176033) 500000))⟩,
    ⟨47, true, ((mkRat (218053) 500000))⟩,
    ⟨89, true, ((mkRat (34753) 100000))⟩,
    ⟨348, true, ((mkRat (314249) 1000000))⟩,
    ⟨578, true, ((mkRat (65313) 200000))⟩,
    ⟨589, true, ((mkRat (36833) 125000))⟩,
    ⟨46, true, ((mkRat (177157) 1000000))⟩,
    ⟨458, true, ((mkRat (25091) 200000))⟩,
    ⟨589, false, ((mkRat (580531) 1000000))⟩,
    ⟨25, true, ((mkRat (36177) 250000))⟩,
    ⟨35, true, ((mkRat (309669) 1000000))⟩,
    ⟨56, true, ((mkRat (108431) 1000000))⟩,
    ⟨57, true, ((mkRat (36897) 200000))⟩,
    ⟨135, false, ((mkRat (492003) 1000000))⟩,
    ⟨357, true, ((mkRat (188993) 1000000))⟩,
    ⟨459, false, ((mkRat (592741) 1000000))⟩,
    ⟨39, false, ((mkRat (261107) 500000))⟩,
    ⟨489, true, ((mkRat (133741) 1000000))⟩,
    ⟨456, true, ((mkRat (131051) 1000000))⟩,
    ⟨359, true, ((mkRat (138713) 1000000))⟩,
    ⟨36, true, ((mkRat (316673) 1000000))⟩,
    ⟨367, true, ((mkRat (34311) 250000))⟩,
    ⟨678, true, ((mkRat (25929) 200000))⟩,
    ⟨356, true, ((mkRat (137141) 1000000))⟩,
    ⟨138, true, ((mkRat (429411) 1000000))⟩,
    ⟨12, true, ((mkRat (82677) 250000))⟩,
    ⟨13, true, ((mkRat (252019) 500000))⟩,
    ⟨16, true, ((mkRat (294431) 1000000))⟩,
    ⟨17, true, ((mkRat (74097) 200000))⟩,
    ⟨368, false, ((mkRat (553071) 1000000))⟩,
    ⟨47, true, ((mkRat (88803) 200000))⟩,
    ⟨49, true, ((mkRat (431687) 1000000))⟩,
    ⟨348, true, ((mkRat (319741) 1000000))⟩,
    ⟨459, true, ((mkRat (317051) 1000000))⟩,
    ⟨578, true, ((mkRat (331309) 1000000))⟩,
    ⟨24, true, ((mkRat (303099) 1000000))⟩,
    ⟨25, true, ((mkRat (146473) 1000000))⟩,
    ⟨35, true, ((mkRat (310159) 1000000))⟩,
    ⟨56, true, ((mkRat (13623) 125000))⟩,
    ⟨57, true, ((mkRat (188231) 1000000))⟩,
    ⟨234, true, ((mkRat (16581) 100000))⟩,
    ⟨359, true, ((mkRat (69879) 500000))⟩,
    ⟨134, true, ((mkRat (101173) 500000))⟩,
    ⟨48, true, ((mkRat (214633) 1000000))⟩,
    ⟨58, true, ((mkRat (145071) 1000000))⟩,
    ⟨356, true, ((mkRat (137337) 1000000))⟩,
    ⟨568, true, ((mkRat (2727) 25000))⟩,
    ⟨489, true, ((mkRat (138769) 1000000))⟩,
    ⟨135, true, ((mkRat (12751) 125000))⟩,
    ⟨158, true, ((mkRat (23437) 200000))⟩,
    ⟨67, true, ((mkRat (1103) 6250))⟩,
    ⟨689, true, ((mkRat (94351) 1000000))⟩,
    ⟨139, true, ((mkRat (93459) 1000000))⟩,
    ⟨467, true, ((mkRat (9589) 100000))⟩,
    ⟨69, true, ((mkRat (16187) 100000))⟩,
    ⟨12, true, ((mkRat (332473) 1000000))⟩,
    ⟨13, true, ((mkRat (505167) 1000000))⟩,
    ⟨16, true, ((mkRat (36873) 125000))⟩,
    ⟨17, true, ((mkRat (374231) 1000000))⟩,
    ⟨18, true, ((mkRat (44407) 125000))⟩,
    ⟨47, true, ((mkRat (449527) 1000000))⟩,
    ⟨89, true, ((mkRat (349221) 1000000))⟩,
    ⟨348, true, ((mkRat (324769) 1000000))⟩,
    ⟨368, true, ((mkRat (280351) 1000000))⟩,
    ⟨578, true, ((mkRat (13269) 40000))⟩,
    ⟨46, true, ((mkRat (35789) 200000))⟩,
    ⟨458, true, ((mkRat (63481) 500000))⟩,
    ⟨589, false, ((mkRat (580369) 1000000))⟩,
    ⟨25, true, ((mkRat (146881) 1000000))⟩,
    ⟨35, true, ((mkRat (15521) 50000))⟩,
    ⟨56, true, ((mkRat (4381) 40000))⟩,
    ⟨57, true, ((mkRat (190371) 1000000))⟩,
    ⟨135, false, ((mkRat (122759) 250000))⟩,
    ⟨568, true, ((mkRat (27321) 250000))⟩,
    ⟨39, false, ((mkRat (520523) 1000000))⟩,
    ⟨189, true, ((mkRat (190079) 1000000))⟩,
    ⟨456, true, ((mkRat (16533) 125000))⟩,
    ⟨49, false, ((mkRat (839837) 1000000))⟩,
    ⟨359, true, ((mkRat (13979) 100000))⟩,
    ⟨36, true, ((mkRat (316791) 1000000))⟩,
    ⟨678, true, ((mkRat (26091) 200000))⟩,
    ⟨356, true, ((mkRat (137531) 1000000))⟩,
    ⟨138, true, ((mkRat (429931) 1000000))⟩,
    ⟨12, true, ((mkRat (332881) 1000000))⟩,
    ⟨13, true, ((mkRat (126357) 250000))⟩,
    ⟨16, true, ((mkRat (11821) 40000))⟩,
    ⟨17, true, ((mkRat (376371) 1000000))⟩,
    ⟨368, false, ((mkRat (552953) 1000000))⟩,
    ⟨47, true, ((mkRat (90263) 200000))⟩,
    ⟨49, true, ((mkRat (86763) 200000))⟩,
    ⟨459, true, ((mkRat (39783) 125000))⟩,
    ⟨578, true, ((mkRat (332739) 1000000))⟩,
    ⟨589, true, ((mkRat (59327) 200000))⟩,
    ⟨24, true, ((mkRat (7623) 25000))⟩,
    ⟨25, true, ((mkRat (36849) 250000))⟩,
    ⟨35, true, ((mkRat (3881) 12500))⟩,
    ⟨56, true, ((mkRat (2193) 20000))⟩,
    ⟨57, true, ((mkRat (191279) 1000000))⟩,
    ⟨234, true, ((mkRat (41587) 250000))⟩,
    ⟨359, true, ((mkRat (139853) 1000000))⟩,
    ⟨134, true, ((mkRat (51011) 250000))⟩,
    ⟨48, true, ((mkRat (108217) 500000))⟩,
    ⟨58, true, ((mkRat (145783) 1000000))⟩,
    ⟨356, true, ((mkRat (137543) 1000000))⟩,
    ⟨568, true, ((mkRat (109491) 1000000))⟩,
    ⟨489, true, ((mkRat (69951) 500000))⟩,
    ⟨135, true, ((mkRat (51029) 500000))⟩,
    ⟨158, true, ((mkRat (117853) 1000000))⟩,
    ⟨67, true, ((mkRat (88569) 500000))⟩,
    ⟨689, true, ((mkRat (47659) 500000))⟩,
    ⟨139, true, ((mkRat (93819) 1000000))⟩,
    ⟨467, true, ((mkRat (19289) 200000))⟩,
    ⟨69, true, ((mkRat (20239) 125000))⟩,
    ⟨12, true, ((mkRat (83349) 250000))⟩,
    ⟨13, true, ((mkRat (252769) 500000))⟩,
    ⟨16, true, ((mkRat (5913) 20000))⟩,
    ⟨17, true, ((mkRat (377279) 1000000))⟩,
    ⟨18, true, ((mkRat (89159) 250000))⟩,
    ⟨47, true, ((mkRat (28283) 62500))⟩,
    ⟨89, true, ((mkRat (35023) 100000))⟩,
    ⟨348, true, ((mkRat (162951) 500000))⟩,
    ⟨368, true, ((mkRat (140659) 500000))⟩,
    ⟨578, true, ((mkRat (166473) 500000))⟩,
    ⟨46, true, ((mkRat (179349) 1000000))⟩,
    ⟨458, true, ((mkRat (127257) 1000000))⟩,
    ⟨589, false, ((mkRat (580349) 1000000))⟩,
    ⟨25, true, ((mkRat (29503) 200000))⟩,
    ⟨35, true, ((mkRat (155253) 500000))⟩,
    ⟨56, true, ((mkRat (27443) 250000))⟩,
    ⟨57, true, ((mkRat (191769) 1000000))⟩,
    ⟨135, false, ((mkRat (490643) 1000000))⟩,
    ⟨459, false, ((mkRat (118539) 200000))⟩,
    ⟨568, true, ((mkRat (54819) 500000))⟩,
    ⟨39, false, ((mkRat (259757) 500000))⟩,
    ⟨189, true, ((mkRat (47713) 250000))⟩,
    ⟨456, true, ((mkRat (66253) 500000))⟩,
    ⟨49, false, ((mkRat (839769) 1000000))⟩,
    ⟨359, true, ((mkRat (27971) 200000))⟩,
    ⟨36, true, ((mkRat (316813) 1000000))⟩,
    ⟨367, true, ((mkRat (137247) 1000000))⟩,
    ⟨678, true, ((mkRat (2613) 20000))⟩,
    ⟨356, true, ((mkRat (137633) 1000000))⟩,
    ⟨138, true, ((mkRat (430143) 1000000))⟩,
    ⟨12, true, ((mkRat (66703) 200000))⟩,
    ⟨13, true, ((mkRat (126391) 250000))⟩,
    ⟨16, true, ((mkRat (73943) 250000))⟩,
    ⟨17, true, ((mkRat (377769) 1000000))⟩,
    ⟨368, false, ((mkRat (552931) 1000000))⟩,
    ⟨47, true, ((mkRat (113233) 250000))⟩,
    ⟨49, true, ((mkRat (434261) 1000000))⟩,
    ⟨459, true, ((mkRat (159253) 500000))⟩,
    ⟨578, true, ((mkRat (41661) 125000))⟩,
    ⟨589, true, ((mkRat (74489) 250000))⟩,
    ⟨24, true, ((mkRat (305451) 1000000))⟩,
    ⟨25, true, ((mkRat (29533) 200000))⟩,
    ⟨35, true, ((mkRat (19407) 62500))⟩,
    ⟨56, true, ((mkRat (109801) 1000000))⟩,
    ⟨57, true, ((mkRat (7679) 40000))⟩,
    ⟨234, true, ((mkRat (166671) 1000000))⟩,
    ⟨359, true, ((mkRat (34969) 250000))⟩,
    ⟨134, true, ((mkRat (204427) 1000000))⟩,
    ⟨48, true, ((mkRat (5421) 25000))⟩,
    ⟨58, true, ((mkRat (72959) 500000))⟩,
    ⟨568, true, ((mkRat (109677) 1000000))⟩,
    ⟨489, true, ((mkRat (70217) 500000))⟩,
    ⟨135, true, ((mkRat (12761) 125000))⟩,
    ⟨158, true, ((mkRat (14751) 125000))⟩,
    ⟨67, true, ((mkRat (22161) 125000))⟩,
    ⟨689, true, ((mkRat (47831) 500000))⟩,
    ⟨139, true, ((mkRat (46987) 500000))⟩,
    ⟨467, true, ((mkRat (96621) 1000000))⟩,
    ⟨69, true, ((mkRat (161917) 1000000))⟩,
    ⟨12, true, ((mkRat (66733) 200000))⟩,
    ⟨13, true, ((mkRat (316) 625))⟩,
    ⟨16, true, ((mkRat (295801) 1000000))⟩,
    ⟨17, true, ((mkRat (15119) 40000))⟩,
    ⟨18, true, ((mkRat (178463) 500000))⟩,
    ⟨47, true, ((mkRat (226629) 500000))⟩,
    ⟨89, true, ((mkRat (350579) 1000000))⟩,
    ⟨348, true, ((mkRat (163217) 500000))⟩,
    ⟨368, true, ((mkRat (140831) 500000))⟩,
    ⟨578, true, ((mkRat (333327) 1000000))⟩,
    ⟨46, true, ((mkRat (2243) 12500))⟩,
    ⟨458, true, ((mkRat (127351) 1000000))⟩,
    ⟨589, false, ((mkRat (580347) 1000000))⟩,
    ⟨25, true, ((mkRat (1477) 10000))⟩,
    ⟨35, true, ((mkRat (7763) 25000))⟩,
    ⟨56, true, ((mkRat (27457) 250000))⟩,
    ⟨57, true, ((mkRat (96049) 500000))⟩,
    ⟨135, false, ((mkRat (98111) 200000))⟩,
    ⟨459, false, ((mkRat (296329) 500000))⟩,
    ⟨568, true, ((mkRat (109729) 1000000))⟩,
    ⟨39, false, ((mkRat (103833) 200000))⟩,
    ⟨189, true, ((mkRat (191113) 1000000))⟩,
    ⟨456, true, ((mkRat (66281) 500000))⟩,
    ⟨49, false, ((mkRat (41987) 50000))⟩,
    ⟨36, true, ((mkRat (316823) 1000000))⟩,
    ⟨367, true, ((mkRat (549) 4000))⟩,
    ⟨678, true, ((mkRat (16339) 125000))⟩,
    ⟨356, true, ((mkRat (137659) 1000000))⟩,
    ⟨138, true, ((mkRat (43019) 100000))⟩,
    ⟨12, true, ((mkRat (3337) 10000))⟩,
    ⟨13, true, ((mkRat (63201) 125000))⟩,
    ⟨16, true, ((mkRat (73957) 250000))⟩,
    ⟨17, true, ((mkRat (189049) 500000))⟩,
    ⟨368, false, ((mkRat (552921) 1000000))⟩,
    ⟨47, true, ((mkRat (453349) 1000000))⟩,
    ⟨49, true, ((mkRat (434357) 1000000))⟩,
    ⟨459, true, ((mkRat (159281) 500000))⟩,
    ⟨578, true, ((mkRat (333441) 1000000))⟩,
    ⟨589, true, ((mkRat (298391) 1000000))⟩,
    ⟨24, true, ((mkRat (152803) 500000))⟩,
    ⟨25, true, ((mkRat (4617) 31250))⟩,
    ⟨35, true, ((mkRat (155261) 500000))⟩,
    ⟨56, true, ((mkRat (54917) 500000))⟩,
    ⟨57, true, ((mkRat (48037) 250000))⟩,
    ⟨234, true, ((mkRat (166783) 1000000))⟩,
    ⟨359, true, ((mkRat (139883) 1000000))⟩,
    ⟨134, true, ((mkRat (204607) 1000000))⟩,
    ⟨48, true, ((mkRat (217031) 1000000))⟩,
    ⟨58, true, ((mkRat (3649) 25000))⟩,
    ⟨568, true, ((mkRat (109741) 1000000))⟩,
    ⟨489, true, ((mkRat (2197) 15625))⟩,
    ⟨135, true, ((mkRat (102099) 1000000))⟩,
    ⟨158, true, ((mkRat (369) 3125))⟩,
    ⟨67, true, ((mkRat (177323) 1000000))⟩,
    ⟨689, true, ((mkRat (95797) 1000000))⟩,
    ⟨139, true, ((mkRat (94007) 1000000))⟩,
    ⟨467, true, ((mkRat (24169) 250000))⟩,
    ⟨69, true, ((mkRat (80959) 500000))⟩,
    ⟨12, true, ((mkRat (20859) 62500))⟩,
    ⟨13, true, ((mkRat (505621) 1000000))⟩,
    ⟨16, true, ((mkRat (147917) 500000))⟩,
    ⟨17, true, ((mkRat (94537) 250000))⟩,
    ⟨18, true, ((mkRat (4463) 12500))⟩,
    ⟨47, true, ((mkRat (453439) 1000000))⟩,
    ⟨89, true, ((mkRat (70143) 200000))⟩,
    ⟨348, true, ((mkRat (20413) 62500))⟩,
    ⟨368, true, ((mkRat (281797) 1000000))⟩,
    ⟨578, true, ((mkRat (333453) 1000000))⟩,
    ⟨46, true, ((mkRat (8973) 50000))⟩,
    ⟨458, true, ((mkRat (31847) 250000))⟩,
    ⟨589, false, ((mkRat (290173) 500000))⟩,
    ⟨25, true, ((mkRat (73877) 500000))⟩,
    ⟨35, true, ((mkRat (12421) 40000))⟩,
    ⟨56, true, ((mkRat (1373) 12500))⟩,
    ⟨57, true, ((mkRat (9609) 50000))⟩,
    ⟨135, false, ((mkRat (490513) 1000000))⟩,
    ⟨459, false, ((mkRat (592643) 1000000))⟩,
    ⟨568, true, ((mkRat (54881) 500000))⟩,
    ⟨39, false, ((mkRat (519029) 1000000))⟩,
    ⟨189, true, ((mkRat (95601) 500000))⟩,
    ⟨456, true, ((mkRat (132579) 1000000))⟩,
    ⟨49, false, ((mkRat (419867) 500000))⟩,
    ⟨36, true, ((mkRat (316827) 1000000))⟩,
    ⟨367, true, ((mkRat (137251) 1000000))⟩,
    ⟨678, true, ((mkRat (32683) 250000))⟩,
    ⟨356, true, ((mkRat (137669) 1000000))⟩,
    ⟨138, true, ((mkRat (430213) 1000000))⟩,
    ⟨12, true, ((mkRat (166877) 500000))⟩,
    ⟨13, true, ((mkRat (63203) 125000))⟩,
    ⟨16, true, ((mkRat (1849) 6250))⟩,
    ⟨17, true, ((mkRat (18909) 50000))⟩,
    ⟨368, false, ((mkRat (552917) 1000000))⟩,
    ⟨47, true, ((mkRat (453459) 1000000))⟩,
    ⟨49, true, ((mkRat (217189) 500000))⟩,
    ⟨459, true, ((mkRat (318579) 1000000))⟩,
    ⟨578, true, ((mkRat (166747) 500000))⟩,
    ⟨589, true, ((mkRat (298559) 1000000))⟩,
    ⟨24, true, ((mkRat (305651) 1000000))⟩,
    ⟨25, true, ((mkRat (147767) 1000000))⟩,
    ⟨35, true, ((mkRat (155263) 500000))⟩,
    ⟨56, true, ((mkRat (54921) 500000))⟩,
    ⟨57, true, ((mkRat (3003) 15625))⟩,
    ⟨234, true, ((mkRat (166827) 1000000))⟩,
    ⟨359, true, ((mkRat (27977) 200000))⟩,
    ⟨48, true, ((mkRat (217093) 1000000))⟩,
    ⟨58, true, ((mkRat (145977) 1000000))⟩,
    ⟨568, true, ((mkRat (109767) 1000000))⟩,
    ⟨489, true, ((mkRat (140673) 1000000))⟩,
    ⟨135, true, ((mkRat (102103) 1000000))⟩,
    ⟨158, true, ((mkRat (118103) 1000000))⟩,
    ⟨67, true, ((mkRat (44333) 250000))⟩,
    ⟨689, true, ((mkRat (19169) 200000))⟩,
    ⟨139, true, ((mkRat (94019) 1000000))⟩,
    ⟨467, true, ((mkRat (48349) 500000))⟩,
    ⟨12, true, ((mkRat (333767) 1000000))⟩,
    ⟨13, true, ((mkRat (505629) 1000000))⟩,
    ⟨16, true, ((mkRat (147921) 500000))⟩,
    ⟨17, true, ((mkRat (23637) 62500))⟩,
    ⟨18, true, ((mkRat (8927) 25000))⟩,
    ⟨47, true, ((mkRat (45349) 100000))⟩,
    ⟨89, true, ((mkRat (350763) 1000000))⟩,
    ⟨348, true, ((mkRat (326673) 1000000))⟩,
    ⟨368, true, ((mkRat (56369) 200000))⟩,
    ⟨578, true, ((mkRat (333499) 1000000))⟩,
    ⟨46, true, ((mkRat (35893) 200000))⟩,
    ⟨458, true, ((mkRat (127401) 1000000))⟩,
    ⟨25, true, ((mkRat (14777) 100000))⟩,
    ⟨35, true, ((mkRat (310527) 1000000))⟩,
    ⟨56, true, ((mkRat (27461) 250000))⟩,
    ⟨57, true, ((mkRat (96101) 500000))⟩,
    ⟨459, false, ((mkRat (592639) 1000000))⟩,
    ⟨568, true, ((mkRat (54887) 500000))⟩,
    ⟨39, false, ((mkRat (518981) 1000000))⟩,
    ⟨189, true, ((mkRat (47809) 250000))⟩,
    ⟨456, true, ((mkRat (26517) 200000))⟩,
    ⟨49, false, ((mkRat (209933) 250000))⟩,
    ⟨36, true, ((mkRat (79207) 250000))⟩,
    ⟨678, true, ((mkRat (6537) 50000))⟩,
    ⟨356, true, ((mkRat (17209) 125000))⟩,
    ⟨12, true, ((mkRat (33377) 100000))⟩,
    ⟨16, true, ((mkRat (73961) 250000))⟩,
    ⟨17, true, ((mkRat (189101) 500000))⟩,
    ⟨368, false, ((mkRat (138229) 250000))⟩,
    ⟨47, true, ((mkRat (90699) 200000))⟩,
    ⟨49, true, ((mkRat (434383) 1000000))⟩,
    ⟨459, true, ((mkRat (63717) 200000))⟩,
    ⟨589, true, ((mkRat (298619) 1000000))⟩,
    ⟨24, true, ((mkRat (61133) 200000))⟩,
    ⟨25, true, ((mkRat (73887) 500000))⟩,
    ⟨57, true, ((mkRat (96103) 500000))⟩,
    ⟨234, true, ((mkRat (83421) 500000))⟩,
    ⟨359, true, ((mkRat (69943) 500000))⟩,
    ⟨48, true, ((mkRat (217117) 1000000))⟩,
    ⟨58, true, ((mkRat (145983) 1000000))⟩,
    ⟨568, true, ((mkRat (6861) 62500))⟩,
    ⟨489, true, ((mkRat (17587) 125000))⟩,
    ⟨135, true, ((mkRat (12763) 125000))⟩,
    ⟨67, true, ((mkRat (35467) 200000))⟩,
    ⟨689, true, ((mkRat (47931) 500000))⟩,
    ⟨12, true, ((mkRat (166887) 500000))⟩,
    ⟨89, true, ((mkRat (17539) 50000))⟩,
    ⟨348, true, ((mkRat (40837) 125000))⟩,
    ⟨368, true, ((mkRat (140931) 500000))⟩,
    ⟨578, true, ((mkRat (83379) 250000))⟩,
    ⟨46, true, ((mkRat (89733) 500000))⟩,
    ⟨458, true, ((mkRat (63703) 500000))⟩,
    ⟨25, true, ((mkRat (5911) 40000))⟩,
    ⟨459, false, ((mkRat (296319) 500000))⟩,
    ⟨16, false, ((mkRat (668449) 1000000))⟩,
    ⟨568, true, ((mkRat (109779) 1000000))⟩,
    ⟨39, false, ((mkRat (129741) 250000))⟩,
    ⟨456, true, ((mkRat (132587) 1000000))⟩,
    ⟨678, true, ((mkRat (130743) 1000000))⟩,
    ⟨12, true, ((mkRat (13351) 40000))⟩,
    ⟨49, true, ((mkRat (27149) 62500))⟩,
    ⟨459, true, ((mkRat (318587) 1000000))⟩,
    ⟨578, true, ((mkRat (166761) 500000))⟩,
    ⟨589, true, ((mkRat (298641) 1000000))⟩,
    ⟨24, true, ((mkRat (305669) 1000000))⟩,
    ⟨25, true, ((mkRat (2309) 15625))⟩,
    ⟨234, true, ((mkRat (2607) 15625))⟩,
    ⟨48, true, ((mkRat (1737) 8000))⟩,
    ⟨58, true, ((mkRat (29197) 200000))⟩,
    ⟨489, true, ((mkRat (140703) 1000000))⟩,
    ⟨135, true, ((mkRat (20421) 200000))⟩,
    ⟨158, true, ((mkRat (23623) 200000))⟩,
    ⟨689, true, ((mkRat (23967) 250000))⟩,
    ⟨12, true, ((mkRat (20861) 62500))⟩,
    ⟨13, true, ((mkRat (15801) 31250))⟩,
    ⟨18, true, ((mkRat (3571) 10000))⟩,
    ⟨89, true, ((mkRat (175393) 500000))⟩,
    ⟨348, true, ((mkRat (326703) 1000000))⟩,
    ⟨368, true, ((mkRat (70467) 250000))⟩,
    ⟨589, true, ((mkRat (298647) 1000000))⟩,
    ⟨458, true, ((mkRat (7963) 62500))⟩,
    ⟨35, true, ((mkRat (4852) 15625))⟩,
    ⟨58, false, ((mkRat (623751) 1000000))⟩,
    ⟨568, true, ((mkRat (5489) 50000))⟩,
    ⟨39, false, ((mkRat (259479) 500000))⟩,
    ⟨59, false, ((mkRat (327633) 500000))⟩,
    ⟨678, true, ((mkRat (16343) 125000))⟩,
    ⟨356, true, ((mkRat (68837) 500000))⟩,
    ⟨13, true, ((mkRat (505633) 1000000))⟩,
    ⟨78, true, ((mkRat (401079) 1000000))⟩,
    ⟨578, true, ((mkRat (83381) 250000))⟩,
    ⟨589, true, ((mkRat (37331) 125000))⟩,
    ⟨24, true, ((mkRat (30567) 100000))⟩,
    ⟨28, true, ((mkRat (5297) 20000))⟩,
    ⟨134, true, ((mkRat (102349) 500000))⟩,
    ⟨48, true, ((mkRat (217127) 1000000))⟩,
    ⟨489, true, ((mkRat (70353) 500000))⟩,
    ⟨168, true, ((mkRat (150199) 1000000))⟩,
    ⟨689, true, ((mkRat (9587) 100000))⟩,
    ⟨467, true, ((mkRat (96709) 1000000))⟩,
    ⟨69, true, ((mkRat (161919) 1000000))⟩,
    ⟨89, true, ((mkRat (350789) 1000000))⟩,
    ⟨348, true, ((mkRat (163353) 500000))⟩,
    ⟨368, true, ((mkRat (28187) 100000))⟩,
    ⟨457, true, ((mkRat (40287) 125000))⟩,
    ⟨589, true, ((mkRat (5973) 20000))⟩,
    ⟨36, false, ((mkRat (293937) 500000))⟩,
    ⟨468, true, ((mkRat (95129) 1000000))⟩,
    ⟨39, false, ((mkRat (103791) 200000))⟩,
    ⟨139, false, ((mkRat (426431) 1000000))⟩,
    ⟨149, true, ((mkRat (75833) 500000))⟩,
    ⟨359, false, ((mkRat (102769) 250000))⟩,
    ⟨248, true, ((mkRat (73519) 500000))⟩]
theorem bittt_node_rmmppmmppStage0Records_eq : bittt_node_rmmppmmppStage0Records = bittt_node_rmmppmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppmmppStage0Area0_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area1_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area2_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area3_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area4_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area5_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area6_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area7_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area8_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area9_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area10_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area11_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area12_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area13_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area14_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area15_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area16_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area17_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area18_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area19_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area20_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area21_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area22_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area23_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area24_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area25_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area26_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area27_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area28_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area29_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area30_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area31_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area32_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area33_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area34_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area35_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area36_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area37_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area38_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area39_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area40_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area41_checked :
    bittt_node_rmmppmmppStage0.area.checkSlice .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records (492,1) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Area_checked :
    bittt_node_rmmppmmppStage0.area.check .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppmmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 1)] bittt_node_rmmppmmppStage0Records_eq (by decide +kernel) bittt_node_rmmppmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmppStage0Area0_checked, bittt_node_rmmppmmppStage0Area1_checked, bittt_node_rmmppmmppStage0Area2_checked, bittt_node_rmmppmmppStage0Area3_checked, bittt_node_rmmppmmppStage0Area4_checked, bittt_node_rmmppmmppStage0Area5_checked, bittt_node_rmmppmmppStage0Area6_checked, bittt_node_rmmppmmppStage0Area7_checked, bittt_node_rmmppmmppStage0Area8_checked, bittt_node_rmmppmmppStage0Area9_checked, bittt_node_rmmppmmppStage0Area10_checked, bittt_node_rmmppmmppStage0Area11_checked, bittt_node_rmmppmmppStage0Area12_checked, bittt_node_rmmppmmppStage0Area13_checked, bittt_node_rmmppmmppStage0Area14_checked, bittt_node_rmmppmmppStage0Area15_checked, bittt_node_rmmppmmppStage0Area16_checked, bittt_node_rmmppmmppStage0Area17_checked, bittt_node_rmmppmmppStage0Area18_checked, bittt_node_rmmppmmppStage0Area19_checked, bittt_node_rmmppmmppStage0Area20_checked, bittt_node_rmmppmmppStage0Area21_checked, bittt_node_rmmppmmppStage0Area22_checked, bittt_node_rmmppmmppStage0Area23_checked, bittt_node_rmmppmmppStage0Area24_checked, bittt_node_rmmppmmppStage0Area25_checked, bittt_node_rmmppmmppStage0Area26_checked, bittt_node_rmmppmmppStage0Area27_checked, bittt_node_rmmppmmppStage0Area28_checked, bittt_node_rmmppmmppStage0Area29_checked, bittt_node_rmmppmmppStage0Area30_checked, bittt_node_rmmppmmppStage0Area31_checked, bittt_node_rmmppmmppStage0Area32_checked, bittt_node_rmmppmmppStage0Area33_checked, bittt_node_rmmppmmppStage0Area34_checked, bittt_node_rmmppmmppStage0Area35_checked, bittt_node_rmmppmmppStage0Area36_checked, bittt_node_rmmppmmppStage0Area37_checked, bittt_node_rmmppmmppStage0Area38_checked, bittt_node_rmmppmmppStage0Area39_checked, bittt_node_rmmppmmppStage0Area40_checked, bittt_node_rmmppmmppStage0Area41_checked]

theorem bittt_node_rmmppmmppStage0Factors0_checked :
    (listSlice bittt_node_rmmppmmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Factors1_checked :
    (listSlice bittt_node_rmmppmmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Factors2_checked :
    (listSlice bittt_node_rmmppmmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Factors3_checked :
    (listSlice bittt_node_rmmppmmppStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Factors4_checked :
    (listSlice bittt_node_rmmppmmppStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Factors5_checked :
    (listSlice bittt_node_rmmppmmppStage0.coordinate.factors (40,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Factors6_checked :
    (listSlice bittt_node_rmmppmmppStage0.coordinate.factors (48,6)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Factors_checked : bittt_node_rmmppmmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmppStage0Factors0_checked, bittt_node_rmmppmmppStage0Factors1_checked, bittt_node_rmmppmmppStage0Factors2_checked, bittt_node_rmmppmmppStage0Factors3_checked, bittt_node_rmmppmmppStage0Factors4_checked, bittt_node_rmmppmmppStage0Factors5_checked, bittt_node_rmmppmmppStage0Factors6_checked]

def bittt_node_rmmppmmppStage0CutData1 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppmmppStage0CutBox1 : Box := [((mkRat (505633) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut1_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0CutData1 = some bittt_node_rmmppmmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData2 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppmmppStage0CutBox2 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (11027) 12500)), ((mkRat (213019) 500000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut2_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox1 bittt_node_rmmppmmppStage0CutData2 = some bittt_node_rmmppmmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData3 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppmmppStage0CutBox3 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (2309) 15625), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (127841) 200000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut3_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox2 bittt_node_rmmppmmppStage0CutData3 = some bittt_node_rmmppmmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData4 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppmmppStage0CutBox4 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (2309) 15625), (mkRat (768899) 1000000)), ((mkRat (73961) 250000), (mkRat (408841) 500000)), ((mkRat (25237) 100000), (mkRat (174169) 200000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (127841) 200000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (54779) 62500)), ((mkRat (313381) 1000000), (mkRat (766717) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut4_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox3 bittt_node_rmmppmmppStage0CutData4 = some bittt_node_rmmppmmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData5 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppmmppStage0CutBox5 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (163039) 1000000), (mkRat (768899) 1000000)), ((mkRat (73961) 250000), (mkRat (408841) 500000)), ((mkRat (258869) 1000000), (mkRat (174169) 200000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (127841) 200000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (566979) 1000000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (766717) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut5_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox4 bittt_node_rmmppmmppStage0CutData5 = some bittt_node_rmmppmmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData6 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppmmppStage0CutBox6 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (73961) 250000), (mkRat (408841) 500000)), ((mkRat (157337) 500000), (mkRat (425329) 500000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (127841) 200000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (566979) 1000000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (766717) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut6_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox5 bittt_node_rmmppmmppStage0CutData6 = some bittt_node_rmmppmmppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData7 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppmmppStage0CutBox7 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (25111) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (18687) 100000)), ((mkRat (231101) 500000), (mkRat (145987) 200000)), ((mkRat (73961) 250000), (mkRat (408841) 500000)), ((mkRat (157337) 500000), (mkRat (425329) 500000)), ((mkRat (69843) 100000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (162887) 250000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (566979) 1000000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (766717) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut7_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox6 bittt_node_rmmppmmppStage0CutData7 = some bittt_node_rmmppmmppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData8 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppmmppStage0CutBox8 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (25111) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (18687) 100000)), ((mkRat (231101) 500000), (mkRat (18127) 25000)), ((mkRat (73961) 250000), (mkRat (660427) 1000000)), ((mkRat (344341) 1000000), (mkRat (425329) 500000)), ((mkRat (69843) 100000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (162887) 250000), (mkRat (441077) 500000)), ((mkRat (90613) 100000), 1), ((mkRat (159149) 250000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (766717) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut8_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox7 bittt_node_rmmppmmppStage0CutData8 = some bittt_node_rmmppmmppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData9 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppmmppStage0CutBox9 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (25111) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (18687) 100000)), ((mkRat (231101) 500000), (mkRat (140419) 200000)), ((mkRat (73961) 250000), (mkRat (660427) 1000000)), ((mkRat (344341) 1000000), (mkRat (360273) 500000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (162887) 250000), (mkRat (441077) 500000)), ((mkRat (90613) 100000), 1), ((mkRat (159149) 250000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (666513) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut9_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox8 bittt_node_rmmppmmppStage0CutData9 = some bittt_node_rmmppmmppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData10 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppmmppStage0CutBox10 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (14467) 31250), (mkRat (999563) 1000000)), ((mkRat (1163) 12500), (mkRat (25111) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (18687) 100000)), ((mkRat (231101) 500000), (mkRat (140419) 200000)), ((mkRat (73961) 250000), (mkRat (660427) 1000000)), ((mkRat (344341) 1000000), (mkRat (360273) 500000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (162887) 250000), (mkRat (441077) 500000)), ((mkRat (90613) 100000), 1), ((mkRat (656999) 1000000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (666513) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut10_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox9 bittt_node_rmmppmmppStage0CutData10 = some bittt_node_rmmppmmppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData11 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppmmppStage0CutBox11 : Box := [((mkRat (693303) 1000000), (mkRat (55511) 62500)), ((mkRat (14467) 31250), (mkRat (459971) 500000)), ((mkRat (1163) 12500), (mkRat (25111) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (18687) 100000)), ((mkRat (231101) 500000), (mkRat (140419) 200000)), ((mkRat (73961) 250000), (mkRat (660427) 1000000)), ((mkRat (344341) 1000000), (mkRat (360273) 500000)), ((mkRat (99259) 125000), 1), ((mkRat (240001) 500000), (mkRat (844341) 1000000)), ((mkRat (162887) 250000), (mkRat (876457) 1000000)), ((mkRat (90613) 100000), 1), ((mkRat (656999) 1000000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (666513) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut11_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox10 bittt_node_rmmppmmppStage0CutData11 = some bittt_node_rmmppmmppStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData12 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppmmppStage0CutBox12 : Box := [((mkRat (693303) 1000000), (mkRat (55511) 62500)), ((mkRat (14467) 31250), (mkRat (459971) 500000)), ((mkRat (1163) 12500), (mkRat (25111) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (26177) 250000), (mkRat (18687) 100000)), ((mkRat (231101) 500000), (mkRat (685991) 1000000)), ((mkRat (333091) 1000000), (mkRat (660427) 1000000)), ((mkRat (344341) 1000000), (mkRat (360273) 500000)), ((mkRat (99259) 125000), 1), ((mkRat (240001) 500000), (mkRat (732779) 1000000)), ((mkRat (162887) 250000), (mkRat (876457) 1000000)), ((mkRat (90613) 100000), 1), ((mkRat (656999) 1000000), (mkRat (854629) 1000000)), ((mkRat (23587) 62500), (mkRat (666513) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut12_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox11 bittt_node_rmmppmmppStage0CutData12 = some bittt_node_rmmppmmppStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData13 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppmmppStage0CutBox13 : Box := [((mkRat (693303) 1000000), (mkRat (55511) 62500)), ((mkRat (14467) 31250), (mkRat (459971) 500000)), ((mkRat (1163) 12500), (mkRat (25111) 125000)), ((mkRat (288207) 1000000), (mkRat (91249) 226750)), ((mkRat (26177) 250000), (mkRat (18687) 100000)), ((mkRat (231101) 500000), (mkRat (685991) 1000000)), ((mkRat (333091) 1000000), (mkRat (660427) 1000000)), ((mkRat (570619) 1000000), (mkRat (360273) 500000)), ((mkRat (803259) 1000000), 1), ((mkRat (240001) 500000), (mkRat (732779) 1000000)), ((mkRat (162887) 250000), (mkRat (876457) 1000000)), ((mkRat (90613) 100000), 1), ((mkRat (656999) 1000000), (mkRat (854629) 1000000)), ((mkRat (101223) 250000), (mkRat (666513) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut13_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox12 bittt_node_rmmppmmppStage0CutData13 = some bittt_node_rmmppmmppStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData14 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmppmmppStage0CutBox14 : Box := [((mkRat (693303) 1000000), (mkRat (55511) 62500)), ((mkRat (14467) 31250), (mkRat (459971) 500000)), ((mkRat (1163) 12500), (mkRat (182179) 1000000)), ((mkRat (288207) 1000000), (mkRat (91249) 226750)), ((mkRat (26177) 250000), (mkRat (90279) 500000)), ((mkRat (15353) 31250), (mkRat (685991) 1000000)), ((mkRat (92957) 200000), (mkRat (660427) 1000000)), ((mkRat (570619) 1000000), (mkRat (360273) 500000)), ((mkRat (803259) 1000000), 1), ((mkRat (240001) 500000), (mkRat (732779) 1000000)), ((mkRat (162887) 250000), (mkRat (876457) 1000000)), ((mkRat (90613) 100000), 1), ((mkRat (656999) 1000000), (mkRat (854629) 1000000)), ((mkRat (101223) 250000), (mkRat (666513) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut14_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox13 bittt_node_rmmppmmppStage0CutData14 = some bittt_node_rmmppmmppStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData15 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmmppmmppStage0CutBox15 : Box := [((mkRat (693303) 1000000), (mkRat (55511) 62500)), ((mkRat (14467) 31250), (mkRat (459971) 500000)), ((mkRat (1163) 12500), (mkRat (182179) 1000000)), ((mkRat (288207) 1000000), (mkRat (91249) 226750)), ((mkRat (26177) 250000), (mkRat (90279) 500000)), ((mkRat (15353) 31250), (mkRat (685991) 1000000)), ((mkRat (92957) 200000), (mkRat (624161) 1000000)), ((mkRat (570619) 1000000), (mkRat (43849) 62500)), ((mkRat (803259) 1000000), 1), ((mkRat (240001) 500000), (mkRat (732779) 1000000)), ((mkRat (703723) 1000000), (mkRat (876457) 1000000)), ((mkRat (461581) 500000), 1), ((mkRat (170103) 250000), (mkRat (854629) 1000000)), ((mkRat (101223) 250000), (mkRat (666513) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut15_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox14 bittt_node_rmmppmmppStage0CutData15 = some bittt_node_rmmppmmppStage0CutBox15 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData16 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmmppmmppStage0CutBox16 : Box := [((mkRat (693303) 1000000), (mkRat (55511) 62500)), ((mkRat (14467) 31250), (mkRat (55511) 62500)), ((mkRat (1163) 12500), (mkRat (182179) 1000000)), ((mkRat (288207) 1000000), (mkRat (80479) 200000)), ((mkRat (26177) 250000), (mkRat (90279) 500000)), ((mkRat (15353) 31250), (mkRat (128593) 200000)), ((mkRat (92957) 200000), (mkRat (624161) 1000000)), ((mkRat (570619) 1000000), (mkRat (43849) 62500)), ((mkRat (803259) 1000000), 1), ((mkRat (240001) 500000), (mkRat (732779) 1000000)), ((mkRat (703723) 1000000), (mkRat (876457) 1000000)), ((mkRat (461581) 500000), 1), ((mkRat (170103) 250000), (mkRat (854629) 1000000)), ((mkRat (101223) 250000), (mkRat (629587) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut16_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox15 bittt_node_rmmppmmppStage0CutData16 = some bittt_node_rmmppmmppStage0CutBox16 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData17 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 80).take 5
def bittt_node_rmmppmmppStage0CutBox17 : Box := [((mkRat (693303) 1000000), (mkRat (55511) 62500)), ((mkRat (14467) 31250), (mkRat (55511) 62500)), ((mkRat (1163) 12500), (mkRat (182179) 1000000)), ((mkRat (288207) 1000000), (mkRat (80479) 200000)), ((mkRat (26177) 250000), (mkRat (90279) 500000)), ((mkRat (15353) 31250), (mkRat (128593) 200000)), ((mkRat (92957) 200000), (mkRat (557913) 1000000)), ((mkRat (570619) 1000000), (mkRat (43849) 62500)), ((mkRat (113359) 125000), 1), ((mkRat (254839) 500000), (mkRat (732779) 1000000)), ((mkRat (703723) 1000000), (mkRat (876457) 1000000)), ((mkRat (461581) 500000), 1), ((mkRat (170103) 250000), (mkRat (854629) 1000000)), ((mkRat (101223) 250000), (mkRat (629587) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut17_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox16 bittt_node_rmmppmmppStage0CutData17 = some bittt_node_rmmppmmppStage0CutBox17 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData18 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 85).take 5
def bittt_node_rmmppmmppStage0CutBox18 : Box := [((mkRat (173337) 250000), (mkRat (55511) 62500)), ((mkRat (255243) 500000), (mkRat (433727) 500000)), ((mkRat (26177) 250000), (mkRat (182179) 1000000)), ((mkRat (157063) 500000), (mkRat (80479) 200000)), ((mkRat (26177) 250000), (mkRat (90279) 500000)), ((mkRat (15353) 31250), (mkRat (128593) 200000)), ((mkRat (92957) 200000), (mkRat (557913) 1000000)), ((mkRat (570619) 1000000), (mkRat (43849) 62500)), ((mkRat (113359) 125000), 1), ((mkRat (254839) 500000), (mkRat (732779) 1000000)), ((mkRat (703723) 1000000), (mkRat (876457) 1000000)), ((mkRat (461581) 500000), 1), ((mkRat (170103) 250000), (mkRat (854629) 1000000)), ((mkRat (101223) 250000), (mkRat (629587) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut18_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox17 bittt_node_rmmppmmppStage0CutData18 = some bittt_node_rmmppmmppStage0CutBox18 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData19 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 90).take 5
def bittt_node_rmmppmmppStage0CutBox19 : Box := [((mkRat (173337) 250000), (mkRat (174391) 200000)), ((mkRat (255243) 500000), (mkRat (433727) 500000)), ((mkRat (26177) 250000), (mkRat (182179) 1000000)), ((mkRat (157063) 500000), (mkRat (80479) 200000)), ((mkRat (3333) 31250), (mkRat (90279) 500000)), ((mkRat (15353) 31250), (mkRat (128593) 200000)), ((mkRat (92957) 200000), (mkRat (557913) 1000000)), ((mkRat (570619) 1000000), (mkRat (43849) 62500)), ((mkRat (113359) 125000), 1), ((mkRat (7992) 15625), (mkRat (346913) 500000)), ((mkRat (703723) 1000000), (mkRat (106491) 125000)), ((mkRat (461581) 500000), 1), ((mkRat (170103) 250000), (mkRat (854629) 1000000)), ((mkRat (101223) 250000), (mkRat (629587) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut19_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox18 bittt_node_rmmppmmppStage0CutData19 = some bittt_node_rmmppmmppStage0CutBox19 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData20 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 95).take 5
def bittt_node_rmmppmmppStage0CutBox20 : Box := [((mkRat (173337) 250000), (mkRat (174391) 200000)), ((mkRat (255243) 500000), (mkRat (433727) 500000)), ((mkRat (26177) 250000), (mkRat (182179) 1000000)), ((mkRat (157063) 500000), (mkRat (80479) 200000)), ((mkRat (3333) 31250), (mkRat (90279) 500000)), ((mkRat (15353) 31250), (mkRat (128593) 200000)), ((mkRat (92957) 200000), (mkRat (557913) 1000000)), ((mkRat (603493) 1000000), (mkRat (43849) 62500)), ((mkRat (113359) 125000), 1), ((mkRat (7992) 15625), (mkRat (346913) 500000)), ((mkRat (703723) 1000000), (mkRat (106491) 125000)), ((mkRat (461581) 500000), 1), ((mkRat (175443) 250000), (mkRat (839617) 1000000)), ((mkRat (111591) 250000), (mkRat (629587) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut20_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox19 bittt_node_rmmppmmppStage0CutData20 = some bittt_node_rmmppmmppStage0CutBox20 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData21 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 100).take 5
def bittt_node_rmmppmmppStage0CutBox21 : Box := [((mkRat (173337) 250000), (mkRat (174391) 200000)), ((mkRat (255243) 500000), (mkRat (433727) 500000)), ((mkRat (26177) 250000), (mkRat (182179) 1000000)), ((mkRat (157063) 500000), (mkRat (80479) 200000)), ((mkRat (3333) 31250), (mkRat (82863) 500000)), ((mkRat (496169) 1000000), (mkRat (128593) 200000)), ((mkRat (517691) 1000000), (mkRat (557913) 1000000)), ((mkRat (603493) 1000000), (mkRat (82581) 125000)), ((mkRat (113359) 125000), 1), ((mkRat (7992) 15625), (mkRat (346913) 500000)), ((mkRat (703723) 1000000), (mkRat (770371) 1000000)), ((mkRat (461581) 500000), 1), ((mkRat (175443) 250000), (mkRat (839617) 1000000)), ((mkRat (111591) 250000), (mkRat (629587) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut21_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox20 bittt_node_rmmppmmppStage0CutData21 = some bittt_node_rmmppmmppStage0CutBox21 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData22 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 105).take 5
def bittt_node_rmmppmmppStage0CutBox22 : Box := [((mkRat (173337) 250000), (mkRat (174391) 200000)), ((mkRat (255243) 500000), (mkRat (433727) 500000)), ((mkRat (26177) 250000), (mkRat (32171) 250000)), ((mkRat (157063) 500000), (mkRat (80479) 200000)), ((mkRat (3333) 31250), (mkRat (124431) 1000000)), ((mkRat (496169) 1000000), (mkRat (141367) 250000)), ((mkRat (517691) 1000000), (mkRat (557913) 1000000)), ((mkRat (603493) 1000000), (mkRat (82581) 125000)), ((mkRat (113359) 125000), 1), ((mkRat (7992) 15625), (mkRat (346913) 500000)), ((mkRat (18243) 25000), (mkRat (770371) 1000000)), ((mkRat (927907) 1000000), 1), ((mkRat (175443) 250000), (mkRat (839617) 1000000)), ((mkRat (111591) 250000), (mkRat (629587) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut22_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox21 bittt_node_rmmppmmppStage0CutData22 = some bittt_node_rmmppmmppStage0CutBox22 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData23 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 110).take 5
def bittt_node_rmmppmmppStage0CutBox23 : Box := [((mkRat (173337) 250000), (mkRat (174391) 200000)), ((mkRat (255243) 500000), (mkRat (433727) 500000)), ((mkRat (26177) 250000), (mkRat (32171) 250000)), ((mkRat (157063) 500000), (mkRat (80479) 200000)), ((mkRat (3333) 31250), (mkRat (124431) 1000000)), ((mkRat (496169) 1000000), (mkRat (141367) 250000)), ((mkRat (517691) 1000000), (mkRat (278617) 500000)), ((mkRat (603493) 1000000), (mkRat (82581) 125000)), ((mkRat (113359) 125000), 1), ((mkRat (7992) 15625), (mkRat (346913) 500000)), ((mkRat (18243) 25000), (mkRat (770371) 1000000)), ((mkRat (982187) 1000000), 1), ((mkRat (369421) 500000), (mkRat (839617) 1000000)), ((mkRat (14481) 31250), (mkRat (629587) 1000000))]
theorem bittt_node_rmmppmmppStage0Cut23_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox22 bittt_node_rmmppmmppStage0CutData23 = some bittt_node_rmmppmmppStage0CutBox23 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData24 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 115).take 5
def bittt_node_rmmppmmppStage0CutBox24 : Box := [((mkRat (173337) 250000), (mkRat (174391) 200000)), ((mkRat (255243) 500000), (mkRat (433727) 500000)), ((mkRat (26177) 250000), (mkRat (32171) 250000)), ((mkRat (157063) 500000), (mkRat (394607) 1000000)), ((mkRat (3333) 31250), (mkRat (124431) 1000000)), ((mkRat (496169) 1000000), (mkRat (141367) 250000)), ((mkRat (517691) 1000000), (mkRat (278617) 500000)), ((mkRat (603493) 1000000), (mkRat (329791) 500000)), ((mkRat (19) 20), 1), ((mkRat (628559) 1000000), (mkRat (346913) 500000)), ((mkRat (18243) 25000), (mkRat (770371) 1000000)), ((mkRat (982187) 1000000), 1), ((mkRat (369421) 500000), (mkRat (839617) 1000000)), ((mkRat (14481) 31250), (mkRat (304771) 500000))]
theorem bittt_node_rmmppmmppStage0Cut24_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox23 bittt_node_rmmppmmppStage0CutData24 = some bittt_node_rmmppmmppStage0CutBox24 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData25 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 120).take 5
def bittt_node_rmmppmmppStage0CutBox25 : Box := [((mkRat (173337) 250000), (mkRat (174391) 200000)), ((mkRat (255243) 500000), (mkRat (433727) 500000)), ((mkRat (26177) 250000), (mkRat (29921) 250000)), ((mkRat (157063) 500000), (mkRat (394607) 1000000)), ((mkRat (3333) 31250), (mkRat (124431) 1000000)), ((mkRat (496169) 1000000), (mkRat (141367) 250000)), ((mkRat (517691) 1000000), (mkRat (525759) 1000000)), ((mkRat (603493) 1000000), (mkRat (78777) 125000)), ((mkRat (247983) 250000), 1), ((mkRat (667103) 1000000), (mkRat (346913) 500000)), ((mkRat (18243) 25000), (mkRat (770371) 1000000)), ((mkRat (982187) 1000000), 1), ((mkRat (369421) 500000), (mkRat (839617) 1000000)), ((mkRat (14481) 31250), (mkRat (304771) 500000))]
theorem bittt_node_rmmppmmppStage0Cut25_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox24 bittt_node_rmmppmmppStage0CutData25 = some bittt_node_rmmppmmppStage0CutBox25 := by
  decide +kernel

def bittt_node_rmmppmmppStage0CutData26 : List Cut := (bittt_node_rmmppmmppStage0.coordinate.updates.drop 125).take 1
def bittt_node_rmmppmmppStage0CutBox26 : Box := [((mkRat (173337) 250000), (mkRat (174391) 200000)), ((mkRat (255243) 500000), (mkRat (433727) 500000)), ((mkRat (26177) 250000), (mkRat (29921) 250000)), ((mkRat (157063) 500000), (mkRat (394607) 1000000)), ((mkRat (3333) 31250), (mkRat (124431) 1000000)), ((mkRat (496169) 1000000), (mkRat (141367) 250000)), ((mkRat (517691) 1000000), (mkRat (525759) 1000000)), ((mkRat (603493) 1000000), (mkRat (78777) 125000)), ((mkRat (247983) 250000), 1), ((mkRat (667103) 1000000), (mkRat (346913) 500000)), ((mkRat (18243) 25000), (mkRat (770371) 1000000)), ((mkRat (15391) 15625), 1), ((mkRat (369421) 500000), (mkRat (839617) 1000000)), ((mkRat (14481) 31250), (mkRat (304771) 500000))]
theorem bittt_node_rmmppmmppStage0Cut26_checked : fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0CutBox25 bittt_node_rmmppmmppStage0CutData26 = some bittt_node_rmmppmmppStage0CutBox26 := by
  decide +kernel

theorem bittt_node_rmmppmmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0.coordinate.updates = some bittt_node_rmmppmmppStage0.coordinate.final := by
  let chunks := bittt_node_rmmppmmppStage0CutData1 ++ (bittt_node_rmmppmmppStage0CutData2 ++ (bittt_node_rmmppmmppStage0CutData3 ++ (bittt_node_rmmppmmppStage0CutData4 ++ (bittt_node_rmmppmmppStage0CutData5 ++ (bittt_node_rmmppmmppStage0CutData6 ++ (bittt_node_rmmppmmppStage0CutData7 ++ (bittt_node_rmmppmmppStage0CutData8 ++ (bittt_node_rmmppmmppStage0CutData9 ++ (bittt_node_rmmppmmppStage0CutData10 ++ (bittt_node_rmmppmmppStage0CutData11 ++ (bittt_node_rmmppmmppStage0CutData12 ++ (bittt_node_rmmppmmppStage0CutData13 ++ (bittt_node_rmmppmmppStage0CutData14 ++ (bittt_node_rmmppmmppStage0CutData15 ++ (bittt_node_rmmppmmppStage0CutData16 ++ (bittt_node_rmmppmmppStage0CutData17 ++ (bittt_node_rmmppmmppStage0CutData18 ++ (bittt_node_rmmppmmppStage0CutData19 ++ (bittt_node_rmmppmmppStage0CutData20 ++ (bittt_node_rmmppmmppStage0CutData21 ++ (bittt_node_rmmppmmppStage0CutData22 ++ (bittt_node_rmmppmmppStage0CutData23 ++ (bittt_node_rmmppmmppStage0CutData24 ++ (bittt_node_rmmppmmppStage0CutData25 ++ (bittt_node_rmmppmmppStage0CutData26)))))))))))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppmmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppmmppStage0CutBox26 = bittt_node_rmmppmmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0Input updates = some bittt_node_rmmppmmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut14_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut15_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut16_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut17_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut18_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut19_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut20_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut21_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut22_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut23_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut24_checked (fastRefineBox_compose bittt_node_rmmppmmppStage0Cut25_checked (bittt_node_rmmppmmppStage0Cut26_checked)))))))))))))))))))))))))))

theorem bittt_node_rmmppmmppStage0Coordinate_checked :
    bittt_node_rmmppmmppStage0.coordinate.check .bittt bittt_node_rmmppmmppStage0Input bittt_node_rmmppmmppStage0Facts5 bittt_node_rmmppmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppmmppStage0Factors_checked bittt_node_rmmppmmppStage0Cuts_checked

theorem bittt_node_rmmppmmppStage0_checked : bittt_node_rmmppmmppStage0.check .bittt bittt_node_rmmppmmppStage0Input (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppmmppStage0Signs_checked bittt_node_rmmppmmppStage0Area_checked (bittt_node_rmmppmmppStage0Records_eq ▸ bittt_node_rmmppmmppStage0Coordinate_checked)

def bittt_node_rmmppmmppEndInput : Box := [((mkRat (173337) 250000), (mkRat (174391) 200000)), ((mkRat (255243) 500000), (mkRat (433727) 500000)), ((mkRat (26177) 250000), (mkRat (29921) 250000)), ((mkRat (157063) 500000), (mkRat (394607) 1000000)), ((mkRat (3333) 31250), (mkRat (124431) 1000000)), ((mkRat (496169) 1000000), (mkRat (141367) 250000)), ((mkRat (517691) 1000000), (mkRat (525759) 1000000)), ((mkRat (603493) 1000000), (mkRat (78777) 125000)), ((mkRat (247983) 250000), 1), ((mkRat (667103) 1000000), (mkRat (346913) 500000)), ((mkRat (18243) 25000), (mkRat (770371) 1000000)), ((mkRat (15391) 15625), 1), ((mkRat (369421) 500000), (mkRat (839617) 1000000)), ((mkRat (14481) 31250), (mkRat (304771) 500000))]

def bittt_node_rmmppmmppEndFacts0 : List SFact := (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmppmmppEndSignData1 : List SignStep := (bittt_node_rmmppmmppEnd.signs.drop 0).take 8
def bittt_node_rmmppmmppEndFacts1 : List SFact := bittt_node_rmmppmmppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmppEndFacts0
theorem bittt_node_rmmppmmppEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppmmppEndInput bittt_node_rmmppmmppEndFacts0 bittt_node_rmmppmmppEndSignData1 = some bittt_node_rmmppmmppEndFacts1 := by
  decide +kernel

def bittt_node_rmmppmmppEndSignData2 : List SignStep := (bittt_node_rmmppmmppEnd.signs.drop 8).take 8
def bittt_node_rmmppmmppEndFacts2 : List SFact := bittt_node_rmmppmmppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmppEndFacts1
theorem bittt_node_rmmppmmppEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppmmppEndInput bittt_node_rmmppmmppEndFacts1 bittt_node_rmmppmmppEndSignData2 = some bittt_node_rmmppmmppEndFacts2 := by
  decide +kernel

def bittt_node_rmmppmmppEndSignData3 : List SignStep := (bittt_node_rmmppmmppEnd.signs.drop 16).take 5
def bittt_node_rmmppmmppEndFacts3 : List SFact := bittt_node_rmmppmmppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmppEndFacts2
theorem bittt_node_rmmppmmppEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppmmppEndInput bittt_node_rmmppmmppEndFacts2 bittt_node_rmmppmmppEndSignData3 = some bittt_node_rmmppmmppEndFacts3 := by
  decide +kernel

theorem bittt_node_rmmppmmppEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppmmppEndInput bittt_node_rmmppmmppEndFacts0 bittt_node_rmmppmmppEnd.signs = some bittt_node_rmmppmmppEndFacts3 := by
  let chunks := bittt_node_rmmppmmppEndSignData1 ++ (bittt_node_rmmppmmppEndSignData2 ++ (bittt_node_rmmppmmppEndSignData3))
  have hSteps : chunks = bittt_node_rmmppmmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmppEndInput bittt_node_rmmppmmppEndFacts0 steps = some bittt_node_rmmppmmppEndFacts3)
    hSteps (replaySigns_compose bittt_node_rmmppmmppEndSigns1_checked (replaySigns_compose bittt_node_rmmppmmppEndSigns2_checked (bittt_node_rmmppmmppEndSigns3_checked)))

theorem bittt_node_rmmppmmppEnd_checked : bittt_node_rmmppmmppEnd.check .bittt bittt_node_rmmppmmppEndInput (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmmppmmppEndSigns_checked
  decide +kernel

def bittt_node_rmmppmmpp : Branch :=
  .refine bittt_node_rmmppmmppStage0 (.geometry bittt_node_rmmppmmppEnd)

theorem bittt_node_rmmppmmpp_checked : bittt_node_rmmppmmpp.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  change bittt_node_rmmppmmppStage0.check .bittt bittt_node_rmmppmmppStage0Input (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) && (bittt_node_rmmppmmppEnd.check .bittt bittt_node_rmmppmmppEndInput (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true
  rw [bittt_node_rmmppmmppStage0_checked, bittt_node_rmmppmmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
