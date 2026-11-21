module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmppmpmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmppmpmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (21499) 250000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 5), [], 3, ((1, 3, 5), false)⟩ 2 3 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 5), [], 3, ((3, 4, 5), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 4, 5), [], 0, ((0, 4, 5), false)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 0, ((0, 5, 7), true)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨4, 0, 1, 5, 6⟩ ((0, 4, 6), false),
    .plucker ⟨5, 0, 6, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨6, 0, 3, 5, 8⟩ ((0, 6, 8), true),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 0, 3, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((0, 7, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (307607) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [5], ((mkRat (279) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (307607) 1000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (176582786893) 226750000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (21367) 31250))),
    (.cap (2, 3, 4) true .box, ((mkRat (176582786893) 226750000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (21367) 31250))),
    (.cap (2, 3, 9) true .box, ((mkRat (610259487129) 1000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (11021383889) 12500000000))),
    (.cap (2, 7, 9) true .box, ((mkRat (9507547761) 15625000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (90743717747) 113375000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (2557058603) 3125000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (357881339) 500000000))),
    (.cap (5, 7, 9) true .box, ((mkRat (12600604947) 20000000000)))], #[⟨.relation (.fan (0, 2, 3) 5), [47, 5, 8], ⟨areaIndex (2, 3, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 3) 5), [47, 16, 8], ⟨areaIndex (0, 2, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [54, 37, 12], ⟨areaIndex (0, 4, 9), false, ((mkRat (73843) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [65, 37, 42], ⟨areaIndex (4, 5, 9), false, ((mkRat (446259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 1, 8, 0, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (27113) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 8, 5, 7, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (66191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 23, 3, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (23573) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 23, 3, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (200037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [25, 8, 29, 7, 53], ⟨areaIndex (3, 4, 5), true, ((mkRat (284249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 2, 14, 7, 56], ⟨areaIndex (0, 4, 8), true, ((mkRat (667) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 15, 7, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (5863) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [74, 77, 24, 4, 50], ⟨areaIndex (2, 4, 8), true, ((mkRat (111947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [25, 9, 37, 7, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (9953) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [25, 33, 76, 37, 64], ⟨areaIndex (4, 5, 9), true, ((mkRat (1986) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 8⟩), [20, 8, 28, 5, 68], ⟨areaIndex (0, 5, 8), true, ((mkRat (79927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [21, 8, 29, 5, 68], ⟨areaIndex (0, 5, 9), true, ((mkRat (79927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [27, 73, 33, 8, 63], ⟨areaIndex (0, 5, 7), true, ((mkRat (55701) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [33, 11, 34, 84, 54], ⟨areaIndex (5, 6, 7), true, ((mkRat (99323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 8⟩), [36, 85, 34, 41, 65], ⟨areaIndex (6, 7, 8), true, ((mkRat (53209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 7⟩), [25, 42, 29, 37, 71], ⟨areaIndex (3, 7, 9), true, ((mkRat (58143) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [78, 5, 7, 13, 2, 16, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (100219) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [23, 5, 9, 16, 75, 88, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (223) 2000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 24, 39, 7, 82, 22, 63], ⟨areaIndex (0, 6, 8), true, ((mkRat (148369) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 9), [7, 40, 25, 10, 80, 26, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (30803) 250000))⟩⟩,
    ⟨.relation (.six 5 9 0 4 6 7), [34, 83, 11, 81, 9, 40, 67], ⟨areaIndex (0, 4, 6), true, ((mkRat (191993) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [7, 40, 73, 31, 8, 35, 63], ⟨areaIndex (0, 6, 9), true, ((mkRat (138947) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [3, 37, 74, 12, 4, 87, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (115329) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 5, 72], ⟨areaIndex (0, 1, 2), true, ((mkRat (64313) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [88, 5, 73], ⟨areaIndex (0, 2, 4), true, ((mkRat (457983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [89, 5, 84], ⟨areaIndex (0, 2, 7), true, ((mkRat (157951) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [24, 7, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [37, 54, 80], ⟨areaIndex (0, 7, 9), false, ((mkRat (167671) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [11, 93, 43], ⟨areaIndex (0, 7, 9), true, ((mkRat (324947) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [18, 94, 37], ⟨areaIndex (2, 4, 7), true, ((mkRat (301329) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [22, 26, 91], ⟨areaIndex (3, 4, 5), true, ((mkRat (77303) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 87, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (151143) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [85, 39, 86], ⟨areaIndex (5, 7, 8), true, ((mkRat (298741) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [6, 47], ⟨areaIndex (0, 3, 6), true, ((mkRat (5289) 31250))⟩⟩,
    ⟨.relation (.contact 0), [96], ⟨areaIndex (0, 1, 3), true, ((mkRat (457983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [47, 16, 8, 5, 95, 106], ⟨areaIndex (0, 1, 5), true, ((mkRat (90077) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, false⟩, [47, 16, 8, 5, 48, 50], ⟨areaIndex (0, 4, 5), false, ((mkRat (766901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [47, 16, 8, 5, 96, 7], ⟨areaIndex (0, 4, 5), true, ((mkRat (74879) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [47, 16, 8, 5, 6, 105], ⟨areaIndex (0, 5, 6), true, ((mkRat (10359) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 7, true⟩, [47, 16, 8, 5, 97, 75], ⟨areaIndex (0, 5, 7), true, ((mkRat (59617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 4, true⟩, [47, 16, 8, 5, 50, 58], ⟨areaIndex (3, 4, 5), false, ((mkRat (356559) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 9, true⟩, [47, 16, 8, 5, 53, 60], ⟨areaIndex (3, 5, 9), false, ((mkRat (299889) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 4, 8, true⟩, [47, 16, 8, 5, 98, 79, 24], ⟨areaIndex (4, 5, 8), true, ((mkRat (160343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [48, 88, 109, 5, 75, 17, 103], ⟨areaIndex (3, 5, 7), true, ((mkRat (12319) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 7, 9, true⟩, [48, 88, 109, 5, 99, 62, 37], ⟨areaIndex (5, 7, 9), false, ((mkRat (72629) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [54, 34, 11, 92, 111, 33], ⟨areaIndex (5, 6, 7), true, ((mkRat (101593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [54, 37, 100, 80, 48, 49], ⟨areaIndex (0, 2, 9), false, ((mkRat (879037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 37, 100, 80, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (544797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [54, 37, 100, 80, 97, 101], ⟨areaIndex (2, 7, 9), true, ((mkRat (6611) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [54, 37, 100, 80, 75, 103], ⟨areaIndex (3, 7, 9), true, ((mkRat (121351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 4, 5, true⟩, [54, 37, 100, 80, 109, 65], ⟨areaIndex (4, 5, 9), false, ((mkRat (434103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 3, 5, true⟩, [99, 43, 93, 11, 8, 115, 29], ⟨areaIndex (3, 5, 6), true, ((mkRat (62523) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [61, 37, 120, 18, 3, 50, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (839923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [64, 37, 121, 25, 102, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (130347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [113, 40, 31, 123, 7, 109, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (313717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [113, 40, 31, 123, 24, 114, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (66141) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [113, 40, 31, 123, 32, 104, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (124901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 9), 6, 4, 5, false⟩, [116, 43, 40, 117, 33, 125], ⟨areaIndex (4, 5, 6), true, ((mkRat (8367) 62500))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 4, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (277) 500), (mkRat (66) 125)), ⟨.seed (.cost (0, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (307607) 1000000))⟩, ⟨.seed (.cost (0, 2, 3) true [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 4, 8) false .box), ((mkRat (394577) 500000))⟩, ⟨.seed (.cost (2, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (176582786893) 226750000000))⟩⟩) ⟨areaIndex (3, 4, 8), areaIndex (2, 3, 8), areaIndex (2, 4, 8), (mkRat (480249) 250000)⟩, [24, 59], ⟨areaIndex (2, 4, 8), true, ((mkRat (89847) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 5, 3, 8, 4), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (0, 3, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (0, 5, 8) true .box), ((mkRat (776743549) 1000000000))⟩, ⟨.seed (.cost (0, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (4, 5, 8) true .box), ((mkRat (357881339) 500000000))⟩⟩) ⟨areaIndex (0, 4, 5), areaIndex (0, 4, 8), areaIndex (0, 5, 8), (mkRat (1156) 625)⟩, [109, 55], ⟨areaIndex (0, 5, 8), true, ((mkRat (663) 4000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [13, 5, 107], ⟨areaIndex (0, 1, 2), true, ((mkRat (183077) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [88, 5, 109], ⟨areaIndex (0, 2, 4), true, ((mkRat (98547) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [19, 5, 110], ⟨areaIndex (0, 2, 6), true, ((mkRat (28959) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [20, 5, 131], ⟨areaIndex (0, 2, 8), true, ((mkRat (1407) 4000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [30, 105, 90], ⟨areaIndex (0, 3, 8), true, ((mkRat (410617) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [54, 126, 11], ⟨areaIndex (4, 6, 7), false, ((mkRat (556027) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 121, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (307351) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [123, 31, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (155523) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [117, 39, 128], ⟨areaIndex (5, 7, 8), true, ((mkRat (159747) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [117, 40, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (287593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 106, 8, 132, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (190459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [133, 8, 5, 7, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (307547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 105, 134, 8, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (106037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [135, 8, 5, 136, 47], ⟨areaIndex (0, 5, 8), true, ((mkRat (176183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 138, 3, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (2477) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 138, 3, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (105097) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 15, 7, 119], ⟨areaIndex (1, 3, 4), true, ((mkRat (19867) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [37, 129, 33, 35, 137], ⟨areaIndex (4, 5, 9), true, ((mkRat (34617) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [115, 143, 33, 8, 112], ⟨areaIndex (0, 5, 7), true, ((mkRat (28727) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [33, 11, 34, 150, 54], ⟨areaIndex (5, 6, 7), true, ((mkRat (13583) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 7⟩), [25, 141, 139, 37, 122], ⟨areaIndex (3, 7, 9), true, ((mkRat (128249) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 9), [40, 9, 35, 150, 149, 11, 99], ⟨areaIndex (4, 5, 6), true, ((mkRat (2707) 20000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [148, 5, 7, 13, 2, 16, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (101369) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [138, 5, 9, 16, 147, 154, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (115431) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [144, 24, 39, 7, 145, 22, 112], ⟨areaIndex (0, 6, 8), true, ((mkRat (43439) 250000))⟩⟩,
    ⟨.relation (.six 5 7 3 4 6 8), [22, 140, 127, 115, 24, 151, 65], ⟨areaIndex (3, 6, 8), true, ((mkRat (46639) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [7, 40, 143, 31, 8, 35, 112], ⟨areaIndex (0, 6, 9), true, ((mkRat (16153) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 5, 142], ⟨areaIndex (0, 1, 2), true, ((mkRat (376459) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [154, 5, 143], ⟨areaIndex (0, 2, 4), true, ((mkRat (125479) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [19, 5, 144], ⟨areaIndex (0, 2, 6), true, ((mkRat (292037) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [155, 5, 150], ⟨areaIndex (0, 2, 7), true, ((mkRat (176033) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [20, 5, 145], ⟨areaIndex (0, 2, 8), true, ((mkRat (362183) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [157, 105, 156], ⟨areaIndex (0, 3, 8), true, ((mkRat (218141) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [11, 158, 43], ⟨areaIndex (0, 7, 9), true, ((mkRat (34753) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 152, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (314249) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [151, 39, 128], ⟨areaIndex (5, 7, 8), true, ((mkRat (65313) 200000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [151, 40, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (36833) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [161, 47], ⟨areaIndex (0, 3, 6), true, ((mkRat (177157) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [160], ⟨areaIndex (0, 1, 3), true, ((mkRat (125479) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [47, 16, 8, 5, 159, 170], ⟨areaIndex (0, 1, 5), true, ((mkRat (202993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [47, 16, 8, 5, 160, 7], ⟨areaIndex (0, 4, 5), true, ((mkRat (309669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [47, 16, 8, 5, 161, 169], ⟨areaIndex (0, 5, 6), true, ((mkRat (108431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 8, true⟩, [47, 16, 8, 5, 163, 164], ⟨areaIndex (0, 5, 8), true, ((mkRat (92263) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 2, 4, true⟩, [47, 16, 8, 5, 48, 146], ⟨areaIndex (2, 4, 5), false, ((mkRat (492003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 9, true⟩, [47, 16, 8, 5, 124, 60], ⟨areaIndex (3, 5, 9), false, ((mkRat (592741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 4, 8, true⟩, [47, 16, 8, 5, 98, 130, 24], ⟨areaIndex (4, 5, 8), true, ((mkRat (188993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [48, 154, 172, 5, 147, 17, 166], ⟨areaIndex (3, 5, 7), true, ((mkRat (25091) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 7, 9, true⟩, [48, 154, 172, 5, 99, 62, 37], ⟨areaIndex (5, 7, 9), false, ((mkRat (1451) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 37, 165, 80, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (261107) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [54, 37, 165, 80, 147, 166], ⟨areaIndex (3, 7, 9), true, ((mkRat (133741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 3, 5, true⟩, [99, 43, 158, 11, 8, 178, 139], ⟨areaIndex (3, 5, 6), true, ((mkRat (131051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [176, 40, 31, 182, 7, 172, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (316671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [176, 40, 31, 182, 24, 177, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (34311) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [176, 40, 31, 182, 32, 167, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (25929) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [137, 43, 37, 35, 153, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (27743) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 9), 6, 4, 5, false⟩, [179, 43, 40, 151, 33, 186], ⟨areaIndex (4, 5, 6), true, ((mkRat (137173) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 7, 3, 2, 5), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 5, 7) true [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (11021383889) 12500000000))⟩, ⟨.seed (.cost (2, 4, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 5, 7) false .box), ((mkRat (599416693) 781250000))⟩⟩) ⟨areaIndex (4, 5, 7), areaIndex (2, 4, 5), areaIndex (2, 4, 7), (mkRat (20164) 15625)⟩, [33, 175], ⟨areaIndex (2, 4, 7), true, ((mkRat (429411) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [13, 5, 171], ⟨areaIndex (0, 1, 2), true, ((mkRat (388993) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [154, 5, 172], ⟨areaIndex (0, 2, 4), true, ((mkRat (252019) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [19, 5, 173], ⟨areaIndex (0, 2, 6), true, ((mkRat (294431) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [20, 5, 174], ⟨areaIndex (0, 2, 8), true, ((mkRat (185263) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [157, 169, 156], ⟨areaIndex (0, 3, 8), true, ((mkRat (444191) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [31, 169, 158], ⟨areaIndex (0, 3, 9), true, ((mkRat (431687) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [54, 183, 11], ⟨areaIndex (4, 6, 7), false, ((mkRat (553073) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 181, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (319741) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [182, 31, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (317051) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [151, 39, 185], ⟨areaIndex (5, 7, 8), true, ((mkRat (331309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 170, 8, 189, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (20589) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [190, 8, 5, 7, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (310159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 169, 191, 8, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (13623) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [192, 8, 5, 193, 47], ⟨areaIndex (0, 5, 8), true, ((mkRat (94141) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 196, 3, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (40469) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 196, 3, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (214633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 15, 7, 180], ⟨areaIndex (1, 3, 4), true, ((mkRat (16581) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [37, 187, 33, 35, 195], ⟨areaIndex (4, 5, 9), true, ((mkRat (69881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [178, 200, 33, 8, 112], ⟨areaIndex (0, 5, 7), true, ((mkRat (145071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [33, 40, 206, 151, 179], ⟨areaIndex (4, 5, 6), true, ((mkRat (137369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [33, 11, 34, 207, 54], ⟨areaIndex (5, 6, 7), true, ((mkRat (2727) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 165, 37, 194, 180], ⟨areaIndex (3, 7, 9), true, ((mkRat (138769) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [205, 5, 7, 13, 2, 16, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (12751) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [196, 5, 9, 16, 204, 211, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (23437) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [201, 24, 39, 7, 202, 22, 112], ⟨areaIndex (0, 6, 8), true, ((mkRat (176487) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [209, 25, 168, 22, 40, 196, 112], ⟨areaIndex (6, 7, 9), true, ((mkRat (94351) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 2 3 7), [3, 37, 17, 80, 162, 25, 51], ⟨areaIndex (2, 4, 9), true, ((mkRat (46729) 500000))⟩⟩,
    ⟨.relation (.six 5 7 3 4 6 8), [22, 198, 184, 178, 24, 209, 65], ⟨areaIndex (3, 6, 8), true, ((mkRat (9589) 100000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [7, 40, 200, 31, 8, 35, 112], ⟨areaIndex (0, 6, 9), true, ((mkRat (16187) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 5, 199], ⟨areaIndex (0, 1, 2), true, ((mkRat (39189) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [211, 5, 200], ⟨areaIndex (0, 2, 4), true, ((mkRat (505167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [19, 5, 201], ⟨areaIndex (0, 2, 6), true, ((mkRat (36873) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [212, 5, 207], ⟨areaIndex (0, 2, 7), true, ((mkRat (44407) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [20, 5, 202], ⟨areaIndex (0, 2, 8), true, ((mkRat (187141) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [216, 169, 213], ⟨areaIndex (0, 3, 8), true, ((mkRat (224767) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [11, 217, 214], ⟨areaIndex (0, 7, 9), true, ((mkRat (349221) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 210, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (324769) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [37, 35, 214], ⟨areaIndex (4, 6, 7), true, ((mkRat (280351) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [209, 39, 185], ⟨areaIndex (5, 7, 8), true, ((mkRat (13269) 40000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [220, 47], ⟨areaIndex (0, 3, 6), true, ((mkRat (35789) 200000))⟩⟩,
    ⟨.relation (.contact 0), [219], ⟨areaIndex (0, 1, 3), true, ((mkRat (505167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [47, 16, 8, 5, 218, 229], ⟨areaIndex (0, 1, 5), true, ((mkRat (20731) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [47, 16, 8, 5, 219, 7], ⟨areaIndex (0, 4, 5), true, ((mkRat (15521) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [47, 16, 8, 5, 220, 228], ⟨areaIndex (0, 5, 6), true, ((mkRat (4381) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 8, true⟩, [47, 16, 8, 5, 222, 223], ⟨areaIndex (0, 5, 8), true, ((mkRat (11899) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 2, 4, true⟩, [47, 16, 8, 5, 48, 203], ⟨areaIndex (2, 4, 5), false, ((mkRat (122759) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [48, 211, 231, 5, 204, 17, 225], ⟨areaIndex (3, 5, 7), true, ((mkRat (63481) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 7, 9, true⟩, [48, 211, 231, 5, 99, 62, 37], ⟨areaIndex (5, 7, 9), false, ((mkRat (580353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [54, 226, 11, 183, 207, 33], ⟨areaIndex (5, 6, 7), true, ((mkRat (27321) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 37, 224, 80, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (520523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [54, 37, 224, 80, 221, 188], ⟨areaIndex (2, 7, 9), true, ((mkRat (190079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 3, 5, true⟩, [99, 214, 217, 11, 8, 235, 197], ⟨areaIndex (3, 5, 6), true, ((mkRat (16533) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [61, 37, 239, 215, 3, 50, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (419919) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [176, 40, 31, 240, 7, 231, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (316789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [176, 40, 31, 240, 32, 227, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (26091) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [195, 214, 37, 35, 208, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (27959) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 9), 6, 4, 5, false⟩, [236, 214, 40, 237, 33, 244], ⟨areaIndex (4, 5, 6), true, ((mkRat (27507) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 7, 3, 2, 5), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 5, 7) true [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (11021383889) 12500000000))⟩, ⟨.seed (.cost (2, 4, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 5, 7) false .box), ((mkRat (599416693) 781250000))⟩⟩) ⟨areaIndex (4, 5, 7), areaIndex (2, 4, 5), areaIndex (2, 4, 7), (mkRat (20164) 15625)⟩, [33, 234], ⟨areaIndex (2, 4, 7), true, ((mkRat (429931) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [13, 5, 230], ⟨areaIndex (0, 1, 2), true, ((mkRat (39331) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [211, 5, 231], ⟨areaIndex (0, 2, 4), true, ((mkRat (126357) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [19, 5, 232], ⟨areaIndex (0, 2, 6), true, ((mkRat (11821) 40000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [20, 5, 233], ⟨areaIndex (0, 2, 8), true, ((mkRat (5881) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [216, 228, 213], ⟨areaIndex (0, 3, 8), true, ((mkRat (225661) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [31, 228, 217], ⟨areaIndex (0, 3, 9), true, ((mkRat (86763) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [54, 242, 11], ⟨areaIndex (4, 6, 7), false, ((mkRat (110591) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [240, 31, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (39783) 125000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [237, 39, 243], ⟨areaIndex (5, 7, 8), true, ((mkRat (332739) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [237, 40, 214], ⟨areaIndex (5, 7, 9), true, ((mkRat (59327) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 229, 8, 247, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (207639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [248, 8, 5, 7, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (3881) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 228, 249, 8, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (2193) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [250, 8, 5, 251, 47], ⟨areaIndex (0, 5, 8), true, ((mkRat (191283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 225, 3, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (204043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 225, 3, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (108217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 15, 7, 238], ⟨areaIndex (1, 3, 4), true, ((mkRat (41587) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [37, 245, 33, 35, 253], ⟨areaIndex (4, 5, 9), true, ((mkRat (139853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [235, 258, 33, 8, 112], ⟨areaIndex (0, 5, 7), true, ((mkRat (145783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [33, 40, 264, 237, 236], ⟨areaIndex (4, 5, 6), true, ((mkRat (68773) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [33, 11, 226, 265, 54], ⟨areaIndex (5, 6, 7), true, ((mkRat (109491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 224, 37, 252, 238], ⟨areaIndex (3, 7, 9), true, ((mkRat (69951) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [263, 5, 7, 13, 2, 16, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (51029) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [225, 5, 9, 16, 262, 269, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (117853) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [259, 24, 39, 7, 260, 22, 112], ⟨areaIndex (0, 6, 8), true, ((mkRat (88569) 500000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [267, 25, 256, 22, 40, 225, 112], ⟨areaIndex (6, 7, 9), true, ((mkRat (47659) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 2 3 7), [3, 37, 17, 80, 221, 25, 51], ⟨areaIndex (2, 4, 9), true, ((mkRat (46909) 500000))⟩⟩,
    ⟨.relation (.six 5 7 3 4 6 8), [22, 255, 184, 235, 24, 267, 65], ⟨areaIndex (3, 6, 8), true, ((mkRat (19289) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [7, 40, 258, 31, 8, 35, 112], ⟨areaIndex (0, 6, 9), true, ((mkRat (20239) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 5, 257], ⟨areaIndex (0, 1, 2), true, ((mkRat (393639) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [269, 5, 258], ⟨areaIndex (0, 2, 4), true, ((mkRat (252769) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [19, 5, 259], ⟨areaIndex (0, 2, 6), true, ((mkRat (5913) 20000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [270, 5, 265], ⟨areaIndex (0, 2, 7), true, ((mkRat (89159) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [20, 5, 260], ⟨areaIndex (0, 2, 8), true, ((mkRat (377283) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [274, 228, 271], ⟨areaIndex (0, 3, 8), true, ((mkRat (28283) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [11, 275, 272], ⟨areaIndex (0, 7, 9), true, ((mkRat (35023) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 268, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (162951) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [37, 35, 272], ⟨areaIndex (4, 6, 7), true, ((mkRat (140659) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [267, 39, 243], ⟨areaIndex (5, 7, 8), true, ((mkRat (166473) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [278, 47], ⟨areaIndex (0, 3, 6), true, ((mkRat (179349) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [277], ⟨areaIndex (0, 1, 3), true, ((mkRat (252769) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [47, 16, 8, 5, 276, 287], ⟨areaIndex (0, 1, 5), true, ((mkRat (1039) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [47, 16, 8, 5, 277, 7], ⟨areaIndex (0, 4, 5), true, ((mkRat (155253) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [47, 16, 8, 5, 278, 286], ⟨areaIndex (0, 5, 6), true, ((mkRat (27443) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 8, true⟩, [47, 16, 8, 5, 280, 281], ⟨areaIndex (0, 5, 8), true, ((mkRat (19177) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 2, 4, true⟩, [47, 16, 8, 5, 48, 261], ⟨areaIndex (2, 4, 5), false, ((mkRat (122661) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 9, true⟩, [47, 16, 8, 5, 241, 60], ⟨areaIndex (3, 5, 9), false, ((mkRat (118539) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [48, 269, 289, 5, 262, 17, 283], ⟨areaIndex (3, 5, 7), true, ((mkRat (127257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 7, 9, true⟩, [48, 269, 289, 5, 99, 62, 37], ⟨areaIndex (5, 7, 9), false, ((mkRat (145087) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [54, 284, 11, 242, 265, 33], ⟨areaIndex (5, 6, 7), true, ((mkRat (54819) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 37, 282, 80, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (259757) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [54, 37, 282, 80, 279, 246], ⟨areaIndex (2, 7, 9), true, ((mkRat (47713) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 3, 5, true⟩, [99, 272, 275, 11, 8, 294, 254], ⟨areaIndex (3, 5, 6), true, ((mkRat (66253) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [61, 37, 298, 273, 3, 50, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (83977) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [293, 40, 31, 299, 7, 289, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (79203) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [293, 40, 31, 299, 24, 177, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (137247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [293, 40, 31, 299, 32, 285, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (2613) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [253, 272, 37, 35, 266, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (27971) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 9), 6, 4, 5, false⟩, [295, 272, 40, 296, 33, 304], ⟨areaIndex (4, 5, 6), true, ((mkRat (137633) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 7, 3, 2, 5), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 5, 7) true [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (11021383889) 12500000000))⟩, ⟨.seed (.cost (2, 4, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 5, 7) false .box), ((mkRat (599416693) 781250000))⟩⟩) ⟨areaIndex (4, 5, 7), areaIndex (2, 4, 5), areaIndex (2, 4, 7), (mkRat (20164) 15625)⟩, [33, 292], ⟨areaIndex (2, 4, 7), true, ((mkRat (215071) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [13, 5, 288], ⟨areaIndex (0, 1, 2), true, ((mkRat (1969) 5000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [269, 5, 289], ⟨areaIndex (0, 2, 4), true, ((mkRat (126391) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [19, 5, 290], ⟨areaIndex (0, 2, 6), true, ((mkRat (73943) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [20, 5, 291], ⟨areaIndex (0, 2, 8), true, ((mkRat (37777) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [274, 286, 271], ⟨areaIndex (0, 3, 8), true, ((mkRat (113233) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [31, 286, 275], ⟨areaIndex (0, 3, 9), true, ((mkRat (434261) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [54, 301, 11], ⟨areaIndex (4, 6, 7), false, ((mkRat (138233) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [299, 31, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (159253) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [296, 39, 303], ⟨areaIndex (5, 7, 8), true, ((mkRat (41661) 125000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [296, 40, 272], ⟨areaIndex (5, 7, 9), true, ((mkRat (74489) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 287, 8, 307, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (103919) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [308, 8, 5, 7, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (19407) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 286, 309, 8, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (109801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [310, 8, 5, 311, 47], ⟨areaIndex (0, 5, 8), true, ((mkRat (23997) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 283, 3, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (102213) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 283, 3, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (5421) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 15, 7, 297], ⟨areaIndex (1, 3, 4), true, ((mkRat (166671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [37, 305, 33, 35, 313], ⟨areaIndex (4, 5, 9), true, ((mkRat (1119) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [294, 318, 33, 8, 112], ⟨areaIndex (0, 5, 7), true, ((mkRat (72959) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 9⟩), [33, 40, 324, 296, 295], ⟨areaIndex (4, 5, 6), true, ((mkRat (137637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [33, 11, 284, 325, 54], ⟨areaIndex (5, 6, 7), true, ((mkRat (109677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 282, 37, 312, 297], ⟨areaIndex (3, 7, 9), true, ((mkRat (70217) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [323, 5, 7, 13, 2, 16, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (12761) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [283, 5, 9, 16, 322, 329, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (14751) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [319, 24, 39, 7, 320, 22, 112], ⟨areaIndex (0, 6, 8), true, ((mkRat (22161) 125000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [327, 25, 316, 22, 40, 283, 112], ⟨areaIndex (6, 7, 9), true, ((mkRat (47831) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 2 3 7), [3, 37, 17, 80, 279, 25, 51], ⟨areaIndex (2, 4, 9), true, ((mkRat (93973) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 3 4 6 8), [22, 315, 302, 294, 24, 327, 65], ⟨areaIndex (3, 6, 8), true, ((mkRat (96621) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [7, 40, 318, 31, 8, 35, 112], ⟨areaIndex (0, 6, 9), true, ((mkRat (161917) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 5, 317], ⟨areaIndex (0, 1, 2), true, ((mkRat (196919) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [329, 5, 318], ⟨areaIndex (0, 2, 4), true, ((mkRat (316) 625))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [19, 5, 319], ⟨areaIndex (0, 2, 6), true, ((mkRat (295801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [330, 5, 325], ⟨areaIndex (0, 2, 7), true, ((mkRat (178463) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [20, 5, 320], ⟨areaIndex (0, 2, 8), true, ((mkRat (47247) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [334, 286, 331], ⟨areaIndex (0, 3, 8), true, ((mkRat (226629) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [11, 335, 332], ⟨areaIndex (0, 7, 9), true, ((mkRat (350579) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 328, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (163217) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [37, 35, 332], ⟨areaIndex (4, 6, 7), true, ((mkRat (140831) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [327, 39, 303], ⟨areaIndex (5, 7, 8), true, ((mkRat (333327) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [338, 47], ⟨areaIndex (0, 3, 6), true, ((mkRat (2243) 12500))⟩⟩,
    ⟨.relation (.contact 0), [337], ⟨areaIndex (0, 1, 3), true, ((mkRat (316) 625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [47, 16, 8, 5, 336, 347], ⟨areaIndex (0, 1, 5), true, ((mkRat (207861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [47, 16, 8, 5, 337, 7], ⟨areaIndex (0, 4, 5), true, ((mkRat (7763) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [47, 16, 8, 5, 338, 346], ⟨areaIndex (0, 5, 6), true, ((mkRat (27457) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 8, true⟩, [47, 16, 8, 5, 340, 341], ⟨areaIndex (0, 5, 8), true, ((mkRat (192099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 2, 4, true⟩, [47, 16, 8, 5, 48, 321], ⟨areaIndex (2, 4, 5), false, ((mkRat (98111) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 9, true⟩, [47, 16, 8, 5, 300, 60], ⟨areaIndex (3, 5, 9), false, ((mkRat (592659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [48, 329, 349, 5, 322, 17, 343], ⟨areaIndex (3, 5, 7), true, ((mkRat (127351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 7, 9, true⟩, [48, 329, 349, 5, 99, 62, 37], ⟨areaIndex (5, 7, 9), false, ((mkRat (580347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [54, 344, 11, 301, 325, 33], ⟨areaIndex (5, 6, 7), true, ((mkRat (109729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 37, 342, 80, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (103833) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [54, 37, 342, 80, 339, 306], ⟨areaIndex (2, 7, 9), true, ((mkRat (191113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 3, 5, true⟩, [99, 332, 335, 11, 8, 354, 314], ⟨areaIndex (3, 5, 6), true, ((mkRat (66281) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [61, 37, 358, 333, 3, 50, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (839741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [353, 40, 31, 359, 7, 349, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (316821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [353, 40, 31, 359, 24, 177, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (549) 4000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [353, 40, 31, 359, 32, 345, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (16339) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [313, 332, 37, 35, 326, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (34969) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 9), 6, 4, 5, false⟩, [355, 332, 40, 356, 33, 364], ⟨areaIndex (4, 5, 6), true, ((mkRat (137659) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 7, 3, 2, 5), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 5, 7) true [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (11021383889) 12500000000))⟩, ⟨.seed (.cost (2, 4, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 5, 7) false .box), ((mkRat (599416693) 781250000))⟩⟩) ⟨areaIndex (4, 5, 7), areaIndex (2, 4, 5), areaIndex (2, 4, 7), (mkRat (20164) 15625)⟩, [33, 352], ⟨areaIndex (2, 4, 7), true, ((mkRat (43019) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [13, 5, 348], ⟨areaIndex (0, 1, 2), true, ((mkRat (393861) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [329, 5, 349], ⟨areaIndex (0, 2, 4), true, ((mkRat (63201) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [19, 5, 350], ⟨areaIndex (0, 2, 6), true, ((mkRat (73957) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [20, 5, 351], ⟨areaIndex (0, 2, 8), true, ((mkRat (378099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [334, 346, 331], ⟨areaIndex (0, 3, 8), true, ((mkRat (453349) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [31, 346, 335], ⟨areaIndex (0, 3, 9), true, ((mkRat (434357) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [54, 361, 11], ⟨areaIndex (4, 6, 7), false, ((mkRat (552923) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [359, 31, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (159281) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [356, 39, 363], ⟨areaIndex (5, 7, 8), true, ((mkRat (333441) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [356, 40, 332], ⟨areaIndex (5, 7, 9), true, ((mkRat (298391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 347, 8, 367, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (103933) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [368, 8, 5, 7, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (155261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 346, 369, 8, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (54917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [370, 8, 5, 371, 47], ⟨areaIndex (0, 5, 8), true, ((mkRat (48037) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 343, 3, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (40921) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 343, 3, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (217031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 15, 7, 357], ⟨areaIndex (1, 3, 4), true, ((mkRat (166783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [37, 365, 33, 35, 373], ⟨areaIndex (4, 5, 9), true, ((mkRat (69941) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [354, 378, 33, 8, 112], ⟨areaIndex (0, 5, 7), true, ((mkRat (3649) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [33, 11, 344, 385, 54], ⟨areaIndex (5, 6, 7), true, ((mkRat (109741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 342, 37, 372, 357], ⟨areaIndex (3, 7, 9), true, ((mkRat (2197) 15625))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [383, 5, 7, 13, 2, 16, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (102099) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [343, 5, 9, 16, 382, 388, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (369) 3125))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [379, 24, 39, 7, 380, 22, 112], ⟨areaIndex (0, 6, 8), true, ((mkRat (177323) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [386, 25, 376, 22, 40, 343, 112], ⟨areaIndex (6, 7, 9), true, ((mkRat (95797) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 2 3 7), [3, 37, 17, 80, 339, 25, 51], ⟨areaIndex (2, 4, 9), true, ((mkRat (47003) 500000))⟩⟩,
    ⟨.relation (.six 5 7 3 4 6 8), [22, 375, 362, 354, 24, 386, 65], ⟨areaIndex (3, 6, 8), true, ((mkRat (24169) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [7, 40, 378, 31, 8, 35, 112], ⟨areaIndex (0, 6, 9), true, ((mkRat (80959) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 5, 377], ⟨areaIndex (0, 1, 2), true, ((mkRat (196933) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [388, 5, 378], ⟨areaIndex (0, 2, 4), true, ((mkRat (505621) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [19, 5, 379], ⟨areaIndex (0, 2, 6), true, ((mkRat (147917) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [389, 5, 385], ⟨areaIndex (0, 2, 7), true, ((mkRat (4463) 12500))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [20, 5, 380], ⟨areaIndex (0, 2, 8), true, ((mkRat (94537) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [393, 346, 390], ⟨areaIndex (0, 3, 8), true, ((mkRat (453439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [11, 394, 391], ⟨areaIndex (0, 7, 9), true, ((mkRat (70143) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 387, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (20413) 62500))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [37, 35, 391], ⟨areaIndex (4, 6, 7), true, ((mkRat (281797) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [386, 39, 363], ⟨areaIndex (5, 7, 8), true, ((mkRat (333453) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [397, 47], ⟨areaIndex (0, 3, 6), true, ((mkRat (8973) 50000))⟩⟩,
    ⟨.relation (.contact 0), [396], ⟨areaIndex (0, 1, 3), true, ((mkRat (505621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [47, 16, 8, 5, 395, 406], ⟨areaIndex (0, 1, 5), true, ((mkRat (3248) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [47, 16, 8, 5, 396, 7], ⟨areaIndex (0, 4, 5), true, ((mkRat (12421) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [47, 16, 8, 5, 397, 405], ⟨areaIndex (0, 5, 6), true, ((mkRat (1373) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 8, true⟩, [47, 16, 8, 5, 399, 400], ⟨areaIndex (0, 5, 8), true, ((mkRat (9609) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 2, 4, true⟩, [47, 16, 8, 5, 48, 381], ⟨areaIndex (2, 4, 5), false, ((mkRat (245257) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 9, true⟩, [47, 16, 8, 5, 360, 60], ⟨areaIndex (3, 5, 9), false, ((mkRat (592643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [48, 388, 408, 5, 382, 17, 402], ⟨areaIndex (3, 5, 7), true, ((mkRat (31847) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [54, 403, 11, 361, 385, 33], ⟨areaIndex (5, 6, 7), true, ((mkRat (54881) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 37, 401, 80, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (519029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [54, 37, 401, 80, 398, 366], ⟨areaIndex (2, 7, 9), true, ((mkRat (95601) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 3, 5, true⟩, [99, 391, 394, 11, 8, 413, 374], ⟨areaIndex (3, 5, 6), true, ((mkRat (132579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [61, 37, 416, 392, 3, 50, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (167947) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [412, 40, 31, 417, 7, 408, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (12673) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [412, 40, 31, 417, 24, 177, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (137251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [412, 40, 31, 417, 32, 404, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (32683) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 9), 6, 4, 5, false⟩, [355, 391, 40, 414, 33, 384], ⟨areaIndex (4, 5, 6), true, ((mkRat (34417) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 7, 3, 2, 5), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 5, 7) true [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (11021383889) 12500000000))⟩, ⟨.seed (.cost (2, 4, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 5, 7) false .box), ((mkRat (599416693) 781250000))⟩⟩) ⟨areaIndex (4, 5, 7), areaIndex (2, 4, 5), areaIndex (2, 4, 7), (mkRat (20164) 15625)⟩, [33, 411], ⟨areaIndex (2, 4, 7), true, ((mkRat (107553) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [13, 5, 407], ⟨areaIndex (0, 1, 2), true, ((mkRat (24617) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [388, 5, 408], ⟨areaIndex (0, 2, 4), true, ((mkRat (63203) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [19, 5, 409], ⟨areaIndex (0, 2, 6), true, ((mkRat (1849) 6250))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [20, 5, 410], ⟨areaIndex (0, 2, 8), true, ((mkRat (18909) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [393, 405, 390], ⟨areaIndex (0, 3, 8), true, ((mkRat (453459) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [31, 405, 394], ⟨areaIndex (0, 3, 9), true, ((mkRat (217189) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [54, 419, 11], ⟨areaIndex (4, 6, 7), false, ((mkRat (552919) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [417, 31, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (318579) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [414, 39, 421], ⟨areaIndex (5, 7, 8), true, ((mkRat (166747) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [414, 40, 391], ⟨areaIndex (5, 7, 9), true, ((mkRat (298559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 406, 8, 424, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (207873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [425, 8, 5, 7, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (155263) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 405, 426, 8, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (54921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [427, 8, 5, 428, 47], ⟨areaIndex (0, 5, 8), true, ((mkRat (3003) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 402, 3, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (25583) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 402, 3, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (217093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 15, 7, 415], ⟨areaIndex (1, 3, 4), true, ((mkRat (166827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [37, 422, 33, 35, 430], ⟨areaIndex (4, 5, 9), true, ((mkRat (27977) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [413, 435, 33, 8, 112], ⟨areaIndex (0, 5, 7), true, ((mkRat (145977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [33, 11, 403, 442, 54], ⟨areaIndex (5, 6, 7), true, ((mkRat (109767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 401, 37, 429, 415], ⟨areaIndex (3, 7, 9), true, ((mkRat (140673) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [440, 5, 7, 13, 2, 16, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (102103) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [402, 5, 9, 16, 439, 445, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (118103) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [436, 24, 39, 7, 437, 22, 112], ⟨areaIndex (0, 6, 8), true, ((mkRat (44333) 250000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [443, 25, 433, 22, 40, 402, 112], ⟨areaIndex (6, 7, 9), true, ((mkRat (19169) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 2 3 7), [3, 37, 17, 80, 398, 25, 51], ⟨areaIndex (2, 4, 9), true, ((mkRat (47009) 500000))⟩⟩,
    ⟨.relation (.six 5 7 3 4 6 8), [22, 432, 420, 413, 24, 443, 65], ⟨areaIndex (3, 6, 8), true, ((mkRat (48349) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 5, 434], ⟨areaIndex (0, 1, 2), true, ((mkRat (393873) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [445, 5, 435], ⟨areaIndex (0, 2, 4), true, ((mkRat (505629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [19, 5, 436], ⟨areaIndex (0, 2, 6), true, ((mkRat (147921) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [446, 5, 442], ⟨areaIndex (0, 2, 7), true, ((mkRat (8927) 25000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [20, 5, 437], ⟨areaIndex (0, 2, 8), true, ((mkRat (23637) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [450, 405, 447], ⟨areaIndex (0, 3, 8), true, ((mkRat (45349) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [11, 394, 448], ⟨areaIndex (0, 7, 9), true, ((mkRat (350763) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 444, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (326673) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [37, 35, 448], ⟨areaIndex (4, 6, 7), true, ((mkRat (56369) 200000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [443, 39, 421], ⟨areaIndex (5, 7, 8), true, ((mkRat (333499) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [453, 47], ⟨areaIndex (0, 3, 6), true, ((mkRat (35893) 200000))⟩⟩,
    ⟨.relation (.contact 0), [452], ⟨areaIndex (0, 1, 3), true, ((mkRat (505629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [47, 16, 8, 5, 451, 462], ⟨areaIndex (0, 1, 5), true, ((mkRat (1663) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [47, 16, 8, 5, 452, 7], ⟨areaIndex (0, 4, 5), true, ((mkRat (310527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [47, 16, 8, 5, 453, 461], ⟨areaIndex (0, 5, 6), true, ((mkRat (27461) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 8, true⟩, [47, 16, 8, 5, 455, 456], ⟨areaIndex (0, 5, 8), true, ((mkRat (96101) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 2, 4, true⟩, [47, 16, 8, 5, 48, 438], ⟨areaIndex (2, 4, 5), false, ((mkRat (981) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 9, true⟩, [47, 16, 8, 5, 418, 60], ⟨areaIndex (3, 5, 9), false, ((mkRat (1852) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [48, 445, 464, 5, 439, 17, 458], ⟨areaIndex (3, 5, 7), true, ((mkRat (127401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [54, 459, 11, 419, 442, 33], ⟨areaIndex (5, 6, 7), true, ((mkRat (54887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 37, 457, 80, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (518981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [54, 37, 457, 80, 454, 423], ⟨areaIndex (2, 7, 9), true, ((mkRat (38247) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 3, 5, true⟩, [99, 448, 394, 11, 8, 469, 431], ⟨areaIndex (3, 5, 6), true, ((mkRat (16573) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [61, 37, 472, 449, 3, 50, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (839733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [468, 40, 31, 473, 7, 464, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (158413) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [468, 40, 31, 473, 32, 460, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (6537) 50000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 9), 6, 4, 5, false⟩, [355, 448, 40, 470, 33, 441], ⟨areaIndex (4, 5, 6), true, ((mkRat (17209) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 7, 3, 2, 5), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 5, 7) true [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (11021383889) 12500000000))⟩, ⟨.seed (.cost (2, 4, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 5, 7) false .box), ((mkRat (599416693) 781250000))⟩⟩) ⟨areaIndex (4, 5, 7), areaIndex (2, 4, 5), areaIndex (2, 4, 7), (mkRat (20164) 15625)⟩, [33, 467], ⟨areaIndex (2, 4, 7), true, ((mkRat (21511) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [13, 5, 463], ⟨areaIndex (0, 1, 2), true, ((mkRat (3151) 8000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [445, 5, 464], ⟨areaIndex (0, 2, 4), true, ((mkRat (50563) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [19, 5, 465], ⟨areaIndex (0, 2, 6), true, ((mkRat (73961) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [20, 5, 466], ⟨areaIndex (0, 2, 8), true, ((mkRat (189101) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [450, 461, 447], ⟨areaIndex (0, 3, 8), true, ((mkRat (90699) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [31, 461, 394], ⟨areaIndex (0, 3, 9), true, ((mkRat (434383) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [54, 475, 11], ⟨areaIndex (4, 6, 7), false, ((mkRat (276459) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [473, 31, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (39823) 125000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [470, 40, 448], ⟨areaIndex (5, 7, 9), true, ((mkRat (298619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 462, 8, 479, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (51969) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [482, 8, 5, 483, 47], ⟨areaIndex (0, 5, 8), true, ((mkRat (96103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 458, 3, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (217117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [449, 2, 15, 480, 471], ⟨areaIndex (1, 2, 4), true, ((mkRat (21491) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 15, 7, 471], ⟨areaIndex (1, 3, 4), true, ((mkRat (83421) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [37, 477, 33, 35, 485], ⟨areaIndex (4, 5, 9), true, ((mkRat (69943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [469, 464, 33, 8, 112], ⟨areaIndex (0, 5, 7), true, ((mkRat (145983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [33, 11, 459, 494, 54], ⟨areaIndex (5, 6, 7), true, ((mkRat (6861) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 457, 37, 484, 471], ⟨areaIndex (3, 7, 9), true, ((mkRat (17587) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [492, 5, 7, 13, 2, 16, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (12763) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [458, 5, 9, 16, 490, 497, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (3691) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [465, 24, 39, 7, 489, 22, 112], ⟨areaIndex (0, 6, 8), true, ((mkRat (35467) 200000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [495, 25, 487, 22, 40, 458, 112], ⟨areaIndex (6, 7, 9), true, ((mkRat (47931) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 2 3 7), [3, 37, 17, 80, 454, 25, 51], ⟨areaIndex (2, 4, 9), true, ((mkRat (94023) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 5, 488], ⟨areaIndex (0, 1, 2), true, ((mkRat (98469) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [497, 5, 464], ⟨areaIndex (0, 2, 4), true, ((mkRat (505631) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [498, 5, 494], ⟨areaIndex (0, 2, 7), true, ((mkRat (71419) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [11, 394, 500], ⟨areaIndex (0, 7, 9), true, ((mkRat (17539) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 496, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (40837) 125000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [37, 35, 500], ⟨areaIndex (4, 6, 7), true, ((mkRat (140931) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [495, 39, 476], ⟨areaIndex (5, 7, 8), true, ((mkRat (83379) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [481, 47], ⟨areaIndex (0, 3, 6), true, ((mkRat (89733) 500000))⟩⟩,
    ⟨.relation (.contact 0), [503], ⟨areaIndex (0, 1, 3), true, ((mkRat (505631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [47, 16, 8, 5, 502, 510], ⟨areaIndex (0, 1, 5), true, ((mkRat (207877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 1, 4, true⟩, [47, 16, 8, 5, 2, 491, 492], ⟨areaIndex (1, 4, 5), true, ((mkRat (22681) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 9, true⟩, [47, 16, 8, 5, 474, 60], ⟨areaIndex (3, 5, 9), false, ((mkRat (592639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [48, 497, 464, 5, 490, 17, 506], ⟨areaIndex (3, 5, 7), true, ((mkRat (63703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 2, true⟩, [54, 507, 11, 475, 48, 49], ⟨areaIndex (0, 2, 6), false, ((mkRat (668451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [54, 507, 11, 475, 494, 33], ⟨areaIndex (5, 6, 7), true, ((mkRat (109779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 37, 505, 80, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (129741) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [54, 37, 505, 80, 504, 478], ⟨areaIndex (2, 7, 9), true, ((mkRat (191247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 3, 5, true⟩, [99, 500, 394, 11, 8, 514, 486], ⟨areaIndex (3, 5, 6), true, ((mkRat (66293) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [61, 37, 518, 501, 3, 50, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (209933) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [513, 40, 31, 519, 32, 508, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (130743) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [13, 5, 511], ⟨areaIndex (0, 1, 2), true, ((mkRat (393877) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [31, 509, 394], ⟨areaIndex (0, 3, 9), true, ((mkRat (27149) 62500))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [519, 31, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (159293) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [516, 39, 521], ⟨areaIndex (5, 7, 8), true, ((mkRat (166761) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [516, 40, 500], ⟨areaIndex (5, 7, 9), true, ((mkRat (298641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 506, 3, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (1737) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 15, 7, 517], ⟨areaIndex (1, 3, 4), true, ((mkRat (2607) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [36, 512, 33, 14, 66], ⟨areaIndex (1, 4, 7), true, ((mkRat (104907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [514, 464, 33, 8, 112], ⟨areaIndex (0, 5, 7), true, ((mkRat (29197) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 505, 37, 523, 517], ⟨areaIndex (3, 7, 9), true, ((mkRat (140703) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [528, 5, 7, 13, 2, 16, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (20421) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [506, 5, 9, 16, 527, 532, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (23623) 200000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [516, 25, 526, 22, 40, 506, 112], ⟨areaIndex (6, 7, 9), true, ((mkRat (23967) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [532, 5, 464], ⟨areaIndex (0, 2, 4), true, ((mkRat (15801) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [533, 5, 530], ⟨areaIndex (0, 2, 7), true, ((mkRat (3571) 10000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [11, 394, 534], ⟨areaIndex (0, 7, 9), true, ((mkRat (175393) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 531, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (326703) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [37, 35, 534], ⟨areaIndex (4, 6, 7), true, ((mkRat (70467) 250000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [516, 40, 534], ⟨areaIndex (5, 7, 9), true, ((mkRat (298647) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [535], ⟨areaIndex (0, 1, 3), true, ((mkRat (15801) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [47, 16, 8, 5, 535, 7], ⟨areaIndex (0, 4, 5), true, ((mkRat (4852) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 9, true⟩, [47, 16, 8, 5, 520, 60], ⟨areaIndex (3, 5, 9), false, ((mkRat (296319) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [48, 532, 542, 5, 527, 17, 538], ⟨areaIndex (3, 5, 7), true, ((mkRat (7963) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 0, 7, false⟩, [515, 19, 465, 5, 49, 11], ⟨areaIndex (0, 5, 7), false, ((mkRat (155939) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [54, 539, 11, 475, 530, 33], ⟨areaIndex (5, 6, 7), true, ((mkRat (5489) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 37, 537, 80, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (259479) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 3, 5, true⟩, [99, 534, 394, 11, 8, 544, 524], ⟨areaIndex (3, 5, 6), true, ((mkRat (132587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [543, 40, 31, 548, 7, 542, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (316827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [543, 40, 31, 548, 32, 525, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (16343) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 5, true⟩, [65, 540, 37, 493, 108, 545], ⟨areaIndex (0, 5, 9), false, ((mkRat (655267) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [532, 5, 542], ⟨areaIndex (0, 2, 4), true, ((mkRat (505633) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [11, 499, 550], ⟨areaIndex (0, 7, 8), true, ((mkRat (401079) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [548, 31, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (318587) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 6), [546, 39, 550], ⟨areaIndex (5, 7, 8), true, ((mkRat (83381) 250000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [546, 40, 534], ⟨areaIndex (5, 7, 9), true, ((mkRat (37331) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [527, 2, 9, 541, 50], ⟨areaIndex (0, 1, 7), true, ((mkRat (187169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 538, 3, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (25587) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 538, 3, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (217127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 15, 7, 547], ⟨areaIndex (1, 3, 4), true, ((mkRat (3337) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [544, 542, 33, 8, 112], ⟨areaIndex (0, 5, 7), true, ((mkRat (72993) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 537, 37, 523, 547], ⟨areaIndex (3, 7, 9), true, ((mkRat (70353) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 7), [481, 538, 11, 558, 536, 22, 50], ⟨areaIndex (2, 6, 7), true, ((mkRat (150199) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [546, 25, 556, 22, 40, 538, 112], ⟨areaIndex (6, 7, 9), true, ((mkRat (9587) 100000))⟩⟩,
    ⟨.relation (.six 5 7 3 4 6 8), [22, 555, 420, 544, 24, 546, 65], ⟨areaIndex (3, 6, 8), true, ((mkRat (96709) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [7, 40, 542, 31, 8, 35, 112], ⟨areaIndex (0, 6, 9), true, ((mkRat (161919) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [11, 566, 564], ⟨areaIndex (0, 7, 9), true, ((mkRat (350789) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 562, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (163353) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [548, 565, 39], ⟨areaIndex (3, 5, 8), true, ((mkRat (40287) 125000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [37, 35, 564], ⟨areaIndex (4, 6, 7), true, ((mkRat (28187) 100000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [546, 40, 564], ⟨areaIndex (5, 7, 9), true, ((mkRat (5973) 20000))⟩⟩,
    ⟨.relation (.contact 0), [552], ⟨areaIndex (0, 1, 3), true, ((mkRat (505633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [54, 570, 11, 549, 54], ⟨areaIndex (0, 4, 6), false, ((mkRat (293937) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [54, 570, 11, 549, 559, 568], ⟨areaIndex (3, 6, 7), true, ((mkRat (95129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [54, 570, 11, 549, 561, 33], ⟨areaIndex (5, 6, 7), true, ((mkRat (109781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 37, 567, 80, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (103791) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 3, false⟩, [54, 37, 567, 80, 3, 558, 17], ⟨areaIndex (2, 3, 9), true, ((mkRat (30333) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 4, false⟩, [54, 37, 567, 80, 552, 61], ⟨areaIndex (2, 4, 9), false, ((mkRat (6663) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 4, 5, true⟩, [54, 37, 567, 80, 542, 65], ⟨areaIndex (4, 5, 9), false, ((mkRat (102769) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 9), 6, 4, 5, false⟩, [355, 564, 40, 575, 33, 493], ⟨areaIndex (4, 5, 6), true, ((mkRat (68837) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-279) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 522 (0, 1, 2) false, [((mkRat (-393877) 1000000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 572 (0, 1, 3) false, [((mkRat (-505633) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 9 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 32 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 568 (3, 4, 7) false, [((mkRat (-663353) 500000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 24 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 36 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 511 (0, 1, 5) false, [((mkRat (-207877) 1000000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 13 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 69 (0, 2, 5) true, [((mkRat (108211) 500000), []), (-1, [1, 5])]⟩,
    ⟨.endpoint 16 (2, 3, 5) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 555 (5, 7, 8) true, [((mkRat (-83381) 250000), []), (1, [4, 9]), (-1, [4, 11]), (-1, [5, 8]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 481 (0, 2, 6) true, [((mkRat (-73961) 250000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 574 (3, 6, 7) false, [((mkRat (-95129) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 420 (4, 6, 8) true, [((mkRat (-137251) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 562 (3, 7, 9) true, [((mkRat (-70353) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 38 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 25 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 37 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 580 (4, 5, 6) true, [((mkRat (-68837) 500000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 39 (5, 6, 8) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 40 (5, 6, 9) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 13]), (-1, [5, 6]), (1, [5, 12]), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 8 (0, 3, 5) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 11 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 563 (2, 6, 7) false, [((mkRat (-150199) 1000000), []), (-1, [1, 7]), (1, [1, 9]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 33 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 570 (4, 6, 7) true, [((mkRat (-28187) 100000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 569 (3, 5, 8) false, [((mkRat (-40287) 125000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 554 (3, 5, 9) false, [((mkRat (-318587) 1000000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 573 (0, 4, 6) false, [((mkRat (293937) 500000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 571 (5, 7, 9) true, [((mkRat (-5973) 20000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 10]), (-1, [4, 11]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 9, 5) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 12]), (-1, [4, 13]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.pentagon ⟨⟨(0, 7, 8, 4, 1), true, ((mkRat (6333) 10000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 553, (mkRat (401079) 1000000)⟩, ⟨.record 36, (mkRat (93) 1000)⟩, ⟨.record 14, (mkRat (93) 1000)⟩, ⟨.record 557, (mkRat (187169) 500000)⟩, ⟨.record 54, (mkRat (962743549) 1000000000)⟩, ⟨.record 2, (mkRat (93) 1000)⟩, ⟨.record 57, (mkRat (21367) 31250)⟩⟩, true, ⟨.record 46, 1⟩⟩, [(1, [0, 3]), ((mkRat (-154529761) 100000000), [0, 8]), ((mkRat (-154529761) 100000000), [3, 9]), ((mkRat (154529761) 100000000), [8])]⟩,
    ⟨.pentagon ⟨⟨(0, 2, 3, 9, 4), true, ((mkRat (2641) 5000), (mkRat (1947) 5000), (mkRat (3049) 10000)), ⟨.record 3, (mkRat (279) 1000)⟩, ⟨.record 577, (mkRat (30333) 200000)⟩, ⟨.record 25, (mkRat (93) 1000)⟩, ⟨.record 552, (mkRat (505633) 1000000)⟩, ⟨.record 118, (mkRat (879037) 1000000)⟩, ⟨.record 80, (mkRat (9953) 50000)⟩, ⟨.record 578, (mkRat (6663) 15625)⟩⟩, false, ⟨.record 576, (mkRat (103791) 200000)⟩⟩, [((mkRat (-780441) 800000), [1]), ((mkRat (239121) 160000), [1, 13])]⟩,
    ⟨.pentagon ⟨⟨(0, 5, 3, 9, 4), true, ((mkRat (3049) 10000), (mkRat (1411) 2500), (mkRat (3049) 10000)), ⟨.record 8, (mkRat (93) 1000)⟩, ⟨.record 554, (mkRat (318587) 1000000)⟩, ⟨.record 25, (mkRat (93) 1000)⟩, ⟨.record 542, (mkRat (4852) 15625)⟩, ⟨.record 551, (mkRat (655267) 1000000)⟩, ⟨.record 80, (mkRat (9953) 50000)⟩, ⟨.record 579, (mkRat (102769) 250000)⟩⟩, false, ⟨.record 576, (mkRat (103791) 200000)⟩⟩, [((mkRat (10747383) 12500000), [3, 5]), ((mkRat (-10747383) 12500000), [4]), ((mkRat (34468641) 25000000), [4, 13]), ((mkRat (-34468641) 25000000), [5, 12])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 17 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 560 (1, 3, 4) true, [((mkRat (16663) 20000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 529 (1, 4, 7) false, [((mkRat (-104907) 1000000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 14 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 5 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 44 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 8, 4, 6) [9] false), [((mkRat (-449) 1000), []), (1, [2, 6]), (-1, [2, 10]), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (-1, [7]), (1, [10]), (1, [11])]⟩,
    ⟨.relation (.quad (4, 5, 7, 8) [6, 9] false), [((mkRat (-93) 125), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.quad (4, 6, 7, 8) [9] false), [((mkRat (-449) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 31 (3, 6, 9) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 12]), (-1, [6, 13]), (-1, [7]), (1, [7, 12]), (1, [13])]⟩,
    ⟨.endpoint 35 (4, 6, 9) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 13]), (-1, [6]), (1, [6, 13]), (-1, [7, 12]), (1, [12])]⟩],
    [⟨0, 1, true, ((mkRat (693303) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (279) 1000))⟩,
    ⟨1, 0, true, ((mkRat (393877) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (505633) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (91407) 125000))⟩,
    ⟨4, 9, true, ((mkRat (108539) 250000))⟩,
    ⟨4, 10, false, ((mkRat (845813) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (127841) 200000))⟩,
    ⟨6, 10, true, ((mkRat (239981) 500000))⟩,
    ⟨6, 11, true, ((mkRat (28367) 40000))⟩,
    ⟨7, 9, false, ((mkRat (54779) 62500))⟩,
    ⟨7, 11, true, ((mkRat (720157) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (207877) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (699123) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (312161) 1000000))⟩,
    ⟨11, 4, false, ((mkRat (768899) 1000000))⟩,
    ⟨12, 8, true, ((mkRat (739451) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (73961) 250000))⟩,
    ⟨14, 6, false, ((mkRat (857903) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (817683) 1000000))⟩,
    ⟨16, 12, false, ((mkRat (152899) 200000))⟩,
    ⟨17, 13, false, ((mkRat (54779) 62500))⟩,
    ⟨18, 12, true, ((mkRat (23587) 62500))⟩,
    ⟨18, 13, true, ((mkRat (113749) 200000))⟩,
    ⟨19, 13, false, ((mkRat (214871) 250000))⟩,
    ⟨20, 6, true, ((mkRat (133941) 500000))⟩,
    ⟨21, 6, true, ((mkRat (327949) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (72001) 200000))⟩,
    ⟨23, 4, true, ((mkRat (231101) 500000))⟩,
    ⟨23, 5, false, ((mkRat (108211) 500000))⟩,
    ⟨24, 7, true, ((mkRat (80779) 250000))⟩,
    ⟨25, 6, false, ((mkRat (425329) 500000))⟩,
    ⟨26, 3, false, ((mkRat (19899) 100000))⟩,
    ⟨26, 5, false, ((mkRat (92277) 500000))⟩,
    ⟨26, 8, true, ((mkRat (454223) 500000))⟩,
    ⟨26, 9, true, ((mkRat (162887) 250000))⟩,
    ⟨27, 7, false, ((mkRat (326431) 500000))⟩,
    ⟨28, 4, false, ((mkRat (145987) 200000))⟩,
    ⟨29, 4, false, ((mkRat (724461) 1000000))⟩,
    ⟨29, 13, true, ((mkRat (159149) 250000))⟩,
    ⟨30, 6, false, ((mkRat (179447) 250000))⟩,
    ⟨31, 12, false, ((mkRat (332761) 500000))⟩,
    ⟨32, 0, true, ((mkRat (693303) 1000000))⟩,
    ⟨33, 4, false, ((mkRat (711911) 1000000))⟩,
    ⟨34, 4, false, ((mkRat (350869) 500000))⟩,
    ⟨35, 11, true, ((mkRat (795039) 1000000))⟩,
    ⟨36, 0, false, ((mkRat (999563) 1000000))⟩,
    ⟨37, 13, true, ((mkRat (326379) 500000))⟩,
    ⟨38, 13, true, ((mkRat (657173) 1000000))⟩,
    ⟨39, 3, true, ((mkRat (1163) 12500))⟩,
    ⟨40, 1, false, ((mkRat (110887) 125000))⟩,
    ⟨4, 10, false, ((mkRat (844343) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (240001) 500000))⟩,
    ⟨41, 0, false, ((mkRat (194163) 200000))⟩,
    ⟨7, 9, false, ((mkRat (109527) 125000))⟩,
    ⟨42, 0, false, ((mkRat (238899) 250000))⟩,
    ⟨43, 0, false, ((mkRat (229773) 250000))⟩,
    ⟨9, 4, false, ((mkRat (696147) 1000000))⟩,
    ⟨44, 5, true, ((mkRat (26209) 250000))⟩,
    ⟨12, 10, false, ((mkRat (732717) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (333497) 1000000))⟩,
    ⟨45, 11, true, ((mkRat (401667) 500000))⟩,
    ⟨17, 13, false, ((mkRat (170923) 200000))⟩,
    ⟨18, 12, true, ((mkRat (40491) 100000))⟩,
    ⟨20, 6, true, ((mkRat (77999) 200000))⟩,
    ⟨21, 6, true, ((mkRat (7133) 12500))⟩,
    ⟨23, 2, true, ((mkRat (284187) 1000000))⟩,
    ⟨23, 4, true, ((mkRat (245807) 500000))⟩,
    ⟨24, 7, true, ((mkRat (464799) 1000000))⟩,
    ⟨26, 3, false, ((mkRat (36379) 200000))⟩,
    ⟨26, 5, false, ((mkRat (180409) 1000000))⟩,
    ⟨26, 8, true, ((mkRat (115429) 125000))⟩,
    ⟨26, 9, true, ((mkRat (2817) 4000))⟩,
    ⟨27, 7, false, ((mkRat (624031) 1000000))⟩,
    ⟨29, 4, false, ((mkRat (42943) 62500))⟩,
    ⟨29, 13, true, ((mkRat (680747) 1000000))⟩,
    ⟨30, 6, false, ((mkRat (701383) 1000000))⟩,
    ⟨31, 12, false, ((mkRat (314647) 500000))⟩,
    ⟨46, 2, false, ((mkRat (80479) 200000))⟩,
    ⟨33, 4, false, ((mkRat (134427) 200000))⟩,
    ⟨34, 4, false, ((mkRat (128501) 200000))⟩,
    ⟨47, 10, true, ((mkRat (12743) 25000))⟩,
    ⟨47, 11, true, ((mkRat (831941) 1000000))⟩,
    ⟨48, 11, true, ((mkRat (846537) 1000000))⟩,
    ⟨49, 7, false, ((mkRat (17431) 31250))⟩,
    ⟨49, 11, true, ((mkRat (907007) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (173337) 250000))⟩,
    ⟨0, 2, true, ((mkRat (314509) 1000000))⟩,
    ⟨39, 3, true, ((mkRat (50593) 500000))⟩,
    ⟨40, 1, false, ((mkRat (175461) 200000))⟩,
    ⟨7, 9, false, ((mkRat (852739) 1000000))⟩,
    ⟨43, 0, false, ((mkRat (867639) 1000000))⟩,
    ⟨44, 5, true, ((mkRat (53003) 500000))⟩,
    ⟨12, 10, false, ((mkRat (693823) 1000000))⟩,
    ⟨17, 13, false, ((mkRat (33723) 40000))⟩,
    ⟨18, 12, true, ((mkRat (221307) 500000))⟩,
    ⟨18, 13, true, ((mkRat (700701) 1000000))⟩,
    ⟨19, 13, false, ((mkRat (52537) 62500))⟩,
    ⟨21, 6, true, ((mkRat (150727) 250000))⟩,
    ⟨23, 4, true, ((mkRat (494553) 1000000))⟩,
    ⟨23, 5, false, ((mkRat (165541) 1000000))⟩,
    ⟨24, 6, false, ((mkRat (329991) 500000))⟩,
    ⟨24, 7, true, ((mkRat (517597) 1000000))⟩,
    ⟨24, 8, true, ((mkRat (46397) 50000))⟩,
    ⟨24, 9, false, ((mkRat (770917) 1000000))⟩,
    ⟨26, 3, false, ((mkRat (65197) 500000))⟩,
    ⟨26, 4, false, ((mkRat (579329) 1000000))⟩,
    ⟨26, 5, false, ((mkRat (127613) 1000000))⟩,
    ⟨26, 8, true, ((mkRat (244569) 250000))⟩,
    ⟨26, 9, true, ((mkRat (360773) 500000))⟩,
    ⟨29, 13, true, ((mkRat (11029) 15625))⟩,
    ⟨50, 13, true, ((mkRat (11536) 15625))⟩,
    ⟨51, 12, true, ((mkRat (229881) 500000))⟩,
    ⟨31, 12, false, ((mkRat (612571) 1000000))⟩,
    ⟨32, 0, true, ((mkRat (173337) 250000))⟩,
    ⟨32, 1, false, ((mkRat (867639) 1000000))⟩,
    ⟨46, 2, false, ((mkRat (396979) 1000000))⟩,
    ⟨47, 10, true, ((mkRat (625387) 1000000))⟩,
    ⟨47, 11, true, ((mkRat (473903) 500000))⟩,
    ⟨49, 3, false, ((mkRat (60861) 500000))⟩,
    ⟨49, 6, false, ((mkRat (159621) 250000))⟩,
    ⟨49, 7, false, ((mkRat (528619) 1000000))⟩,
    ⟨49, 8, true, ((mkRat (122433) 125000))⟩,
    ⟨49, 10, true, ((mkRat (658247) 1000000))⟩,
    ⟨49, 11, true, ((mkRat (494489) 500000))⟩],
    [((mkRat (173337) 250000), (mkRat (867639) 1000000)), ((mkRat (173337) 250000), (mkRat (867639) 1000000)), ((mkRat (314509) 1000000), (mkRat (396979) 1000000)), ((mkRat (50593) 500000), (mkRat (60861) 500000)), ((mkRat (494553) 1000000), (mkRat (579329) 1000000)), ((mkRat (53003) 500000), (mkRat (127613) 1000000)), ((mkRat (150727) 250000), (mkRat (159621) 250000)), ((mkRat (517597) 1000000), (mkRat (528619) 1000000)), ((mkRat (122433) 125000), 1), ((mkRat (360773) 500000), (mkRat (770917) 1000000)), ((mkRat (658247) 1000000), (mkRat (693823) 1000000)), ((mkRat (494489) 500000), 1), ((mkRat (229881) 500000), (mkRat (612571) 1000000)), ((mkRat (11536) 15625), (mkRat (52537) 62500))]⟩⟩

def bittt_node_rpmppmpmmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-66033065041) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-495126176991) 1000000000000)),
    .box (0, 4, 5) false ((mkRat (-239509845207) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-269281719041) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-11170108143) 31250000000)),
    .box (0, 5, 7) true ((mkRat (-114614869469) 500000000000)),
    .box (0, 5, 8) true ((mkRat (-80112240467) 200000000000)),
    .box (0, 5, 9) true ((mkRat (-286958435089) 1000000000000)),
    .box (0, 6, 8) true ((mkRat (-229494727587) 1000000000000)),
    .box (0, 6, 9) true ((mkRat (-121312718583) 1000000000000)),
    .box (0, 7, 9) true ((mkRat (-250900791449) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-286691351853) 1000000000000)),
    .box (1, 3, 5) false ((mkRat (-346262580969) 1000000000000))],
   .unsigned (1, 3, 6) ((mkRat (19288410019) 250000000000)) ((mkRat (828466509) 12500000000))⟩

def bittt_node_rpmppmpmmStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rpmppmpmmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmppmpmmStage0SignData1 : List SignStep := (bittt_node_rpmppmpmmStage0.signs.drop 0).take 8
def bittt_node_rpmppmpmmStage0Facts1 : List SFact := bittt_node_rpmppmpmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmmStage0Facts0
theorem bittt_node_rpmppmpmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts0 bittt_node_rpmppmpmmStage0SignData1 = some bittt_node_rpmppmpmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0SignData2 : List SignStep := (bittt_node_rpmppmpmmStage0.signs.drop 8).take 8
def bittt_node_rpmppmpmmStage0Facts2 : List SFact := bittt_node_rpmppmpmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmmStage0Facts1
theorem bittt_node_rpmppmpmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts1 bittt_node_rpmppmpmmStage0SignData2 = some bittt_node_rpmppmpmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0SignData3 : List SignStep := (bittt_node_rpmppmpmmStage0.signs.drop 16).take 8
def bittt_node_rpmppmpmmStage0Facts3 : List SFact := bittt_node_rpmppmpmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmmStage0Facts2
theorem bittt_node_rpmppmpmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts2 bittt_node_rpmppmpmmStage0SignData3 = some bittt_node_rpmppmpmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0SignData4 : List SignStep := (bittt_node_rpmppmpmmStage0.signs.drop 24).take 8
def bittt_node_rpmppmpmmStage0Facts4 : List SFact := bittt_node_rpmppmpmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmmStage0Facts3
theorem bittt_node_rpmppmpmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts3 bittt_node_rpmppmpmmStage0SignData4 = some bittt_node_rpmppmpmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0SignData5 : List SignStep := (bittt_node_rpmppmpmmStage0.signs.drop 32).take 7
def bittt_node_rpmppmpmmStage0Facts5 : List SFact := bittt_node_rpmppmpmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmmStage0Facts4
theorem bittt_node_rpmppmpmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts4 bittt_node_rpmppmpmmStage0SignData5 = some bittt_node_rpmppmpmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts0 bittt_node_rpmppmpmmStage0.signs = some bittt_node_rpmppmpmmStage0Facts5 := by
  let chunks := bittt_node_rpmppmpmmStage0SignData1 ++ (bittt_node_rpmppmpmmStage0SignData2 ++ (bittt_node_rpmppmpmmStage0SignData3 ++ (bittt_node_rpmppmpmmStage0SignData4 ++ (bittt_node_rpmppmpmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmppmpmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts0 steps = some bittt_node_rpmppmpmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmppmpmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmppmpmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmppmpmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmppmpmmStage0Signs4_checked (bittt_node_rpmppmpmmStage0Signs5_checked)))))

theorem bittt_node_rpmppmpmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmppmpmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmppmpmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmppmpmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmppmpmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmppmpmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Seeds5_checked :
    (listSlice bittt_node_rpmppmpmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Seeds6_checked :
    (listSlice bittt_node_rpmppmpmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Seeds7_checked :
    (listSlice bittt_node_rpmppmpmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Seeds8_checked :
    (listSlice bittt_node_rpmppmpmmStage0.area.seeds (64,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Seeds_checked : bittt_node_rpmppmpmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpmmStage0Seeds0_checked, bittt_node_rpmppmpmmStage0Seeds1_checked, bittt_node_rpmppmpmmStage0Seeds2_checked, bittt_node_rpmppmpmmStage0Seeds3_checked, bittt_node_rpmppmpmmStage0Seeds4_checked, bittt_node_rpmppmpmmStage0Seeds5_checked, bittt_node_rpmppmpmmStage0Seeds6_checked, bittt_node_rpmppmpmmStage0Seeds7_checked, bittt_node_rpmppmpmmStage0Seeds8_checked]

def bittt_node_rpmppmpmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (307607) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (279) 1000))⟩,
    ⟨24, true, ((mkRat (307607) 1000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨249, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨258, true, ((mkRat (93) 1000))⟩,
    ⟨259, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (279) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨17, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨134, false, ((mkRat (176582786893) 226750000000))⟩,
    ⟨147, false, ((mkRat (21367) 31250))⟩,
    ⟨234, false, ((mkRat (176582786893) 226750000000))⟩,
    ⟨238, false, ((mkRat (21367) 31250))⟩,
    ⟨239, false, ((mkRat (610259487129) 1000000000000))⟩,
    ⟨247, false, ((mkRat (11021383889) 12500000000))⟩,
    ⟨279, false, ((mkRat (9507547761) 15625000000))⟩,
    ⟨345, false, ((mkRat (90743717747) 113375000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨457, false, ((mkRat (2557058603) 3125000000))⟩,
    ⟨458, false, ((mkRat (357881339) 500000000))⟩,
    ⟨579, false, ((mkRat (12600604947) 20000000000))⟩,
    ⟨235, false, ((mkRat (108211) 500000))⟩,
    ⟨25, false, ((mkRat (108211) 500000))⟩,
    ⟨49, false, ((mkRat (73843) 125000))⟩,
    ⟨459, false, ((mkRat (446259) 1000000))⟩,
    ⟨15, true, ((mkRat (27113) 200000))⟩,
    ⟨45, true, ((mkRat (66191) 250000))⟩,
    ⟨234, true, ((mkRat (23573) 125000))⟩,
    ⟨37, true, ((mkRat (200037) 1000000))⟩,
    ⟨345, true, ((mkRat (284249) 1000000))⟩,
    ⟨48, true, ((mkRat (667) 5000))⟩,
    ⟨134, true, ((mkRat (5863) 40000))⟩,
    ⟨248, true, ((mkRat (111947) 1000000))⟩,
    ⟨49, true, ((mkRat (9953) 50000))⟩,
    ⟨459, true, ((mkRat (1986) 15625))⟩,
    ⟨58, true, ((mkRat (79927) 500000))⟩,
    ⟨59, true, ((mkRat (79927) 500000))⟩,
    ⟨57, true, ((mkRat (55701) 500000))⟩,
    ⟨567, true, ((mkRat (99323) 1000000))⟩,
    ⟨678, true, ((mkRat (53209) 500000))⟩,
    ⟨379, true, ((mkRat (58143) 500000))⟩,
    ⟨245, true, ((mkRat (100219) 1000000))⟩,
    ⟨257, true, ((mkRat (223) 2000))⟩,
    ⟨68, true, ((mkRat (148369) 1000000))⟩,
    ⟨456, true, ((mkRat (30803) 250000))⟩,
    ⟨46, true, ((mkRat (191993) 1000000))⟩,
    ⟨69, true, ((mkRat (138947) 1000000))⟩,
    ⟨279, true, ((mkRat (115329) 1000000))⟩,
    ⟨12, true, ((mkRat (64313) 200000))⟩,
    ⟨24, true, ((mkRat (457983) 1000000))⟩,
    ⟨27, true, ((mkRat (157951) 500000))⟩,
    ⟨48, true, ((mkRat (154313) 1000000))⟩,
    ⟨79, false, ((mkRat (167671) 250000))⟩,
    ⟨79, true, ((mkRat (324947) 1000000))⟩,
    ⟨247, true, ((mkRat (301329) 1000000))⟩,
    ⟨345, true, ((mkRat (77303) 250000))⟩,
    ⟨347, true, ((mkRat (151143) 500000))⟩,
    ⟨578, true, ((mkRat (298741) 1000000))⟩,
    ⟨36, true, ((mkRat (5289) 31250))⟩,
    ⟨13, true, ((mkRat (457983) 1000000))⟩,
    ⟨15, true, ((mkRat (90077) 500000))⟩,
    ⟨45, false, ((mkRat (766901) 1000000))⟩,
    ⟨45, true, ((mkRat (74879) 250000))⟩,
    ⟨56, true, ((mkRat (10359) 100000))⟩,
    ⟨57, true, ((mkRat (59617) 500000))⟩,
    ⟨345, false, ((mkRat (356559) 500000))⟩,
    ⟨359, false, ((mkRat (299889) 500000))⟩,
    ⟨458, true, ((mkRat (160343) 1000000))⟩,
    ⟨357, true, ((mkRat (12319) 100000))⟩,
    ⟨579, false, ((mkRat (72629) 125000))⟩,
    ⟨567, true, ((mkRat (101593) 1000000))⟩,
    ⟨29, false, ((mkRat (879037) 1000000))⟩,
    ⟨49, false, ((mkRat (544797) 1000000))⟩,
    ⟨279, true, ((mkRat (6611) 50000))⟩,
    ⟨379, true, ((mkRat (121351) 1000000))⟩,
    ⟨459, false, ((mkRat (434103) 1000000))⟩,
    ⟨356, true, ((mkRat (62523) 500000))⟩,
    ⟨39, false, ((mkRat (839923) 1000000))⟩,
    ⟨459, true, ((mkRat (130347) 1000000))⟩,
    ⟨46, true, ((mkRat (313717) 1000000))⟩,
    ⟨468, true, ((mkRat (66141) 500000))⟩,
    ⟨678, true, ((mkRat (124901) 1000000))⟩,
    ⟨456, true, ((mkRat (8367) 62500))⟩,
    ⟨248, true, ((mkRat (89847) 500000))⟩,
    ⟨58, true, ((mkRat (663) 4000))⟩,
    ⟨12, true, ((mkRat (183077) 500000))⟩,
    ⟨24, true, ((mkRat (98547) 200000))⟩,
    ⟨26, true, ((mkRat (28959) 100000))⟩,
    ⟨28, true, ((mkRat (1407) 4000))⟩,
    ⟨38, true, ((mkRat (410617) 1000000))⟩,
    ⟨467, false, ((mkRat (556027) 1000000))⟩,
    ⟨347, true, ((mkRat (307351) 1000000))⟩,
    ⟨359, true, ((mkRat (155523) 500000))⟩,
    ⟨578, true, ((mkRat (159747) 500000))⟩,
    ⟨579, true, ((mkRat (287593) 1000000))⟩,
    ⟨15, true, ((mkRat (190459) 1000000))⟩,
    ⟨45, true, ((mkRat (307547) 1000000))⟩,
    ⟨56, true, ((mkRat (106037) 1000000))⟩,
    ⟨58, true, ((mkRat (176183) 1000000))⟩,
    ⟨234, true, ((mkRat (2477) 12500))⟩,
    ⟨37, true, ((mkRat (105097) 500000))⟩,
    ⟨134, true, ((mkRat (19867) 125000))⟩,
    ⟨459, true, ((mkRat (34617) 250000))⟩,
    ⟨57, true, ((mkRat (28727) 200000))⟩,
    ⟨567, true, ((mkRat (13583) 125000))⟩,
    ⟨379, true, ((mkRat (128249) 1000000))⟩,
    ⟨456, true, ((mkRat (2707) 20000))⟩,
    ⟨245, true, ((mkRat (101369) 1000000))⟩,
    ⟨257, true, ((mkRat (115431) 1000000))⟩,
    ⟨68, true, ((mkRat (43439) 250000))⟩,
    ⟨368, true, ((mkRat (46639) 500000))⟩,
    ⟨69, true, ((mkRat (16153) 100000))⟩,
    ⟨12, true, ((mkRat (376459) 1000000))⟩,
    ⟨24, true, ((mkRat (125479) 250000))⟩,
    ⟨26, true, ((mkRat (292037) 1000000))⟩,
    ⟨27, true, ((mkRat (176033) 500000))⟩,
    ⟨28, true, ((mkRat (362183) 1000000))⟩,
    ⟨38, true, ((mkRat (218141) 500000))⟩,
    ⟨79, true, ((mkRat (34753) 100000))⟩,
    ⟨347, true, ((mkRat (314249) 1000000))⟩,
    ⟨578, true, ((mkRat (65313) 200000))⟩,
    ⟨579, true, ((mkRat (36833) 125000))⟩,
    ⟨36, true, ((mkRat (177157) 1000000))⟩,
    ⟨13, true, ((mkRat (125479) 250000))⟩,
    ⟨15, true, ((mkRat (202993) 1000000))⟩,
    ⟨45, true, ((mkRat (309669) 1000000))⟩,
    ⟨56, true, ((mkRat (108431) 1000000))⟩,
    ⟨58, true, ((mkRat (92263) 500000))⟩,
    ⟨245, false, ((mkRat (492003) 1000000))⟩,
    ⟨359, false, ((mkRat (592741) 1000000))⟩,
    ⟨458, true, ((mkRat (188993) 1000000))⟩,
    ⟨357, true, ((mkRat (25091) 200000))⟩,
    ⟨579, false, ((mkRat (1451) 2500))⟩,
    ⟨49, false, ((mkRat (261107) 500000))⟩,
    ⟨379, true, ((mkRat (133741) 1000000))⟩,
    ⟨356, true, ((mkRat (131051) 1000000))⟩,
    ⟨46, true, ((mkRat (316671) 1000000))⟩,
    ⟨468, true, ((mkRat (34311) 250000))⟩,
    ⟨678, true, ((mkRat (25929) 200000))⟩,
    ⟨459, true, ((mkRat (27743) 200000))⟩,
    ⟨456, true, ((mkRat (137173) 1000000))⟩,
    ⟨247, true, ((mkRat (429411) 1000000))⟩,
    ⟨12, true, ((mkRat (388993) 1000000))⟩,
    ⟨24, true, ((mkRat (252019) 500000))⟩,
    ⟨26, true, ((mkRat (294431) 1000000))⟩,
    ⟨28, true, ((mkRat (185263) 500000))⟩,
    ⟨38, true, ((mkRat (444191) 1000000))⟩,
    ⟨39, true, ((mkRat (431687) 1000000))⟩,
    ⟨467, false, ((mkRat (553073) 1000000))⟩,
    ⟨347, true, ((mkRat (319741) 1000000))⟩,
    ⟨359, true, ((mkRat (317051) 1000000))⟩,
    ⟨578, true, ((mkRat (331309) 1000000))⟩,
    ⟨15, true, ((mkRat (20589) 100000))⟩,
    ⟨45, true, ((mkRat (310159) 1000000))⟩,
    ⟨56, true, ((mkRat (13623) 125000))⟩,
    ⟨58, true, ((mkRat (94141) 500000))⟩,
    ⟨234, true, ((mkRat (40469) 200000))⟩,
    ⟨37, true, ((mkRat (214633) 1000000))⟩,
    ⟨134, true, ((mkRat (16581) 100000))⟩,
    ⟨459, true, ((mkRat (69881) 500000))⟩,
    ⟨57, true, ((mkRat (145071) 1000000))⟩,
    ⟨456, true, ((mkRat (137369) 1000000))⟩,
    ⟨567, true, ((mkRat (2727) 25000))⟩,
    ⟨379, true, ((mkRat (138769) 1000000))⟩,
    ⟨245, true, ((mkRat (12751) 125000))⟩,
    ⟨257, true, ((mkRat (23437) 200000))⟩,
    ⟨68, true, ((mkRat (176487) 1000000))⟩,
    ⟨679, true, ((mkRat (94351) 1000000))⟩,
    ⟨249, true, ((mkRat (46729) 500000))⟩,
    ⟨368, true, ((mkRat (9589) 100000))⟩,
    ⟨69, true, ((mkRat (16187) 100000))⟩,
    ⟨12, true, ((mkRat (39189) 100000))⟩,
    ⟨24, true, ((mkRat (505167) 1000000))⟩,
    ⟨26, true, ((mkRat (36873) 125000))⟩,
    ⟨27, true, ((mkRat (44407) 125000))⟩,
    ⟨28, true, ((mkRat (187141) 500000))⟩,
    ⟨38, true, ((mkRat (224767) 500000))⟩,
    ⟨79, true, ((mkRat (349221) 1000000))⟩,
    ⟨347, true, ((mkRat (324769) 1000000))⟩,
    ⟨467, true, ((mkRat (280351) 1000000))⟩,
    ⟨578, true, ((mkRat (13269) 40000))⟩,
    ⟨36, true, ((mkRat (35789) 200000))⟩,
    ⟨13, true, ((mkRat (505167) 1000000))⟩,
    ⟨15, true, ((mkRat (20731) 100000))⟩,
    ⟨45, true, ((mkRat (15521) 50000))⟩,
    ⟨56, true, ((mkRat (4381) 40000))⟩,
    ⟨58, true, ((mkRat (11899) 62500))⟩,
    ⟨245, false, ((mkRat (122759) 250000))⟩,
    ⟨357, true, ((mkRat (63481) 500000))⟩,
    ⟨579, false, ((mkRat (580353) 1000000))⟩,
    ⟨567, true, ((mkRat (27321) 250000))⟩,
    ⟨49, false, ((mkRat (520523) 1000000))⟩,
    ⟨279, true, ((mkRat (190079) 1000000))⟩,
    ⟨356, true, ((mkRat (16533) 125000))⟩,
    ⟨39, false, ((mkRat (419919) 500000))⟩,
    ⟨46, true, ((mkRat (316789) 1000000))⟩,
    ⟨678, true, ((mkRat (26091) 200000))⟩,
    ⟨459, true, ((mkRat (27959) 200000))⟩,
    ⟨456, true, ((mkRat (27507) 200000))⟩,
    ⟨247, true, ((mkRat (429931) 1000000))⟩,
    ⟨12, true, ((mkRat (39331) 100000))⟩,
    ⟨24, true, ((mkRat (126357) 250000))⟩,
    ⟨26, true, ((mkRat (11821) 40000))⟩,
    ⟨28, true, ((mkRat (5881) 15625))⟩,
    ⟨38, true, ((mkRat (225661) 500000))⟩,
    ⟨39, true, ((mkRat (86763) 200000))⟩,
    ⟨467, false, ((mkRat (110591) 200000))⟩,
    ⟨359, true, ((mkRat (39783) 125000))⟩,
    ⟨578, true, ((mkRat (332739) 1000000))⟩,
    ⟨579, true, ((mkRat (59327) 200000))⟩,
    ⟨15, true, ((mkRat (207639) 1000000))⟩,
    ⟨45, true, ((mkRat (3881) 12500))⟩,
    ⟨56, true, ((mkRat (2193) 20000))⟩,
    ⟨58, true, ((mkRat (191283) 1000000))⟩,
    ⟨234, true, ((mkRat (204043) 1000000))⟩,
    ⟨37, true, ((mkRat (108217) 500000))⟩,
    ⟨134, true, ((mkRat (41587) 250000))⟩,
    ⟨459, true, ((mkRat (139853) 1000000))⟩,
    ⟨57, true, ((mkRat (145783) 1000000))⟩,
    ⟨456, true, ((mkRat (68773) 500000))⟩,
    ⟨567, true, ((mkRat (109491) 1000000))⟩,
    ⟨379, true, ((mkRat (69951) 500000))⟩,
    ⟨245, true, ((mkRat (51029) 500000))⟩,
    ⟨257, true, ((mkRat (117853) 1000000))⟩,
    ⟨68, true, ((mkRat (88569) 500000))⟩,
    ⟨679, true, ((mkRat (47659) 500000))⟩,
    ⟨249, true, ((mkRat (46909) 500000))⟩,
    ⟨368, true, ((mkRat (19289) 200000))⟩,
    ⟨69, true, ((mkRat (20239) 125000))⟩,
    ⟨12, true, ((mkRat (393639) 1000000))⟩,
    ⟨24, true, ((mkRat (252769) 500000))⟩,
    ⟨26, true, ((mkRat (5913) 20000))⟩,
    ⟨27, true, ((mkRat (89159) 250000))⟩,
    ⟨28, true, ((mkRat (377283) 1000000))⟩,
    ⟨38, true, ((mkRat (28283) 62500))⟩,
    ⟨79, true, ((mkRat (35023) 100000))⟩,
    ⟨347, true, ((mkRat (162951) 500000))⟩,
    ⟨467, true, ((mkRat (140659) 500000))⟩,
    ⟨578, true, ((mkRat (166473) 500000))⟩,
    ⟨36, true, ((mkRat (179349) 1000000))⟩,
    ⟨13, true, ((mkRat (252769) 500000))⟩,
    ⟨15, true, ((mkRat (1039) 5000))⟩,
    ⟨45, true, ((mkRat (155253) 500000))⟩,
    ⟨56, true, ((mkRat (27443) 250000))⟩,
    ⟨58, true, ((mkRat (19177) 100000))⟩,
    ⟨245, false, ((mkRat (122661) 250000))⟩,
    ⟨359, false, ((mkRat (118539) 200000))⟩,
    ⟨357, true, ((mkRat (127257) 1000000))⟩,
    ⟨579, false, ((mkRat (145087) 250000))⟩,
    ⟨567, true, ((mkRat (54819) 500000))⟩,
    ⟨49, false, ((mkRat (259757) 500000))⟩,
    ⟨279, true, ((mkRat (47713) 250000))⟩,
    ⟨356, true, ((mkRat (66253) 500000))⟩,
    ⟨39, false, ((mkRat (83977) 100000))⟩,
    ⟨46, true, ((mkRat (79203) 250000))⟩,
    ⟨468, true, ((mkRat (137247) 1000000))⟩,
    ⟨678, true, ((mkRat (2613) 20000))⟩,
    ⟨459, true, ((mkRat (27971) 200000))⟩,
    ⟨456, true, ((mkRat (137633) 1000000))⟩,
    ⟨247, true, ((mkRat (215071) 500000))⟩,
    ⟨12, true, ((mkRat (1969) 5000))⟩,
    ⟨24, true, ((mkRat (126391) 250000))⟩,
    ⟨26, true, ((mkRat (73943) 250000))⟩,
    ⟨28, true, ((mkRat (37777) 100000))⟩,
    ⟨38, true, ((mkRat (113233) 250000))⟩,
    ⟨39, true, ((mkRat (434261) 1000000))⟩,
    ⟨467, false, ((mkRat (138233) 250000))⟩,
    ⟨359, true, ((mkRat (159253) 500000))⟩,
    ⟨578, true, ((mkRat (41661) 125000))⟩,
    ⟨579, true, ((mkRat (74489) 250000))⟩,
    ⟨15, true, ((mkRat (103919) 500000))⟩,
    ⟨45, true, ((mkRat (19407) 62500))⟩,
    ⟨56, true, ((mkRat (109801) 1000000))⟩,
    ⟨58, true, ((mkRat (23997) 125000))⟩,
    ⟨234, true, ((mkRat (102213) 500000))⟩,
    ⟨37, true, ((mkRat (5421) 25000))⟩,
    ⟨134, true, ((mkRat (166671) 1000000))⟩,
    ⟨459, true, ((mkRat (1119) 8000))⟩,
    ⟨57, true, ((mkRat (72959) 500000))⟩,
    ⟨456, true, ((mkRat (137637) 1000000))⟩,
    ⟨567, true, ((mkRat (109677) 1000000))⟩,
    ⟨379, true, ((mkRat (70217) 500000))⟩,
    ⟨245, true, ((mkRat (12761) 125000))⟩,
    ⟨257, true, ((mkRat (14751) 125000))⟩,
    ⟨68, true, ((mkRat (22161) 125000))⟩,
    ⟨679, true, ((mkRat (47831) 500000))⟩,
    ⟨249, true, ((mkRat (93973) 1000000))⟩,
    ⟨368, true, ((mkRat (96621) 1000000))⟩,
    ⟨69, true, ((mkRat (161917) 1000000))⟩,
    ⟨12, true, ((mkRat (196919) 500000))⟩,
    ⟨24, true, ((mkRat (316) 625))⟩,
    ⟨26, true, ((mkRat (295801) 1000000))⟩,
    ⟨27, true, ((mkRat (178463) 500000))⟩,
    ⟨28, true, ((mkRat (47247) 125000))⟩,
    ⟨38, true, ((mkRat (226629) 500000))⟩,
    ⟨79, true, ((mkRat (350579) 1000000))⟩,
    ⟨347, true, ((mkRat (163217) 500000))⟩,
    ⟨467, true, ((mkRat (140831) 500000))⟩,
    ⟨578, true, ((mkRat (333327) 1000000))⟩,
    ⟨36, true, ((mkRat (2243) 12500))⟩,
    ⟨13, true, ((mkRat (316) 625))⟩,
    ⟨15, true, ((mkRat (207861) 1000000))⟩,
    ⟨45, true, ((mkRat (7763) 25000))⟩,
    ⟨56, true, ((mkRat (27457) 250000))⟩,
    ⟨58, true, ((mkRat (192099) 1000000))⟩,
    ⟨245, false, ((mkRat (98111) 200000))⟩,
    ⟨359, false, ((mkRat (592659) 1000000))⟩,
    ⟨357, true, ((mkRat (127351) 1000000))⟩,
    ⟨579, false, ((mkRat (580347) 1000000))⟩,
    ⟨567, true, ((mkRat (109729) 1000000))⟩,
    ⟨49, false, ((mkRat (103833) 200000))⟩,
    ⟨279, true, ((mkRat (191113) 1000000))⟩,
    ⟨356, true, ((mkRat (66281) 500000))⟩,
    ⟨39, false, ((mkRat (839741) 1000000))⟩,
    ⟨46, true, ((mkRat (316821) 1000000))⟩,
    ⟨468, true, ((mkRat (549) 4000))⟩,
    ⟨678, true, ((mkRat (16339) 125000))⟩,
    ⟨459, true, ((mkRat (34969) 250000))⟩,
    ⟨456, true, ((mkRat (137659) 1000000))⟩,
    ⟨247, true, ((mkRat (43019) 100000))⟩,
    ⟨12, true, ((mkRat (393861) 1000000))⟩,
    ⟨24, true, ((mkRat (63201) 125000))⟩,
    ⟨26, true, ((mkRat (73957) 250000))⟩,
    ⟨28, true, ((mkRat (378099) 1000000))⟩,
    ⟨38, true, ((mkRat (453349) 1000000))⟩,
    ⟨39, true, ((mkRat (434357) 1000000))⟩,
    ⟨467, false, ((mkRat (552923) 1000000))⟩,
    ⟨359, true, ((mkRat (159281) 500000))⟩,
    ⟨578, true, ((mkRat (333441) 1000000))⟩,
    ⟨579, true, ((mkRat (298391) 1000000))⟩,
    ⟨15, true, ((mkRat (103933) 500000))⟩,
    ⟨45, true, ((mkRat (155261) 500000))⟩,
    ⟨56, true, ((mkRat (54917) 500000))⟩,
    ⟨58, true, ((mkRat (48037) 250000))⟩,
    ⟨234, true, ((mkRat (40921) 200000))⟩,
    ⟨37, true, ((mkRat (217031) 1000000))⟩,
    ⟨134, true, ((mkRat (166783) 1000000))⟩,
    ⟨459, true, ((mkRat (69941) 500000))⟩,
    ⟨57, true, ((mkRat (3649) 25000))⟩,
    ⟨567, true, ((mkRat (109741) 1000000))⟩,
    ⟨379, true, ((mkRat (2197) 15625))⟩,
    ⟨245, true, ((mkRat (102099) 1000000))⟩,
    ⟨257, true, ((mkRat (369) 3125))⟩,
    ⟨68, true, ((mkRat (177323) 1000000))⟩,
    ⟨679, true, ((mkRat (95797) 1000000))⟩,
    ⟨249, true, ((mkRat (47003) 500000))⟩,
    ⟨368, true, ((mkRat (24169) 250000))⟩,
    ⟨69, true, ((mkRat (80959) 500000))⟩,
    ⟨12, true, ((mkRat (196933) 500000))⟩,
    ⟨24, true, ((mkRat (505621) 1000000))⟩,
    ⟨26, true, ((mkRat (147917) 500000))⟩,
    ⟨27, true, ((mkRat (4463) 12500))⟩,
    ⟨28, true, ((mkRat (94537) 250000))⟩,
    ⟨38, true, ((mkRat (453439) 1000000))⟩,
    ⟨79, true, ((mkRat (70143) 200000))⟩,
    ⟨347, true, ((mkRat (20413) 62500))⟩,
    ⟨467, true, ((mkRat (281797) 1000000))⟩,
    ⟨578, true, ((mkRat (333453) 1000000))⟩,
    ⟨36, true, ((mkRat (8973) 50000))⟩,
    ⟨13, true, ((mkRat (505621) 1000000))⟩,
    ⟨15, true, ((mkRat (3248) 15625))⟩,
    ⟨45, true, ((mkRat (12421) 40000))⟩,
    ⟨56, true, ((mkRat (1373) 12500))⟩,
    ⟨58, true, ((mkRat (9609) 50000))⟩,
    ⟨245, false, ((mkRat (245257) 500000))⟩,
    ⟨359, false, ((mkRat (592643) 1000000))⟩,
    ⟨357, true, ((mkRat (31847) 250000))⟩,
    ⟨567, true, ((mkRat (54881) 500000))⟩,
    ⟨49, false, ((mkRat (519029) 1000000))⟩,
    ⟨279, true, ((mkRat (95601) 500000))⟩,
    ⟨356, true, ((mkRat (132579) 1000000))⟩,
    ⟨39, false, ((mkRat (167947) 200000))⟩,
    ⟨46, true, ((mkRat (12673) 40000))⟩,
    ⟨468, true, ((mkRat (137251) 1000000))⟩,
    ⟨678, true, ((mkRat (32683) 250000))⟩,
    ⟨456, true, ((mkRat (34417) 250000))⟩,
    ⟨247, true, ((mkRat (107553) 250000))⟩,
    ⟨12, true, ((mkRat (24617) 62500))⟩,
    ⟨24, true, ((mkRat (63203) 125000))⟩,
    ⟨26, true, ((mkRat (1849) 6250))⟩,
    ⟨28, true, ((mkRat (18909) 50000))⟩,
    ⟨38, true, ((mkRat (453459) 1000000))⟩,
    ⟨39, true, ((mkRat (217189) 500000))⟩,
    ⟨467, false, ((mkRat (552919) 1000000))⟩,
    ⟨359, true, ((mkRat (318579) 1000000))⟩,
    ⟨578, true, ((mkRat (166747) 500000))⟩,
    ⟨579, true, ((mkRat (298559) 1000000))⟩,
    ⟨15, true, ((mkRat (207873) 1000000))⟩,
    ⟨45, true, ((mkRat (155263) 500000))⟩,
    ⟨56, true, ((mkRat (54921) 500000))⟩,
    ⟨58, true, ((mkRat (3003) 15625))⟩,
    ⟨234, true, ((mkRat (25583) 125000))⟩,
    ⟨37, true, ((mkRat (217093) 1000000))⟩,
    ⟨134, true, ((mkRat (166827) 1000000))⟩,
    ⟨459, true, ((mkRat (27977) 200000))⟩,
    ⟨57, true, ((mkRat (145977) 1000000))⟩,
    ⟨567, true, ((mkRat (109767) 1000000))⟩,
    ⟨379, true, ((mkRat (140673) 1000000))⟩,
    ⟨245, true, ((mkRat (102103) 1000000))⟩,
    ⟨257, true, ((mkRat (118103) 1000000))⟩,
    ⟨68, true, ((mkRat (44333) 250000))⟩,
    ⟨679, true, ((mkRat (19169) 200000))⟩,
    ⟨249, true, ((mkRat (47009) 500000))⟩,
    ⟨368, true, ((mkRat (48349) 500000))⟩,
    ⟨12, true, ((mkRat (393873) 1000000))⟩,
    ⟨24, true, ((mkRat (505629) 1000000))⟩,
    ⟨26, true, ((mkRat (147921) 500000))⟩,
    ⟨27, true, ((mkRat (8927) 25000))⟩,
    ⟨28, true, ((mkRat (23637) 62500))⟩,
    ⟨38, true, ((mkRat (45349) 100000))⟩,
    ⟨79, true, ((mkRat (350763) 1000000))⟩,
    ⟨347, true, ((mkRat (326673) 1000000))⟩,
    ⟨467, true, ((mkRat (56369) 200000))⟩,
    ⟨578, true, ((mkRat (333499) 1000000))⟩,
    ⟨36, true, ((mkRat (35893) 200000))⟩,
    ⟨13, true, ((mkRat (505629) 1000000))⟩,
    ⟨15, true, ((mkRat (1663) 8000))⟩,
    ⟨45, true, ((mkRat (310527) 1000000))⟩,
    ⟨56, true, ((mkRat (27461) 250000))⟩,
    ⟨58, true, ((mkRat (96101) 500000))⟩,
    ⟨245, false, ((mkRat (981) 2000))⟩,
    ⟨359, false, ((mkRat (1852) 3125))⟩,
    ⟨357, true, ((mkRat (127401) 1000000))⟩,
    ⟨567, true, ((mkRat (54887) 500000))⟩,
    ⟨49, false, ((mkRat (518981) 1000000))⟩,
    ⟨279, true, ((mkRat (38247) 200000))⟩,
    ⟨356, true, ((mkRat (16573) 125000))⟩,
    ⟨39, false, ((mkRat (839733) 1000000))⟩,
    ⟨46, true, ((mkRat (158413) 500000))⟩,
    ⟨678, true, ((mkRat (6537) 50000))⟩,
    ⟨456, true, ((mkRat (17209) 125000))⟩,
    ⟨247, true, ((mkRat (21511) 50000))⟩,
    ⟨12, true, ((mkRat (3151) 8000))⟩,
    ⟨24, true, ((mkRat (50563) 100000))⟩,
    ⟨26, true, ((mkRat (73961) 250000))⟩,
    ⟨28, true, ((mkRat (189101) 500000))⟩,
    ⟨38, true, ((mkRat (90699) 200000))⟩,
    ⟨39, true, ((mkRat (434383) 1000000))⟩,
    ⟨467, false, ((mkRat (276459) 500000))⟩,
    ⟨359, true, ((mkRat (39823) 125000))⟩,
    ⟨579, true, ((mkRat (298619) 1000000))⟩,
    ⟨15, true, ((mkRat (51969) 250000))⟩,
    ⟨58, true, ((mkRat (96103) 500000))⟩,
    ⟨37, true, ((mkRat (217117) 1000000))⟩,
    ⟨124, true, ((mkRat (21491) 200000))⟩,
    ⟨134, true, ((mkRat (83421) 500000))⟩,
    ⟨459, true, ((mkRat (69943) 500000))⟩,
    ⟨57, true, ((mkRat (145983) 1000000))⟩,
    ⟨567, true, ((mkRat (6861) 62500))⟩,
    ⟨379, true, ((mkRat (17587) 125000))⟩,
    ⟨245, true, ((mkRat (12763) 125000))⟩,
    ⟨257, true, ((mkRat (3691) 31250))⟩,
    ⟨68, true, ((mkRat (35467) 200000))⟩,
    ⟨679, true, ((mkRat (47931) 500000))⟩,
    ⟨249, true, ((mkRat (94023) 1000000))⟩,
    ⟨12, true, ((mkRat (98469) 250000))⟩,
    ⟨24, true, ((mkRat (505631) 1000000))⟩,
    ⟨27, true, ((mkRat (71419) 200000))⟩,
    ⟨79, true, ((mkRat (17539) 50000))⟩,
    ⟨347, true, ((mkRat (40837) 125000))⟩,
    ⟨467, true, ((mkRat (140931) 500000))⟩,
    ⟨578, true, ((mkRat (83379) 250000))⟩,
    ⟨36, true, ((mkRat (89733) 500000))⟩,
    ⟨13, true, ((mkRat (505631) 1000000))⟩,
    ⟨15, true, ((mkRat (207877) 1000000))⟩,
    ⟨145, true, ((mkRat (22681) 200000))⟩,
    ⟨359, false, ((mkRat (592639) 1000000))⟩,
    ⟨357, true, ((mkRat (63703) 500000))⟩,
    ⟨26, false, ((mkRat (668451) 1000000))⟩,
    ⟨567, true, ((mkRat (109779) 1000000))⟩,
    ⟨49, false, ((mkRat (129741) 250000))⟩,
    ⟨279, true, ((mkRat (191247) 1000000))⟩,
    ⟨356, true, ((mkRat (66293) 500000))⟩,
    ⟨39, false, ((mkRat (209933) 250000))⟩,
    ⟨678, true, ((mkRat (130743) 1000000))⟩,
    ⟨12, true, ((mkRat (393877) 1000000))⟩,
    ⟨39, true, ((mkRat (27149) 62500))⟩,
    ⟨359, true, ((mkRat (159293) 500000))⟩,
    ⟨578, true, ((mkRat (166761) 500000))⟩,
    ⟨579, true, ((mkRat (298641) 1000000))⟩,
    ⟨37, true, ((mkRat (1737) 8000))⟩,
    ⟨134, true, ((mkRat (2607) 15625))⟩,
    ⟨147, true, ((mkRat (104907) 1000000))⟩,
    ⟨57, true, ((mkRat (29197) 200000))⟩,
    ⟨379, true, ((mkRat (140703) 1000000))⟩,
    ⟨245, true, ((mkRat (20421) 200000))⟩,
    ⟨257, true, ((mkRat (23623) 200000))⟩,
    ⟨679, true, ((mkRat (23967) 250000))⟩,
    ⟨24, true, ((mkRat (15801) 31250))⟩,
    ⟨27, true, ((mkRat (3571) 10000))⟩,
    ⟨79, true, ((mkRat (175393) 500000))⟩,
    ⟨347, true, ((mkRat (326703) 1000000))⟩,
    ⟨467, true, ((mkRat (70467) 250000))⟩,
    ⟨579, true, ((mkRat (298647) 1000000))⟩,
    ⟨13, true, ((mkRat (15801) 31250))⟩,
    ⟨45, true, ((mkRat (4852) 15625))⟩,
    ⟨359, false, ((mkRat (296319) 500000))⟩,
    ⟨357, true, ((mkRat (7963) 62500))⟩,
    ⟨57, false, ((mkRat (155939) 250000))⟩,
    ⟨567, true, ((mkRat (5489) 50000))⟩,
    ⟨49, false, ((mkRat (259479) 500000))⟩,
    ⟨356, true, ((mkRat (132587) 1000000))⟩,
    ⟨46, true, ((mkRat (316827) 1000000))⟩,
    ⟨678, true, ((mkRat (16343) 125000))⟩,
    ⟨59, false, ((mkRat (655267) 1000000))⟩,
    ⟨24, true, ((mkRat (505633) 1000000))⟩,
    ⟨78, true, ((mkRat (401079) 1000000))⟩,
    ⟨359, true, ((mkRat (318587) 1000000))⟩,
    ⟨578, true, ((mkRat (83381) 250000))⟩,
    ⟨579, true, ((mkRat (37331) 125000))⟩,
    ⟨17, true, ((mkRat (187169) 500000))⟩,
    ⟨234, true, ((mkRat (25587) 125000))⟩,
    ⟨37, true, ((mkRat (217127) 1000000))⟩,
    ⟨134, true, ((mkRat (3337) 20000))⟩,
    ⟨57, true, ((mkRat (72993) 500000))⟩,
    ⟨379, true, ((mkRat (70353) 500000))⟩,
    ⟨267, true, ((mkRat (150199) 1000000))⟩,
    ⟨679, true, ((mkRat (9587) 100000))⟩,
    ⟨368, true, ((mkRat (96709) 1000000))⟩,
    ⟨69, true, ((mkRat (161919) 1000000))⟩,
    ⟨79, true, ((mkRat (350789) 1000000))⟩,
    ⟨347, true, ((mkRat (163353) 500000))⟩,
    ⟨358, true, ((mkRat (40287) 125000))⟩,
    ⟨467, true, ((mkRat (28187) 100000))⟩,
    ⟨579, true, ((mkRat (5973) 20000))⟩,
    ⟨13, true, ((mkRat (505633) 1000000))⟩,
    ⟨46, false, ((mkRat (293937) 500000))⟩,
    ⟨367, true, ((mkRat (95129) 1000000))⟩,
    ⟨567, true, ((mkRat (109781) 1000000))⟩,
    ⟨49, false, ((mkRat (103791) 200000))⟩,
    ⟨239, true, ((mkRat (30333) 200000))⟩,
    ⟨249, false, ((mkRat (6663) 15625))⟩,
    ⟨459, false, ((mkRat (102769) 250000))⟩,
    ⟨456, true, ((mkRat (68837) 500000))⟩]
theorem bittt_node_rpmppmpmmStage0Records_eq : bittt_node_rpmppmpmmStage0Records = bittt_node_rpmppmpmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmppmpmmStage0Area0_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area1_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area2_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area3_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area4_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area5_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area6_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area7_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area8_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area9_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area10_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area11_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area12_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area13_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area14_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area15_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area16_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area17_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area18_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area19_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area20_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area21_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area22_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area23_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area24_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area25_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area26_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area27_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area28_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area29_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area30_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area31_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area32_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area33_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area34_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area35_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area36_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area37_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area38_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area39_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area40_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area41_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area42_checked :
    bittt_node_rpmppmpmmStage0.area.checkSlice .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records (504,9) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Area_checked :
    bittt_node_rpmppmpmmStage0.area.check .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmppmpmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 9)] bittt_node_rpmppmpmmStage0Records_eq (by decide +kernel) bittt_node_rpmppmpmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpmmStage0Area0_checked, bittt_node_rpmppmpmmStage0Area1_checked, bittt_node_rpmppmpmmStage0Area2_checked, bittt_node_rpmppmpmmStage0Area3_checked, bittt_node_rpmppmpmmStage0Area4_checked, bittt_node_rpmppmpmmStage0Area5_checked, bittt_node_rpmppmpmmStage0Area6_checked, bittt_node_rpmppmpmmStage0Area7_checked, bittt_node_rpmppmpmmStage0Area8_checked, bittt_node_rpmppmpmmStage0Area9_checked, bittt_node_rpmppmpmmStage0Area10_checked, bittt_node_rpmppmpmmStage0Area11_checked, bittt_node_rpmppmpmmStage0Area12_checked, bittt_node_rpmppmpmmStage0Area13_checked, bittt_node_rpmppmpmmStage0Area14_checked, bittt_node_rpmppmpmmStage0Area15_checked, bittt_node_rpmppmpmmStage0Area16_checked, bittt_node_rpmppmpmmStage0Area17_checked, bittt_node_rpmppmpmmStage0Area18_checked, bittt_node_rpmppmpmmStage0Area19_checked, bittt_node_rpmppmpmmStage0Area20_checked, bittt_node_rpmppmpmmStage0Area21_checked, bittt_node_rpmppmpmmStage0Area22_checked, bittt_node_rpmppmpmmStage0Area23_checked, bittt_node_rpmppmpmmStage0Area24_checked, bittt_node_rpmppmpmmStage0Area25_checked, bittt_node_rpmppmpmmStage0Area26_checked, bittt_node_rpmppmpmmStage0Area27_checked, bittt_node_rpmppmpmmStage0Area28_checked, bittt_node_rpmppmpmmStage0Area29_checked, bittt_node_rpmppmpmmStage0Area30_checked, bittt_node_rpmppmpmmStage0Area31_checked, bittt_node_rpmppmpmmStage0Area32_checked, bittt_node_rpmppmpmmStage0Area33_checked, bittt_node_rpmppmpmmStage0Area34_checked, bittt_node_rpmppmpmmStage0Area35_checked, bittt_node_rpmppmpmmStage0Area36_checked, bittt_node_rpmppmpmmStage0Area37_checked, bittt_node_rpmppmpmmStage0Area38_checked, bittt_node_rpmppmpmmStage0Area39_checked, bittt_node_rpmppmpmmStage0Area40_checked, bittt_node_rpmppmpmmStage0Area41_checked, bittt_node_rpmppmpmmStage0Area42_checked]

theorem bittt_node_rpmppmpmmStage0Factors0_checked :
    (listSlice bittt_node_rpmppmpmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Factors1_checked :
    (listSlice bittt_node_rpmppmpmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Factors2_checked :
    (listSlice bittt_node_rpmppmpmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Factors3_checked :
    (listSlice bittt_node_rpmppmpmmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Factors4_checked :
    (listSlice bittt_node_rpmppmpmmStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Factors5_checked :
    (listSlice bittt_node_rpmppmpmmStage0.coordinate.factors (40,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Factors6_checked :
    (listSlice bittt_node_rpmppmpmmStage0.coordinate.factors (48,4)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Factors_checked : bittt_node_rpmppmpmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpmmStage0Factors0_checked, bittt_node_rpmppmpmmStage0Factors1_checked, bittt_node_rpmppmpmmStage0Factors2_checked, bittt_node_rpmppmpmmStage0Factors3_checked, bittt_node_rpmppmpmmStage0Factors4_checked, bittt_node_rpmppmpmmStage0Factors5_checked, bittt_node_rpmppmpmmStage0Factors6_checked]

def bittt_node_rpmppmpmmStage0CutData1 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmppmpmmStage0CutBox1 : Box := [((mkRat (505633) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmppmpmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0CutData1 = some bittt_node_rpmppmpmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData2 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmppmpmmStage0CutBox2 : Box := [((mkRat (505633) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (127841) 200000), (mkRat (11027) 12500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (28367) 40000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmppmpmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox1 bittt_node_rpmppmpmmStage0CutData2 = some bittt_node_rpmppmpmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData3 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmppmpmmStage0CutBox3 : Box := [((mkRat (505633) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (207877) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (127841) 200000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (720157) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmppmpmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox2 bittt_node_rpmppmpmmStage0CutData3 = some bittt_node_rpmppmpmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData4 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmppmpmmStage0CutBox4 : Box := [((mkRat (505633) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (207877) 1000000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (25237) 100000), (mkRat (857903) 1000000)), ((mkRat (73961) 250000), (mkRat (817683) 1000000)), ((mkRat (739451) 1000000), 1), ((mkRat (127841) 200000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (720157) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmppmpmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox3 bittt_node_rpmppmpmmStage0CutData4 = some bittt_node_rpmppmpmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData5 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmppmpmmStage0CutBox5 : Box := [((mkRat (505633) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (207877) 1000000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (25237) 100000), (mkRat (857903) 1000000)), ((mkRat (73961) 250000), (mkRat (817683) 1000000)), ((mkRat (739451) 1000000), 1), ((mkRat (127841) 200000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (720157) 1000000), 1), ((mkRat (23587) 62500), (mkRat (152899) 200000)), ((mkRat (113749) 200000), (mkRat (214871) 250000))]
theorem bittt_node_rpmppmpmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox4 bittt_node_rpmppmpmmStage0CutData5 = some bittt_node_rpmppmpmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData6 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmppmpmmStage0CutBox6 : Box := [((mkRat (505633) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (72001) 200000), (mkRat (857903) 1000000)), ((mkRat (73961) 250000), (mkRat (817683) 1000000)), ((mkRat (739451) 1000000), 1), ((mkRat (127841) 200000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (720157) 1000000), 1), ((mkRat (23587) 62500), (mkRat (152899) 200000)), ((mkRat (113749) 200000), (mkRat (214871) 250000))]
theorem bittt_node_rpmppmpmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox5 bittt_node_rpmppmpmmStage0CutData6 = some bittt_node_rpmppmpmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData7 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmppmpmmStage0CutBox7 : Box := [((mkRat (505633) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (19899) 100000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (92277) 500000)), ((mkRat (72001) 200000), (mkRat (425329) 500000)), ((mkRat (80779) 250000), (mkRat (817683) 1000000)), ((mkRat (454223) 500000), 1), ((mkRat (127841) 200000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (720157) 1000000), 1), ((mkRat (23587) 62500), (mkRat (152899) 200000)), ((mkRat (113749) 200000), (mkRat (214871) 250000))]
theorem bittt_node_rpmppmpmmStage0Cut7_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox6 bittt_node_rpmppmpmmStage0CutData7 = some bittt_node_rpmppmpmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData8 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmppmpmmStage0CutBox8 : Box := [((mkRat (505633) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (19899) 100000)), ((mkRat (231101) 500000), (mkRat (724461) 1000000)), ((mkRat (93) 1000), (mkRat (92277) 500000)), ((mkRat (72001) 200000), (mkRat (425329) 500000)), ((mkRat (80779) 250000), (mkRat (326431) 500000)), ((mkRat (454223) 500000), 1), ((mkRat (162887) 250000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (720157) 1000000), 1), ((mkRat (23587) 62500), (mkRat (152899) 200000)), ((mkRat (159149) 250000), (mkRat (214871) 250000))]
theorem bittt_node_rpmppmpmmStage0Cut8_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox7 bittt_node_rpmppmpmmStage0CutData8 = some bittt_node_rpmppmpmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData9 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmppmpmmStage0CutBox9 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (19899) 100000)), ((mkRat (231101) 500000), (mkRat (350869) 500000)), ((mkRat (93) 1000), (mkRat (92277) 500000)), ((mkRat (72001) 200000), (mkRat (179447) 250000)), ((mkRat (80779) 250000), (mkRat (326431) 500000)), ((mkRat (454223) 500000), 1), ((mkRat (162887) 250000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (720157) 1000000), 1), ((mkRat (23587) 62500), (mkRat (332761) 500000)), ((mkRat (159149) 250000), (mkRat (214871) 250000))]
theorem bittt_node_rpmppmpmmStage0Cut9_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox8 bittt_node_rpmppmpmmStage0CutData9 = some bittt_node_rpmppmpmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData10 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmppmpmmStage0CutBox10 : Box := [((mkRat (693303) 1000000), (mkRat (999563) 1000000)), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (1163) 12500), (mkRat (19899) 100000)), ((mkRat (231101) 500000), (mkRat (350869) 500000)), ((mkRat (93) 1000), (mkRat (92277) 500000)), ((mkRat (72001) 200000), (mkRat (179447) 250000)), ((mkRat (80779) 250000), (mkRat (326431) 500000)), ((mkRat (454223) 500000), 1), ((mkRat (162887) 250000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (795039) 1000000), 1), ((mkRat (23587) 62500), (mkRat (332761) 500000)), ((mkRat (657173) 1000000), (mkRat (214871) 250000))]
theorem bittt_node_rpmppmpmmStage0Cut10_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox9 bittt_node_rpmppmpmmStage0CutData10 = some bittt_node_rpmppmpmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData11 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmppmpmmStage0CutBox11 : Box := [((mkRat (693303) 1000000), (mkRat (194163) 200000)), ((mkRat (693303) 1000000), (mkRat (110887) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (1163) 12500), (mkRat (19899) 100000)), ((mkRat (231101) 500000), (mkRat (350869) 500000)), ((mkRat (93) 1000), (mkRat (92277) 500000)), ((mkRat (72001) 200000), (mkRat (179447) 250000)), ((mkRat (80779) 250000), (mkRat (326431) 500000)), ((mkRat (454223) 500000), 1), ((mkRat (162887) 250000), (mkRat (109527) 125000)), ((mkRat (240001) 500000), (mkRat (844343) 1000000)), ((mkRat (795039) 1000000), 1), ((mkRat (23587) 62500), (mkRat (332761) 500000)), ((mkRat (657173) 1000000), (mkRat (214871) 250000))]
theorem bittt_node_rpmppmpmmStage0Cut11_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox10 bittt_node_rpmppmpmmStage0CutData11 = some bittt_node_rpmppmpmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData12 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmppmpmmStage0CutBox12 : Box := [((mkRat (693303) 1000000), (mkRat (229773) 250000)), ((mkRat (693303) 1000000), (mkRat (110887) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (1163) 12500), (mkRat (19899) 100000)), ((mkRat (231101) 500000), (mkRat (696147) 1000000)), ((mkRat (26209) 250000), (mkRat (92277) 500000)), ((mkRat (72001) 200000), (mkRat (179447) 250000)), ((mkRat (80779) 250000), (mkRat (326431) 500000)), ((mkRat (454223) 500000), 1), ((mkRat (162887) 250000), (mkRat (109527) 125000)), ((mkRat (240001) 500000), (mkRat (732717) 1000000)), ((mkRat (795039) 1000000), 1), ((mkRat (23587) 62500), (mkRat (332761) 500000)), ((mkRat (657173) 1000000), (mkRat (214871) 250000))]
theorem bittt_node_rpmppmpmmStage0Cut12_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox11 bittt_node_rpmppmpmmStage0CutData12 = some bittt_node_rpmppmpmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData13 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmppmpmmStage0CutBox13 : Box := [((mkRat (693303) 1000000), (mkRat (229773) 250000)), ((mkRat (693303) 1000000), (mkRat (110887) 125000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (1163) 12500), (mkRat (19899) 100000)), ((mkRat (231101) 500000), (mkRat (696147) 1000000)), ((mkRat (26209) 250000), (mkRat (92277) 500000)), ((mkRat (77999) 200000), (mkRat (179447) 250000)), ((mkRat (333497) 1000000), (mkRat (326431) 500000)), ((mkRat (454223) 500000), 1), ((mkRat (162887) 250000), (mkRat (109527) 125000)), ((mkRat (240001) 500000), (mkRat (732717) 1000000)), ((mkRat (401667) 500000), 1), ((mkRat (40491) 100000), (mkRat (332761) 500000)), ((mkRat (657173) 1000000), (mkRat (170923) 200000))]
theorem bittt_node_rpmppmpmmStage0Cut13_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox12 bittt_node_rpmppmpmmStage0CutData13 = some bittt_node_rpmppmpmmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData14 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmppmpmmStage0CutBox14 : Box := [((mkRat (693303) 1000000), (mkRat (229773) 250000)), ((mkRat (693303) 1000000), (mkRat (110887) 125000)), ((mkRat (284187) 1000000), (mkRat (91249) 226750)), ((mkRat (1163) 12500), (mkRat (36379) 200000)), ((mkRat (245807) 500000), (mkRat (696147) 1000000)), ((mkRat (26209) 250000), (mkRat (92277) 500000)), ((mkRat (7133) 12500), (mkRat (179447) 250000)), ((mkRat (464799) 1000000), (mkRat (326431) 500000)), ((mkRat (454223) 500000), 1), ((mkRat (162887) 250000), (mkRat (109527) 125000)), ((mkRat (240001) 500000), (mkRat (732717) 1000000)), ((mkRat (401667) 500000), 1), ((mkRat (40491) 100000), (mkRat (332761) 500000)), ((mkRat (657173) 1000000), (mkRat (170923) 200000))]
theorem bittt_node_rpmppmpmmStage0Cut14_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox13 bittt_node_rpmppmpmmStage0CutData14 = some bittt_node_rpmppmpmmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData15 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmppmpmmStage0CutBox15 : Box := [((mkRat (693303) 1000000), (mkRat (229773) 250000)), ((mkRat (693303) 1000000), (mkRat (110887) 125000)), ((mkRat (284187) 1000000), (mkRat (91249) 226750)), ((mkRat (1163) 12500), (mkRat (36379) 200000)), ((mkRat (245807) 500000), (mkRat (42943) 62500)), ((mkRat (26209) 250000), (mkRat (180409) 1000000)), ((mkRat (7133) 12500), (mkRat (179447) 250000)), ((mkRat (464799) 1000000), (mkRat (624031) 1000000)), ((mkRat (115429) 125000), 1), ((mkRat (2817) 4000), (mkRat (109527) 125000)), ((mkRat (240001) 500000), (mkRat (732717) 1000000)), ((mkRat (401667) 500000), 1), ((mkRat (40491) 100000), (mkRat (332761) 500000)), ((mkRat (657173) 1000000), (mkRat (170923) 200000))]
theorem bittt_node_rpmppmpmmStage0Cut15_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox14 bittt_node_rpmppmpmmStage0CutData15 = some bittt_node_rpmppmpmmStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData16 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmppmpmmStage0CutBox16 : Box := [((mkRat (693303) 1000000), (mkRat (229773) 250000)), ((mkRat (693303) 1000000), (mkRat (110887) 125000)), ((mkRat (284187) 1000000), (mkRat (80479) 200000)), ((mkRat (1163) 12500), (mkRat (36379) 200000)), ((mkRat (245807) 500000), (mkRat (134427) 200000)), ((mkRat (26209) 250000), (mkRat (180409) 1000000)), ((mkRat (7133) 12500), (mkRat (701383) 1000000)), ((mkRat (464799) 1000000), (mkRat (624031) 1000000)), ((mkRat (115429) 125000), 1), ((mkRat (2817) 4000), (mkRat (109527) 125000)), ((mkRat (240001) 500000), (mkRat (732717) 1000000)), ((mkRat (401667) 500000), 1), ((mkRat (40491) 100000), (mkRat (314647) 500000)), ((mkRat (680747) 1000000), (mkRat (170923) 200000))]
theorem bittt_node_rpmppmpmmStage0Cut16_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox15 bittt_node_rpmppmpmmStage0CutData16 = some bittt_node_rpmppmpmmStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData17 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 80).take 5
def bittt_node_rpmppmpmmStage0CutBox17 : Box := [((mkRat (693303) 1000000), (mkRat (229773) 250000)), ((mkRat (693303) 1000000), (mkRat (110887) 125000)), ((mkRat (284187) 1000000), (mkRat (80479) 200000)), ((mkRat (1163) 12500), (mkRat (36379) 200000)), ((mkRat (245807) 500000), (mkRat (128501) 200000)), ((mkRat (26209) 250000), (mkRat (180409) 1000000)), ((mkRat (7133) 12500), (mkRat (701383) 1000000)), ((mkRat (464799) 1000000), (mkRat (17431) 31250)), ((mkRat (115429) 125000), 1), ((mkRat (2817) 4000), (mkRat (109527) 125000)), ((mkRat (12743) 25000), (mkRat (732717) 1000000)), ((mkRat (846537) 1000000), 1), ((mkRat (40491) 100000), (mkRat (314647) 500000)), ((mkRat (680747) 1000000), (mkRat (170923) 200000))]
theorem bittt_node_rpmppmpmmStage0Cut17_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox16 bittt_node_rpmppmpmmStage0CutData17 = some bittt_node_rpmppmpmmStage0CutBox17 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData18 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 85).take 5
def bittt_node_rpmppmpmmStage0CutBox18 : Box := [((mkRat (693303) 1000000), (mkRat (229773) 250000)), ((mkRat (173337) 250000), (mkRat (175461) 200000)), ((mkRat (314509) 1000000), (mkRat (80479) 200000)), ((mkRat (50593) 500000), (mkRat (36379) 200000)), ((mkRat (245807) 500000), (mkRat (128501) 200000)), ((mkRat (26209) 250000), (mkRat (180409) 1000000)), ((mkRat (7133) 12500), (mkRat (701383) 1000000)), ((mkRat (464799) 1000000), (mkRat (17431) 31250)), ((mkRat (115429) 125000), 1), ((mkRat (2817) 4000), (mkRat (109527) 125000)), ((mkRat (12743) 25000), (mkRat (732717) 1000000)), ((mkRat (907007) 1000000), 1), ((mkRat (40491) 100000), (mkRat (314647) 500000)), ((mkRat (680747) 1000000), (mkRat (170923) 200000))]
theorem bittt_node_rpmppmpmmStage0Cut18_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox17 bittt_node_rpmppmpmmStage0CutData18 = some bittt_node_rpmppmpmmStage0CutBox18 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData19 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 90).take 5
def bittt_node_rpmppmpmmStage0CutBox19 : Box := [((mkRat (693303) 1000000), (mkRat (867639) 1000000)), ((mkRat (173337) 250000), (mkRat (175461) 200000)), ((mkRat (314509) 1000000), (mkRat (80479) 200000)), ((mkRat (50593) 500000), (mkRat (36379) 200000)), ((mkRat (245807) 500000), (mkRat (128501) 200000)), ((mkRat (53003) 500000), (mkRat (180409) 1000000)), ((mkRat (7133) 12500), (mkRat (701383) 1000000)), ((mkRat (464799) 1000000), (mkRat (17431) 31250)), ((mkRat (115429) 125000), 1), ((mkRat (2817) 4000), (mkRat (852739) 1000000)), ((mkRat (12743) 25000), (mkRat (693823) 1000000)), ((mkRat (907007) 1000000), 1), ((mkRat (40491) 100000), (mkRat (314647) 500000)), ((mkRat (680747) 1000000), (mkRat (33723) 40000))]
theorem bittt_node_rpmppmpmmStage0Cut19_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox18 bittt_node_rpmppmpmmStage0CutData19 = some bittt_node_rpmppmpmmStage0CutBox19 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData20 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 95).take 5
def bittt_node_rpmppmpmmStage0CutBox20 : Box := [((mkRat (693303) 1000000), (mkRat (867639) 1000000)), ((mkRat (173337) 250000), (mkRat (175461) 200000)), ((mkRat (314509) 1000000), (mkRat (80479) 200000)), ((mkRat (50593) 500000), (mkRat (36379) 200000)), ((mkRat (494553) 1000000), (mkRat (128501) 200000)), ((mkRat (53003) 500000), (mkRat (180409) 1000000)), ((mkRat (150727) 250000), (mkRat (701383) 1000000)), ((mkRat (464799) 1000000), (mkRat (17431) 31250)), ((mkRat (115429) 125000), 1), ((mkRat (2817) 4000), (mkRat (852739) 1000000)), ((mkRat (12743) 25000), (mkRat (693823) 1000000)), ((mkRat (907007) 1000000), 1), ((mkRat (221307) 500000), (mkRat (314647) 500000)), ((mkRat (700701) 1000000), (mkRat (52537) 62500))]
theorem bittt_node_rpmppmpmmStage0Cut20_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox19 bittt_node_rpmppmpmmStage0CutData20 = some bittt_node_rpmppmpmmStage0CutBox20 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData21 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 100).take 5
def bittt_node_rpmppmpmmStage0CutBox21 : Box := [((mkRat (693303) 1000000), (mkRat (867639) 1000000)), ((mkRat (173337) 250000), (mkRat (175461) 200000)), ((mkRat (314509) 1000000), (mkRat (80479) 200000)), ((mkRat (50593) 500000), (mkRat (36379) 200000)), ((mkRat (494553) 1000000), (mkRat (128501) 200000)), ((mkRat (53003) 500000), (mkRat (165541) 1000000)), ((mkRat (150727) 250000), (mkRat (329991) 500000)), ((mkRat (517597) 1000000), (mkRat (17431) 31250)), ((mkRat (46397) 50000), 1), ((mkRat (2817) 4000), (mkRat (770917) 1000000)), ((mkRat (12743) 25000), (mkRat (693823) 1000000)), ((mkRat (907007) 1000000), 1), ((mkRat (221307) 500000), (mkRat (314647) 500000)), ((mkRat (700701) 1000000), (mkRat (52537) 62500))]
theorem bittt_node_rpmppmpmmStage0Cut21_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox20 bittt_node_rpmppmpmmStage0CutData21 = some bittt_node_rpmppmpmmStage0CutBox21 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData22 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 105).take 5
def bittt_node_rpmppmpmmStage0CutBox22 : Box := [((mkRat (693303) 1000000), (mkRat (867639) 1000000)), ((mkRat (173337) 250000), (mkRat (175461) 200000)), ((mkRat (314509) 1000000), (mkRat (80479) 200000)), ((mkRat (50593) 500000), (mkRat (65197) 500000)), ((mkRat (494553) 1000000), (mkRat (579329) 1000000)), ((mkRat (53003) 500000), (mkRat (127613) 1000000)), ((mkRat (150727) 250000), (mkRat (329991) 500000)), ((mkRat (517597) 1000000), (mkRat (17431) 31250)), ((mkRat (244569) 250000), 1), ((mkRat (360773) 500000), (mkRat (770917) 1000000)), ((mkRat (12743) 25000), (mkRat (693823) 1000000)), ((mkRat (907007) 1000000), 1), ((mkRat (221307) 500000), (mkRat (314647) 500000)), ((mkRat (700701) 1000000), (mkRat (52537) 62500))]
theorem bittt_node_rpmppmpmmStage0Cut22_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox21 bittt_node_rpmppmpmmStage0CutData22 = some bittt_node_rpmppmpmmStage0CutBox22 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData23 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 110).take 5
def bittt_node_rpmppmpmmStage0CutBox23 : Box := [((mkRat (173337) 250000), (mkRat (867639) 1000000)), ((mkRat (173337) 250000), (mkRat (175461) 200000)), ((mkRat (314509) 1000000), (mkRat (80479) 200000)), ((mkRat (50593) 500000), (mkRat (65197) 500000)), ((mkRat (494553) 1000000), (mkRat (579329) 1000000)), ((mkRat (53003) 500000), (mkRat (127613) 1000000)), ((mkRat (150727) 250000), (mkRat (329991) 500000)), ((mkRat (517597) 1000000), (mkRat (17431) 31250)), ((mkRat (244569) 250000), 1), ((mkRat (360773) 500000), (mkRat (770917) 1000000)), ((mkRat (12743) 25000), (mkRat (693823) 1000000)), ((mkRat (907007) 1000000), 1), ((mkRat (229881) 500000), (mkRat (612571) 1000000)), ((mkRat (11536) 15625), (mkRat (52537) 62500))]
theorem bittt_node_rpmppmpmmStage0Cut23_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox22 bittt_node_rpmppmpmmStage0CutData23 = some bittt_node_rpmppmpmmStage0CutBox23 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData24 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 115).take 5
def bittt_node_rpmppmpmmStage0CutBox24 : Box := [((mkRat (173337) 250000), (mkRat (867639) 1000000)), ((mkRat (173337) 250000), (mkRat (867639) 1000000)), ((mkRat (314509) 1000000), (mkRat (396979) 1000000)), ((mkRat (50593) 500000), (mkRat (60861) 500000)), ((mkRat (494553) 1000000), (mkRat (579329) 1000000)), ((mkRat (53003) 500000), (mkRat (127613) 1000000)), ((mkRat (150727) 250000), (mkRat (329991) 500000)), ((mkRat (517597) 1000000), (mkRat (17431) 31250)), ((mkRat (244569) 250000), 1), ((mkRat (360773) 500000), (mkRat (770917) 1000000)), ((mkRat (625387) 1000000), (mkRat (693823) 1000000)), ((mkRat (473903) 500000), 1), ((mkRat (229881) 500000), (mkRat (612571) 1000000)), ((mkRat (11536) 15625), (mkRat (52537) 62500))]
theorem bittt_node_rpmppmpmmStage0Cut24_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox23 bittt_node_rpmppmpmmStage0CutData24 = some bittt_node_rpmppmpmmStage0CutBox24 := by
  decide +kernel

def bittt_node_rpmppmpmmStage0CutData25 : List Cut := (bittt_node_rpmppmpmmStage0.coordinate.updates.drop 120).take 5
def bittt_node_rpmppmpmmStage0CutBox25 : Box := [((mkRat (173337) 250000), (mkRat (867639) 1000000)), ((mkRat (173337) 250000), (mkRat (867639) 1000000)), ((mkRat (314509) 1000000), (mkRat (396979) 1000000)), ((mkRat (50593) 500000), (mkRat (60861) 500000)), ((mkRat (494553) 1000000), (mkRat (579329) 1000000)), ((mkRat (53003) 500000), (mkRat (127613) 1000000)), ((mkRat (150727) 250000), (mkRat (159621) 250000)), ((mkRat (517597) 1000000), (mkRat (528619) 1000000)), ((mkRat (122433) 125000), 1), ((mkRat (360773) 500000), (mkRat (770917) 1000000)), ((mkRat (658247) 1000000), (mkRat (693823) 1000000)), ((mkRat (494489) 500000), 1), ((mkRat (229881) 500000), (mkRat (612571) 1000000)), ((mkRat (11536) 15625), (mkRat (52537) 62500))]
theorem bittt_node_rpmppmpmmStage0Cut25_checked : fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0CutBox24 bittt_node_rpmppmpmmStage0CutData25 = some bittt_node_rpmppmpmmStage0CutBox25 := by
  decide +kernel

theorem bittt_node_rpmppmpmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0.coordinate.updates = some bittt_node_rpmppmpmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmppmpmmStage0CutData1 ++ (bittt_node_rpmppmpmmStage0CutData2 ++ (bittt_node_rpmppmpmmStage0CutData3 ++ (bittt_node_rpmppmpmmStage0CutData4 ++ (bittt_node_rpmppmpmmStage0CutData5 ++ (bittt_node_rpmppmpmmStage0CutData6 ++ (bittt_node_rpmppmpmmStage0CutData7 ++ (bittt_node_rpmppmpmmStage0CutData8 ++ (bittt_node_rpmppmpmmStage0CutData9 ++ (bittt_node_rpmppmpmmStage0CutData10 ++ (bittt_node_rpmppmpmmStage0CutData11 ++ (bittt_node_rpmppmpmmStage0CutData12 ++ (bittt_node_rpmppmpmmStage0CutData13 ++ (bittt_node_rpmppmpmmStage0CutData14 ++ (bittt_node_rpmppmpmmStage0CutData15 ++ (bittt_node_rpmppmpmmStage0CutData16 ++ (bittt_node_rpmppmpmmStage0CutData17 ++ (bittt_node_rpmppmpmmStage0CutData18 ++ (bittt_node_rpmppmpmmStage0CutData19 ++ (bittt_node_rpmppmpmmStage0CutData20 ++ (bittt_node_rpmppmpmmStage0CutData21 ++ (bittt_node_rpmppmpmmStage0CutData22 ++ (bittt_node_rpmppmpmmStage0CutData23 ++ (bittt_node_rpmppmpmmStage0CutData24 ++ (bittt_node_rpmppmpmmStage0CutData25))))))))))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmppmpmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmppmpmmStage0CutBox25 = bittt_node_rpmppmpmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0Input updates = some bittt_node_rpmppmpmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut16_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut17_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut18_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut19_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut20_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut21_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut22_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut23_checked (fastRefineBox_compose bittt_node_rpmppmpmmStage0Cut24_checked (bittt_node_rpmppmpmmStage0Cut25_checked))))))))))))))))))))))))))

theorem bittt_node_rpmppmpmmStage0Coordinate_checked :
    bittt_node_rpmppmpmmStage0.coordinate.check .bittt bittt_node_rpmppmpmmStage0Input bittt_node_rpmppmpmmStage0Facts5 bittt_node_rpmppmpmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmppmpmmStage0Factors_checked bittt_node_rpmppmpmmStage0Cuts_checked

theorem bittt_node_rpmppmpmmStage0_checked : bittt_node_rpmppmpmmStage0.check .bittt bittt_node_rpmppmpmmStage0Input (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmppmpmmStage0Signs_checked bittt_node_rpmppmpmmStage0Area_checked (bittt_node_rpmppmpmmStage0Records_eq ▸ bittt_node_rpmppmpmmStage0Coordinate_checked)

def bittt_node_rpmppmpmmEndInput : Box := [((mkRat (173337) 250000), (mkRat (867639) 1000000)), ((mkRat (173337) 250000), (mkRat (867639) 1000000)), ((mkRat (314509) 1000000), (mkRat (396979) 1000000)), ((mkRat (50593) 500000), (mkRat (60861) 500000)), ((mkRat (494553) 1000000), (mkRat (579329) 1000000)), ((mkRat (53003) 500000), (mkRat (127613) 1000000)), ((mkRat (150727) 250000), (mkRat (159621) 250000)), ((mkRat (517597) 1000000), (mkRat (528619) 1000000)), ((mkRat (122433) 125000), 1), ((mkRat (360773) 500000), (mkRat (770917) 1000000)), ((mkRat (658247) 1000000), (mkRat (693823) 1000000)), ((mkRat (494489) 500000), 1), ((mkRat (229881) 500000), (mkRat (612571) 1000000)), ((mkRat (11536) 15625), (mkRat (52537) 62500))]

def bittt_node_rpmppmpmmEndFacts0 : List SFact := (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmppmpmmEndSignData1 : List SignStep := (bittt_node_rpmppmpmmEnd.signs.drop 0).take 8
def bittt_node_rpmppmpmmEndFacts1 : List SFact := bittt_node_rpmppmpmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmmEndFacts0
theorem bittt_node_rpmppmpmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmppmpmmEndInput bittt_node_rpmppmpmmEndFacts0 bittt_node_rpmppmpmmEndSignData1 = some bittt_node_rpmppmpmmEndFacts1 := by
  decide +kernel

def bittt_node_rpmppmpmmEndSignData2 : List SignStep := (bittt_node_rpmppmpmmEnd.signs.drop 8).take 5
def bittt_node_rpmppmpmmEndFacts2 : List SFact := bittt_node_rpmppmpmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpmmEndFacts1
theorem bittt_node_rpmppmpmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmppmpmmEndInput bittt_node_rpmppmpmmEndFacts1 bittt_node_rpmppmpmmEndSignData2 = some bittt_node_rpmppmpmmEndFacts2 := by
  decide +kernel

theorem bittt_node_rpmppmpmmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmppmpmmEndInput bittt_node_rpmppmpmmEndFacts0 bittt_node_rpmppmpmmEnd.signs = some bittt_node_rpmppmpmmEndFacts2 := by
  let chunks := bittt_node_rpmppmpmmEndSignData1 ++ (bittt_node_rpmppmpmmEndSignData2)
  have hSteps : chunks = bittt_node_rpmppmpmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmpmmEndInput bittt_node_rpmppmpmmEndFacts0 steps = some bittt_node_rpmppmpmmEndFacts2)
    hSteps (replaySigns_compose bittt_node_rpmppmpmmEndSigns1_checked (bittt_node_rpmppmpmmEndSigns2_checked))

theorem bittt_node_rpmppmpmmEnd_checked : bittt_node_rpmppmpmmEnd.check .bittt bittt_node_rpmppmpmmEndInput (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rpmppmpmmEndSigns_checked
  decide +kernel

def bittt_node_rpmppmpmm : Branch :=
  .refine bittt_node_rpmppmpmmStage0 (.geometry bittt_node_rpmppmpmmEnd)

theorem bittt_node_rpmppmpmm_checked : bittt_node_rpmppmpmm.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  change bittt_node_rpmppmpmmStage0.check .bittt bittt_node_rpmppmpmmStage0Input (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) && (bittt_node_rpmppmpmmEnd.check .bittt bittt_node_rpmppmpmmEndInput (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmppmpmmStage0_checked, bittt_node_rpmppmpmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
