module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmmppStage0 : Stage :=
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
    .plucker ⟨2, 0, 6, 7, 8⟩ ((2, 6, 7), false),
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 2, 5, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (307607) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [5], ((mkRat (279) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (307607) 1000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 7) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 9) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (5631180741) 22675000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 2, 9) true .box, ((mkRat (857029) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 5, 8) true .box, ((mkRat (776743549) 1000000000))),
    (.cap (0, 5, 9) true .box, ((mkRat (660025519) 1000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (176582786893) 226750000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (11021383889) 12500000000)))], #[⟨.relation (.fan (0, 2, 3) 5), [43, 20, 11], ⟨areaIndex (0, 2, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [47, 24, 16], ⟨areaIndex (0, 2, 6), false, ((mkRat (671029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 1, 11, 0, 43], ⟨areaIndex (0, 1, 5), true, ((mkRat (27113) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 11, 5, 10, 43], ⟨areaIndex (0, 4, 5), true, ((mkRat (66191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 8⟩), [22, 8, 23, 5, 57], ⟨areaIndex (2, 5, 8), true, ((mkRat (6817) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 9⟩), [22, 9, 24, 5, 57], ⟨areaIndex (2, 5, 9), true, ((mkRat (6817) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [28, 2, 19, 10, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 8⟩), [25, 12, 36, 7, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (19879) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 5, 6⟩), [61, 16, 9, 39, 53], ⟨areaIndex (2, 6, 9), true, ((mkRat (22631) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [62, 5, 10, 17, 2, 20, 42], ⟨areaIndex (2, 4, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 6 7), [6, 40, 15, 60, 7, 38, 52], ⟨areaIndex (2, 6, 7), true, ((mkRat (129557) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 5, 58], ⟨areaIndex (0, 1, 2), true, ((mkRat (64313) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [21, 43, 7], ⟨areaIndex (0, 3, 7), true, ((mkRat (192289) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [65, 5, 59], ⟨areaIndex (0, 2, 4), true, ((mkRat (28503) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [64, 47, 16], ⟨areaIndex (0, 2, 6), false, ((mkRat (325437) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [27, 10, 49], ⟨areaIndex (0, 4, 7), true, ((mkRat (4547) 15625))⟩⟩,
    ⟨.relation (.contact 0), [69], ⟨areaIndex (0, 1, 3), true, ((mkRat (28503) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [43, 20, 11, 5, 67, 72], ⟨areaIndex (0, 1, 5), true, ((mkRat (179707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [43, 20, 11, 5, 69, 10], ⟨areaIndex (0, 4, 5), true, ((mkRat (299069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 8, false⟩, [43, 20, 11, 5, 46, 50], ⟨areaIndex (0, 5, 8), false, ((mkRat (760289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 4, true⟩, [43, 20, 11, 5, 48, 54], ⟨areaIndex (3, 4, 5), false, ((mkRat (356559) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [44, 65, 74, 5, 68, 21, 27], ⟨areaIndex (3, 5, 7), true, ((mkRat (27791) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 2, 7, false⟩, [70, 22, 13, 5, 7, 66], ⟨areaIndex (2, 5, 7), true, ((mkRat (117673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 2, 9, false⟩, [70, 22, 13, 5, 9, 64], ⟨areaIndex (2, 5, 9), true, ((mkRat (11533) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [45, 66, 15, 6, 8, 63], ⟨areaIndex (0, 6, 8), true, ((mkRat (104599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 5, 0, 9, false⟩, [47, 79, 14, 5, 47], ⟨areaIndex (0, 5, 9), false, ((mkRat (648699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [75, 38, 80, 13, 7, 78, 25], ⟨areaIndex (2, 6, 7), true, ((mkRat (169909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 9), 6, 2, 9, false⟩, [81, 39, 16, 13, 9, 79], ⟨areaIndex (2, 6, 9), true, ((mkRat (29007) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 9), 6, 3, 7, false⟩, [81, 39, 16, 13, 68, 77, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (14139) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 5, 73], ⟨areaIndex (0, 1, 2), true, ((mkRat (365707) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [65, 5, 74], ⟨areaIndex (0, 2, 4), true, ((mkRat (490353) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [45, 82, 15], ⟨areaIndex (0, 2, 6), false, ((mkRat (619251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 72, 11, 85, 43], ⟨areaIndex (0, 1, 5), true, ((mkRat (47477) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [86, 11, 5, 10, 43], ⟨areaIndex (0, 4, 5), true, ((mkRat (306997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 7⟩), [22, 7, 82, 5, 87], ⟨areaIndex (2, 5, 7), true, ((mkRat (129743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 9⟩), [22, 9, 83, 5, 87], ⟨areaIndex (2, 5, 9), true, ((mkRat (121651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 8⟩), [25, 71, 36, 7, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (20779) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 5, 6⟩), [91, 16, 9, 39, 81], ⟨areaIndex (2, 6, 9), true, ((mkRat (58467) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 5, 88], ⟨areaIndex (0, 1, 2), true, ((mkRat (93977) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [65, 5, 89], ⟨areaIndex (0, 2, 4), true, ((mkRat (498281) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [95], ⟨areaIndex (0, 1, 3), true, ((mkRat (498281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [43, 20, 11, 5, 94, 96], ⟨areaIndex (0, 1, 5), true, ((mkRat (101013) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [43, 20, 11, 5, 95, 10], ⟨areaIndex (0, 4, 5), true, ((mkRat (308829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 2, 9, false⟩, [87, 22, 13, 5, 9, 93], ⟨areaIndex (2, 5, 9), true, ((mkRat (121787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 7, false⟩, [87, 22, 13, 5, 68, 21, 84], ⟨areaIndex (3, 5, 7), true, ((mkRat (18007) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [45, 82, 15, 6, 8, 92], ⟨areaIndex (0, 6, 8), true, ((mkRat (53011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 5, 0, 9, false⟩, [47, 99, 14, 5, 47], ⟨areaIndex (0, 5, 9), false, ((mkRat (321121) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [75, 38, 101, 13, 7, 90, 25], ⟨areaIndex (2, 6, 7), true, ((mkRat (171639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 9), 6, 2, 9, false⟩, [102, 39, 16, 13, 9, 99], ⟨areaIndex (2, 6, 9), true, ((mkRat (11813) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 9), 6, 3, 7, false⟩, [102, 39, 16, 13, 68, 100, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (28523) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 5, 97], ⟨areaIndex (0, 1, 2), true, ((mkRat (194013) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [65, 5, 98], ⟨areaIndex (0, 2, 4), true, ((mkRat (500113) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [45, 103, 15], ⟨areaIndex (0, 2, 6), false, ((mkRat (617521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 96, 11, 106, 43], ⟨areaIndex (0, 1, 5), true, ((mkRat (102413) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [107, 11, 5, 10, 43], ⟨areaIndex (0, 4, 5), true, ((mkRat (77313) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 7⟩), [22, 7, 103, 5, 108], ⟨areaIndex (2, 5, 7), true, ((mkRat (130367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 9⟩), [22, 9, 104, 5, 108], ⟨areaIndex (2, 5, 9), true, ((mkRat (30577) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 5, 6⟩), [112, 16, 9, 39, 102], ⟨areaIndex (2, 6, 9), true, ((mkRat (23641) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 5, 109], ⟨areaIndex (0, 1, 2), true, ((mkRat (195413) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [65, 5, 110], ⟨areaIndex (0, 2, 4), true, ((mkRat (62567) 125000))⟩⟩,
    ⟨.relation (.contact 0), [115], ⟨areaIndex (0, 1, 3), true, ((mkRat (62567) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [43, 20, 11, 5, 114, 116], ⟨areaIndex (0, 1, 5), true, ((mkRat (102997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [43, 20, 11, 5, 115, 10], ⟨areaIndex (0, 4, 5), true, ((mkRat (6187) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 2, 9, false⟩, [108, 22, 13, 5, 9, 113], ⟨areaIndex (2, 5, 9), true, ((mkRat (122319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 7, false⟩, [108, 22, 13, 5, 68, 21, 105], ⟨areaIndex (3, 5, 7), true, ((mkRat (2256) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 5, 0, 9, false⟩, [47, 119, 14, 5, 47], ⟨areaIndex (0, 5, 9), false, ((mkRat (64171) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [75, 38, 101, 13, 7, 111, 25], ⟨areaIndex (2, 6, 7), true, ((mkRat (85863) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 9), 6, 2, 9, false⟩, [121, 39, 16, 13, 9, 119], ⟨areaIndex (2, 6, 9), true, ((mkRat (23661) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 9), 6, 3, 7, false⟩, [121, 39, 16, 13, 68, 120, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (142703) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 5, 117], ⟨areaIndex (0, 1, 2), true, ((mkRat (195997) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [65, 5, 118], ⟨areaIndex (0, 2, 4), true, ((mkRat (250317) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [45, 122, 15], ⟨areaIndex (0, 2, 6), false, ((mkRat (308717) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 116, 11, 125, 43], ⟨areaIndex (0, 1, 5), true, ((mkRat (25783) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [126, 11, 5, 10, 43], ⟨areaIndex (0, 4, 5), true, ((mkRat (309373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 7⟩), [22, 7, 122, 5, 127], ⟨areaIndex (2, 5, 7), true, ((mkRat (65199) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 9⟩), [22, 9, 123, 5, 127], ⟨areaIndex (2, 5, 9), true, ((mkRat (7647) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 5, 128], ⟨areaIndex (0, 1, 2), true, ((mkRat (49033) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [65, 5, 129], ⟨areaIndex (0, 2, 4), true, ((mkRat (500657) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [131, 47, 5], ⟨areaIndex (0, 5, 9), false, ((mkRat (641677) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [133], ⟨areaIndex (0, 1, 3), true, ((mkRat (500657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [43, 20, 11, 5, 132, 135], ⟨areaIndex (0, 1, 5), true, ((mkRat (41271) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [43, 20, 11, 5, 133, 10], ⟨areaIndex (0, 4, 5), true, ((mkRat (154689) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 7, false⟩, [127, 22, 13, 5, 68, 21, 124], ⟨areaIndex (3, 5, 7), true, ((mkRat (36101) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 2, 7, false⟩, [75, 38, 101, 13, 7, 130, 25], ⟨areaIndex (2, 6, 7), true, ((mkRat (17173) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 9), 6, 3, 7, false⟩, [134, 39, 16, 13, 68, 138, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (142709) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 5, 136], ⟨areaIndex (0, 1, 2), true, ((mkRat (78471) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [65, 5, 137], ⟨areaIndex (0, 2, 4), true, ((mkRat (250331) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [45, 139, 15], ⟨areaIndex (0, 2, 6), false, ((mkRat (61743) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 135, 11, 141, 43], ⟨areaIndex (0, 1, 5), true, ((mkRat (25797) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [142, 11, 5, 10, 43], ⟨areaIndex (0, 4, 5), true, ((mkRat (309379) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 5, 144], ⟨areaIndex (0, 1, 2), true, ((mkRat (49047) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [65, 5, 145], ⟨areaIndex (0, 2, 4), true, ((mkRat (500663) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [147], ⟨areaIndex (0, 1, 3), true, ((mkRat (500663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [43, 20, 11, 5, 146, 148], ⟨areaIndex (0, 1, 5), true, ((mkRat (103191) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [76, 34, 30, 26, 148, 2, 149], ⟨areaIndex (0, 1, 6), true, ((mkRat (160951) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 5, 149], ⟨areaIndex (0, 1, 2), true, ((mkRat (196191) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 148, 11, 151, 43], ⟨areaIndex (0, 1, 5), true, ((mkRat (206383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 5, 152], ⟨areaIndex (0, 1, 2), true, ((mkRat (392383) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-279) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 7 (0, 2, 7) true, [((mkRat (-347) 500), []), (1, [1, 9])]⟩,
    ⟨.endpoint 8 (0, 2, 8) true, [((mkRat (-347) 500), []), (1, [1, 11])]⟩,
    ⟨.endpoint 153 (0, 1, 2) false, [((mkRat (-392383) 1000000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 148 (0, 1, 3) false, [((mkRat (-500663) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 31 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 27 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 28 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 36 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 152 (0, 1, 5) false, [((mkRat (-206383) 1000000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 56 (0, 2, 5) true, [((mkRat (108211) 500000), []), (-1, [1, 5])]⟩,
    ⟨.endpoint 20 (2, 3, 5) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 143 (0, 2, 6) true, [((mkRat (61743) 100000), []), (-1, [1, 7])]⟩,
    ⟨.endpoint 140 (3, 6, 7) false, [((mkRat (-142709) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 150 (0, 1, 6) false, [((mkRat (-160951) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 32 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 29 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 9 (0, 2, 9) true, [((mkRat (-347) 500), []), (1, [1, 13])]⟩,
    ⟨.endpoint 37 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 33 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 34 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 38 (5, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 11]), (1, [5, 6]), (-1, [5, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 39 (5, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 13]), (1, [5, 6]), (-1, [5, 12]), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 11 (0, 3, 5) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 15 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 35 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 18 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 19 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 41 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 5 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 6 (0, 2, 6) true, [((mkRat (-279) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 22 (2, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩],
    [⟨0, 1, true, ((mkRat (693303) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (279) 1000))⟩,
    ⟨1, 1, true, ((mkRat (157341) 200000))⟩,
    ⟨1, 9, true, ((mkRat (347) 500))⟩,
    ⟨2, 11, true, ((mkRat (347) 500))⟩,
    ⟨3, 0, true, ((mkRat (392383) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (500663) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (845813) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (314101) 500000))⟩,
    ⟨7, 10, true, ((mkRat (239981) 500000))⟩,
    ⟨7, 11, true, ((mkRat (28367) 40000))⟩,
    ⟨8, 9, false, ((mkRat (54779) 62500))⟩,
    ⟨8, 11, true, ((mkRat (743347) 1000000))⟩,
    ⟨9, 4, true, ((mkRat (206383) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (2751) 10000))⟩,
    ⟨11, 4, false, ((mkRat (768899) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (784831) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (159151) 200000))⟩,
    ⟨14, 6, true, ((mkRat (160951) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (873651) 1000000))⟩,
    ⟨16, 13, true, ((mkRat (240987) 500000))⟩,
    ⟨17, 1, true, ((mkRat (404887) 500000))⟩,
    ⟨17, 13, true, ((mkRat (347) 500))⟩,
    ⟨18, 13, false, ((mkRat (85507) 100000))⟩,
    ⟨19, 12, false, ((mkRat (156453) 200000))⟩,
    ⟨20, 6, true, ((mkRat (222433) 1000000))⟩,
    ⟨21, 6, false, ((mkRat (743601) 1000000))⟩,
    ⟨22, 6, false, ((mkRat (357279) 500000))⟩,
    ⟨23, 4, true, ((mkRat (231101) 500000))⟩,
    ⟨23, 5, false, ((mkRat (108211) 500000))⟩,
    ⟨24, 6, true, ((mkRat (1913) 6250))⟩,
    ⟨25, 12, true, ((mkRat (229801) 500000))⟩,
    ⟨26, 0, true, ((mkRat (404887) 500000))⟩,
    ⟨27, 3, false, ((mkRat (248261) 1000000))⟩,
    ⟨28, 12, true, ((mkRat (461283) 1000000))⟩,
    ⟨29, 8, true, ((mkRat (185541) 250000))⟩,
    ⟨29, 11, true, ((mkRat (795039) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (844343) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (438111) 500000))⟩,
    ⟨30, 0, false, ((mkRat (15271) 15625))⟩,
    ⟨31, 0, false, ((mkRat (185869) 200000))⟩,
    ⟨12, 7, false, ((mkRat (95309) 125000))⟩,
    ⟨32, 11, true, ((mkRat (108329) 125000))⟩,
    ⟨17, 1, true, ((mkRat (811629) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (169441) 200000))⟩,
    ⟨19, 12, false, ((mkRat (390709) 500000))⟩,
    ⟨22, 6, false, ((mkRat (132609) 200000))⟩,
    ⟨24, 6, true, ((mkRat (342451) 1000000))⟩,
    ⟨24, 7, false, ((mkRat (657503) 1000000))⟩,
    ⟨25, 12, true, ((mkRat (462803) 1000000))⟩,
    ⟨26, 0, true, ((mkRat (811629) 1000000))⟩,
    ⟨26, 1, false, ((mkRat (185869) 200000))⟩,
    ⟨28, 12, true, ((mkRat (468527) 1000000))⟩,
    ⟨29, 8, true, ((mkRat (185617) 250000))⟩,
    ⟨0, 2, true, ((mkRat (300211) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (373381) 500000))⟩,
    ⟨33, 3, true, ((mkRat (10007) 100000))⟩,
    ⟨5, 10, false, ((mkRat (167709) 200000))⟩,
    ⟨7, 10, true, ((mkRat (498761) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (174813) 200000))⟩,
    ⟨31, 0, false, ((mkRat (898541) 1000000))⟩,
    ⟨31, 10, true, ((mkRat (261463) 500000))⟩,
    ⟨34, 4, false, ((mkRat (91207) 125000))⟩,
    ⟨35, 5, true, ((mkRat (10007) 100000))⟩,
    ⟨36, 7, true, ((mkRat (300211) 1000000))⟩,
    ⟨32, 8, true, ((mkRat (195457) 250000))⟩,
    ⟨32, 11, true, ((mkRat (174877) 200000))⟩,
    ⟨17, 1, true, ((mkRat (204791) 250000))⟩,
    ⟨17, 13, true, ((mkRat (373381) 500000))⟩,
    ⟨18, 13, false, ((mkRat (422549) 500000))⟩,
    ⟨19, 12, false, ((mkRat (30563) 40000))⟩,
    ⟨22, 6, false, ((mkRat (630581) 1000000))⟩,
    ⟨23, 4, true, ((mkRat (47977) 100000))⟩,
    ⟨23, 5, false, ((mkRat (20063) 100000))⟩,
    ⟨24, 6, true, ((mkRat (37493) 100000))⟩,
    ⟨24, 7, false, ((mkRat (586023) 1000000))⟩,
    ⟨37, 4, false, ((mkRat (719631) 1000000))⟩,
    ⟨25, 12, true, ((mkRat (9509) 20000))⟩,
    ⟨26, 0, true, ((mkRat (204791) 250000))⟩,
    ⟨26, 1, false, ((mkRat (898541) 1000000))⟩,
    ⟨27, 2, false, ((mkRat (397727) 1000000))⟩,
    ⟨27, 3, false, ((mkRat (56369) 250000))⟩,
    ⟨28, 12, true, ((mkRat (481073) 1000000))⟩],
    [((mkRat (204791) 250000), (mkRat (898541) 1000000)), ((mkRat (204791) 250000), (mkRat (898541) 1000000)), ((mkRat (300211) 1000000), (mkRat (397727) 1000000)), ((mkRat (10007) 100000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (719631) 1000000)), ((mkRat (10007) 100000), (mkRat (20063) 100000)), ((mkRat (37493) 100000), (mkRat (630581) 1000000)), ((mkRat (300211) 1000000), (mkRat (586023) 1000000)), ((mkRat (195457) 250000), 1), ((mkRat (373381) 500000), (mkRat (174813) 200000)), ((mkRat (261463) 500000), (mkRat (167709) 200000)), ((mkRat (174877) 200000), 1), ((mkRat (481073) 1000000), (mkRat (30563) 40000)), ((mkRat (373381) 500000), (mkRat (422549) 500000))]⟩⟩

def bittt_node_rpmpmmmppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-49411910613) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-17714749699) 40000000000)),
    .box (0, 4, 5) false ((mkRat (-10863318753) 25000000000)),
    .box (0, 4, 6) false ((mkRat (-60698969513) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-36315460419) 125000000000)),
    .box (0, 5, 7) true ((mkRat (-7882200237) 50000000000)),
    .box (0, 5, 8) true ((mkRat (-2512664081) 10000000000)),
    .box (0, 5, 9) true ((mkRat (-20497763749) 100000000000)),
    .box (0, 7, 9) true ((mkRat (84011773939) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-147942080027) 500000000000)),
    .box (1, 3, 5) false ((mkRat (-245079333657) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-44574546711) 500000000000)),
    .box (1, 5, 7) true ((mkRat (-43148447649) 100000000000)),
    .box (1, 5, 8) true ((mkRat (-6951448023) 20000000000)),
    .box (1, 5, 9) true ((mkRat (-113260632477) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-68310418093) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-2228429689) 15625000000)),
    .box (1, 6, 9) true ((mkRat (-10927003643) 200000000000)),
    .box (1, 7, 9) false ((mkRat (1625091163) 20000000000)),
    .box (1, 8, 9) false ((mkRat (-4818506103) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (2236941461) 50000000000)),
    .box (2, 4, 9) false ((mkRat (-8515136553) 100000000000)),
    .box (2, 5, 6) false ((mkRat (59245765957) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-33418370233) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-5519186453) 200000000000)),
    .box (2, 5, 9) false ((mkRat (-406016551) 62500000000)),
    .box (2, 6, 7) false ((mkRat (-59473431759) 500000000000)),
    .box (2, 6, 8) false ((mkRat (8708135019) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (57302483847) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-890088109) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-54665403317) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-165462422937) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (-3608967591) 25000000000)),
    .box (3, 6, 8) false ((mkRat (-37878655409) 500000000000)),
    .box (3, 6, 9) false ((mkRat (-3329772029) 200000000000)),
    .box (4, 5, 7) true ((mkRat (-6391845487) 20000000000)),
    .box (4, 5, 9) true ((mkRat (-316711) 4000000)),
    .box (4, 6, 7) true ((mkRat (-63864475957) 500000000000)),
    .box (4, 6, 9) true ((mkRat (-3223299279) 1000000000000)),
    .box (5, 6, 7) false ((mkRat (71482168087) 1000000000000)),
    .box (5, 7, 9) true ((mkRat (26497398019) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (11671431617) 250000000000)),
    .support ⟨(2, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .capacity ⟨(1, 3, 7), [9], 6, ((1, 3, 6), false)⟩ true ((mkRat (286927) 500000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (2658303227) 4000000000)),
    .capacity ⟨(5, 6, 9), [], 8, ((6, 8, 9), false)⟩ false ((mkRat (3480119897) 12500000000)),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((0, 8, 9), false)],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (41939353681) 62500000000))),
    (.floor (0, 1, 3) false, ((mkRat (204791) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (204791) 250000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (35813235707) 50000000000))),
    (.cost (0, 2, 9) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (227580526737) 250000000000))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 3, 7) true, ((mkRat (69807) 200000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 9) true, ((mkRat (17714749699) 40000000000))),
    (.cost (0, 5, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (352863452427) 1000000000000))),
    (.floor (1, 2, 4) true, ((mkRat (86514279073) 500000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (7578772849) 50000000000))),
    (.floor (1, 4, 5) false, ((mkRat (592584691) 5000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 2, 3) true .box, ((mkRat (357374016307) 1000000000000))),
    (.cap (0, 2, 6) true .box, ((mkRat (526565692443) 1000000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (157076647833) 200000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (898541) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (96995788523) 100000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (421505931307) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (46263576333) 50000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (54905696371) 62500000000))),
    (.cap (1, 2, 9) true .box, ((mkRat (324602747797) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (74461861657) 250000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (24645114169) 125000000000))),
    (.cap (1, 5, 8) true .box, ((mkRat (185641726581) 250000000000))),
    (.cap (1, 8, 9) false .box, ((mkRat (10239790349) 50000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (57441662363) 125000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (3810282427) 5000000000))),
    (.cap (4, 8, 9) false .box, ((mkRat (3740198641) 20000000000))),
    (.cap (7, 8, 9) true .box, ((mkRat (65706017813) 500000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [48, 31, 12], ⟨areaIndex (0, 8, 9), false, ((mkRat (38393) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [56, 31, 38], ⟨areaIndex (3, 5, 9), false, ((mkRat (136767) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [3, 9, 4, 8, 43], ⟨areaIndex (0, 4, 5), true, ((mkRat (225033) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 9⟩), [7, 9, 4, 12, 43], ⟨areaIndex (0, 5, 9), true, ((mkRat (295849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 9⟩), [7, 14, 5, 15, 45], ⟨areaIndex (0, 6, 9), true, ((mkRat (7201) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 4, 5, 7, 8⟩), [22, 24, 21, 25, 54], ⟨areaIndex (1, 4, 7), true, ((mkRat (318) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 8⟩), [27, 6, 28, 4, 44], ⟨areaIndex (2, 5, 8), true, ((mkRat (142929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [29, 1, 20, 11, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (86019) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [29, 2, 22, 8, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (185677) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 5, 7⟩), [33, 2, 65, 62, 49], ⟨areaIndex (1, 4, 5), true, ((mkRat (29813) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [34, 69, 33, 22, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (383607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 4, 7, 8⟩), [70, 24, 69, 37, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (24563) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 5, 9⟩), [31, 71, 67, 38, 55], ⟨areaIndex (3, 5, 8), true, ((mkRat (334717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [29, 38, 31, 70, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (134097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 5, 8⟩), [31, 63, 12, 38, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (251159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 5, 8⟩), [61, 60, 12, 38, 31], ⟨areaIndex (0, 5, 9), false, ((mkRat (14391) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [73, 26, 23, 42, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (103127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 8⟩), [61, 58, 30, 38, 31], ⟨areaIndex (4, 5, 9), false, ((mkRat (457039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 6, 7, 8⟩), [76, 41, 73, 40, 59], ⟨areaIndex (4, 6, 9), true, ((mkRat (83941) 500000))⟩⟩,
    ⟨.relation (.six 0 2 4 5 6 9), [32, 7, 36, 3, 78, 4, 77], ⟨areaIndex (0, 2, 6), true, ((mkRat (68413) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 8 9), [72, 15, 38, 10, 31, 13, 61], ⟨areaIndex (0, 7, 8), true, ((mkRat (32733) 100000))⟩⟩,
    ⟨.relation (.six 0 9 2 5 6 8), [27, 74, 35, 7, 66, 64, 75], ⟨areaIndex (2, 6, 8), true, ((mkRat (226633) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [29, 0, 68, 16, 11, 17, 47], ⟨areaIndex (1, 2, 8), true, ((mkRat (56489) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 9), [36, 0, 64, 18, 63, 19, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (38753) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 8), [14, 82, 39, 0, 80, 19, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (59121) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [81, 46, 84], ⟨areaIndex (0, 2, 6), false, ((mkRat (376303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [81, 46, 79], ⟨areaIndex (0, 6, 8), false, ((mkRat (329843) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [83, 84, 35], ⟨areaIndex (0, 5, 8), true, ((mkRat (543617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 0, 8, false⟩, [85, 27, 83, 4, 46, 86], ⟨areaIndex (0, 5, 8), false, ((mkRat (267963) 500000))⟩⟩]⟩, .interval 87 88⟩

def bittt_node_rpmpmmmppStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]

def bittt_node_rpmpmmmppStage0Facts0 : List SFact := (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpmmmppStage0SignData1 : List SignStep := (bittt_node_rpmpmmmppStage0.signs.drop 0).take 8
def bittt_node_rpmpmmmppStage0Facts1 : List SFact := bittt_node_rpmpmmmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmppStage0Facts0
theorem bittt_node_rpmpmmmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts0 bittt_node_rpmpmmmppStage0SignData1 = some bittt_node_rpmpmmmppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0SignData2 : List SignStep := (bittt_node_rpmpmmmppStage0.signs.drop 8).take 8
def bittt_node_rpmpmmmppStage0Facts2 : List SFact := bittt_node_rpmpmmmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmppStage0Facts1
theorem bittt_node_rpmpmmmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts1 bittt_node_rpmpmmmppStage0SignData2 = some bittt_node_rpmpmmmppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0SignData3 : List SignStep := (bittt_node_rpmpmmmppStage0.signs.drop 16).take 8
def bittt_node_rpmpmmmppStage0Facts3 : List SFact := bittt_node_rpmpmmmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmppStage0Facts2
theorem bittt_node_rpmpmmmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts2 bittt_node_rpmpmmmppStage0SignData3 = some bittt_node_rpmpmmmppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0SignData4 : List SignStep := (bittt_node_rpmpmmmppStage0.signs.drop 24).take 8
def bittt_node_rpmpmmmppStage0Facts4 : List SFact := bittt_node_rpmpmmmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmppStage0Facts3
theorem bittt_node_rpmpmmmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts3 bittt_node_rpmpmmmppStage0SignData4 = some bittt_node_rpmpmmmppStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0SignData5 : List SignStep := (bittt_node_rpmpmmmppStage0.signs.drop 32).take 6
def bittt_node_rpmpmmmppStage0Facts5 : List SFact := bittt_node_rpmpmmmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmppStage0Facts4
theorem bittt_node_rpmpmmmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts4 bittt_node_rpmpmmmppStage0SignData5 = some bittt_node_rpmpmmmppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts0 bittt_node_rpmpmmmppStage0.signs = some bittt_node_rpmpmmmppStage0Facts5 := by
  let chunks := bittt_node_rpmpmmmppStage0SignData1 ++ (bittt_node_rpmpmmmppStage0SignData2 ++ (bittt_node_rpmpmmmppStage0SignData3 ++ (bittt_node_rpmpmmmppStage0SignData4 ++ (bittt_node_rpmpmmmppStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts0 steps = some bittt_node_rpmpmmmppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmmppStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmmppStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmmppStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmmppStage0Signs4_checked (bittt_node_rpmpmmmppStage0Signs5_checked)))))

theorem bittt_node_rpmpmmmppStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmmppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Seeds_checked : bittt_node_rpmpmmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmppStage0Seeds0_checked, bittt_node_rpmpmmmppStage0Seeds1_checked, bittt_node_rpmpmmmppStage0Seeds2_checked, bittt_node_rpmpmmmppStage0Seeds3_checked, bittt_node_rpmpmmmppStage0Seeds4_checked, bittt_node_rpmpmmmppStage0Seeds5_checked, bittt_node_rpmpmmmppStage0Seeds6_checked]

def bittt_node_rpmpmmmppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (307607) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (279) 1000))⟩,
    ⟨24, true, ((mkRat (307607) 1000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨27, true, ((mkRat (347) 500))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨29, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (5631180741) 22675000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (279) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨28, false, (1)⟩,
    ⟨29, false, ((mkRat (857029) 1000000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨58, false, ((mkRat (776743549) 1000000000))⟩,
    ⟨59, false, ((mkRat (660025519) 1000000000))⟩,
    ⟨234, false, ((mkRat (176582786893) 226750000000))⟩,
    ⟨247, false, ((mkRat (11021383889) 12500000000))⟩,
    ⟨25, false, ((mkRat (108211) 500000))⟩,
    ⟨26, false, ((mkRat (671029) 1000000))⟩,
    ⟨15, true, ((mkRat (27113) 200000))⟩,
    ⟨45, true, ((mkRat (66191) 250000))⟩,
    ⟨258, true, ((mkRat (6817) 62500))⟩,
    ⟨259, true, ((mkRat (6817) 62500))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨78, true, ((mkRat (19879) 200000))⟩,
    ⟨269, true, ((mkRat (22631) 200000))⟩,
    ⟨245, true, ((mkRat (24571) 250000))⟩,
    ⟨267, true, ((mkRat (129557) 1000000))⟩,
    ⟨12, true, ((mkRat (64313) 200000))⟩,
    ⟨37, true, ((mkRat (192289) 500000))⟩,
    ⟨24, true, ((mkRat (28503) 62500))⟩,
    ⟨26, false, ((mkRat (325437) 500000))⟩,
    ⟨47, true, ((mkRat (4547) 15625))⟩,
    ⟨13, true, ((mkRat (28503) 62500))⟩,
    ⟨15, true, ((mkRat (179707) 1000000))⟩,
    ⟨45, true, ((mkRat (299069) 1000000))⟩,
    ⟨58, false, ((mkRat (760289) 1000000))⟩,
    ⟨345, false, ((mkRat (356559) 500000))⟩,
    ⟨357, true, ((mkRat (27791) 200000))⟩,
    ⟨257, true, ((mkRat (117673) 1000000))⟩,
    ⟨259, true, ((mkRat (11533) 100000))⟩,
    ⟨68, true, ((mkRat (104599) 1000000))⟩,
    ⟨59, false, ((mkRat (648699) 1000000))⟩,
    ⟨267, true, ((mkRat (169909) 1000000))⟩,
    ⟨269, true, ((mkRat (29007) 250000))⟩,
    ⟨367, true, ((mkRat (14139) 100000))⟩,
    ⟨12, true, ((mkRat (365707) 1000000))⟩,
    ⟨24, true, ((mkRat (490353) 1000000))⟩,
    ⟨26, false, ((mkRat (619251) 1000000))⟩,
    ⟨15, true, ((mkRat (47477) 250000))⟩,
    ⟨45, true, ((mkRat (306997) 1000000))⟩,
    ⟨257, true, ((mkRat (129743) 1000000))⟩,
    ⟨259, true, ((mkRat (121651) 1000000))⟩,
    ⟨78, true, ((mkRat (20779) 200000))⟩,
    ⟨269, true, ((mkRat (58467) 500000))⟩,
    ⟨12, true, ((mkRat (93977) 250000))⟩,
    ⟨24, true, ((mkRat (498281) 1000000))⟩,
    ⟨13, true, ((mkRat (498281) 1000000))⟩,
    ⟨15, true, ((mkRat (101013) 500000))⟩,
    ⟨45, true, ((mkRat (308829) 1000000))⟩,
    ⟨259, true, ((mkRat (121787) 1000000))⟩,
    ⟨357, true, ((mkRat (18007) 125000))⟩,
    ⟨68, true, ((mkRat (53011) 500000))⟩,
    ⟨59, false, ((mkRat (321121) 500000))⟩,
    ⟨267, true, ((mkRat (171639) 1000000))⟩,
    ⟨269, true, ((mkRat (11813) 100000))⟩,
    ⟨367, true, ((mkRat (28523) 200000))⟩,
    ⟨12, true, ((mkRat (194013) 500000))⟩,
    ⟨24, true, ((mkRat (500113) 1000000))⟩,
    ⟨26, false, ((mkRat (617521) 1000000))⟩,
    ⟨15, true, ((mkRat (102413) 500000))⟩,
    ⟨45, true, ((mkRat (77313) 250000))⟩,
    ⟨257, true, ((mkRat (130367) 1000000))⟩,
    ⟨259, true, ((mkRat (30577) 250000))⟩,
    ⟨269, true, ((mkRat (23641) 200000))⟩,
    ⟨12, true, ((mkRat (195413) 500000))⟩,
    ⟨24, true, ((mkRat (62567) 125000))⟩,
    ⟨13, true, ((mkRat (62567) 125000))⟩,
    ⟨15, true, ((mkRat (102997) 500000))⟩,
    ⟨45, true, ((mkRat (6187) 20000))⟩,
    ⟨259, true, ((mkRat (122319) 1000000))⟩,
    ⟨357, true, ((mkRat (2256) 15625))⟩,
    ⟨59, false, ((mkRat (64171) 100000))⟩,
    ⟨267, true, ((mkRat (85863) 500000))⟩,
    ⟨269, true, ((mkRat (23661) 200000))⟩,
    ⟨367, true, ((mkRat (142703) 1000000))⟩,
    ⟨12, true, ((mkRat (195997) 500000))⟩,
    ⟨24, true, ((mkRat (250317) 500000))⟩,
    ⟨26, false, ((mkRat (308717) 500000))⟩,
    ⟨15, true, ((mkRat (25783) 125000))⟩,
    ⟨45, true, ((mkRat (309373) 1000000))⟩,
    ⟨257, true, ((mkRat (65199) 500000))⟩,
    ⟨259, true, ((mkRat (7647) 62500))⟩,
    ⟨12, true, ((mkRat (49033) 125000))⟩,
    ⟨24, true, ((mkRat (500657) 1000000))⟩,
    ⟨59, false, ((mkRat (641677) 1000000))⟩,
    ⟨13, true, ((mkRat (500657) 1000000))⟩,
    ⟨15, true, ((mkRat (41271) 200000))⟩,
    ⟨45, true, ((mkRat (154689) 500000))⟩,
    ⟨357, true, ((mkRat (36101) 250000))⟩,
    ⟨267, true, ((mkRat (17173) 100000))⟩,
    ⟨367, true, ((mkRat (142709) 1000000))⟩,
    ⟨12, true, ((mkRat (78471) 200000))⟩,
    ⟨24, true, ((mkRat (250331) 500000))⟩,
    ⟨26, false, ((mkRat (61743) 100000))⟩,
    ⟨15, true, ((mkRat (25797) 125000))⟩,
    ⟨45, true, ((mkRat (309379) 1000000))⟩,
    ⟨12, true, ((mkRat (49047) 125000))⟩,
    ⟨24, true, ((mkRat (500663) 1000000))⟩,
    ⟨13, true, ((mkRat (500663) 1000000))⟩,
    ⟨15, true, ((mkRat (103191) 500000))⟩,
    ⟨16, true, ((mkRat (160951) 1000000))⟩,
    ⟨12, true, ((mkRat (196191) 500000))⟩,
    ⟨15, true, ((mkRat (206383) 1000000))⟩,
    ⟨12, true, ((mkRat (392383) 1000000))⟩]
theorem bittt_node_rpmpmmmppStage0Records_eq : bittt_node_rpmpmmmppStage0Records = bittt_node_rpmpmmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmmppStage0Area0_checked :
    bittt_node_rpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 bittt_node_rpmpmmmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Area1_checked :
    bittt_node_rpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 bittt_node_rpmpmmmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Area2_checked :
    bittt_node_rpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 bittt_node_rpmpmmmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Area3_checked :
    bittt_node_rpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 bittt_node_rpmpmmmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Area4_checked :
    bittt_node_rpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 bittt_node_rpmpmmmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Area5_checked :
    bittt_node_rpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 bittt_node_rpmpmmmppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Area6_checked :
    bittt_node_rpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 bittt_node_rpmpmmmppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Area7_checked :
    bittt_node_rpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 bittt_node_rpmpmmmppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Area8_checked :
    bittt_node_rpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 bittt_node_rpmpmmmppStage0Records (96,2) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Area_checked :
    bittt_node_rpmpmmmppStage0.area.check .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 2)] bittt_node_rpmpmmmppStage0Records_eq (by decide +kernel) bittt_node_rpmpmmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmppStage0Area0_checked, bittt_node_rpmpmmmppStage0Area1_checked, bittt_node_rpmpmmmppStage0Area2_checked, bittt_node_rpmpmmmppStage0Area3_checked, bittt_node_rpmpmmmppStage0Area4_checked, bittt_node_rpmpmmmppStage0Area5_checked, bittt_node_rpmpmmmppStage0Area6_checked, bittt_node_rpmpmmmppStage0Area7_checked, bittt_node_rpmpmmmppStage0Area8_checked]

theorem bittt_node_rpmpmmmppStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 bittt_node_rpmpmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 bittt_node_rpmpmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 bittt_node_rpmpmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmmppStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 bittt_node_rpmpmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Factors4_checked :
    (listSlice bittt_node_rpmpmmmppStage0.coordinate.factors (32,6)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 bittt_node_rpmpmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Factors_checked : bittt_node_rpmpmmmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 bittt_node_rpmpmmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmppStage0Factors0_checked, bittt_node_rpmpmmmppStage0Factors1_checked, bittt_node_rpmpmmmppStage0Factors2_checked, bittt_node_rpmpmmmppStage0Factors3_checked, bittt_node_rpmpmmmppStage0Factors4_checked]

def bittt_node_rpmpmmmppStage0CutData1 : List Cut := (bittt_node_rpmpmmmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmmppStage0CutBox1 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (157341) 200000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (347) 500), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (347) 500), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmmppStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0CutData1 = some bittt_node_rpmpmmmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0CutData2 : List Cut := (bittt_node_rpmpmmmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmmppStage0CutBox2 : Box := [((mkRat (500663) 1000000), 1), ((mkRat (157341) 200000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (314101) 500000), 1), ((mkRat (347) 500), (mkRat (11027) 12500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (347) 500), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmmppStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0CutBox1 bittt_node_rpmpmmmppStage0CutData2 = some bittt_node_rpmpmmmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0CutData3 : List Cut := (bittt_node_rpmpmmmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmmppStage0CutBox3 : Box := [((mkRat (500663) 1000000), 1), ((mkRat (157341) 200000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (206383) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (2751) 10000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (314101) 500000), 1), ((mkRat (347) 500), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (743347) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmmppStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0CutBox2 bittt_node_rpmpmmmppStage0CutData3 = some bittt_node_rpmpmmmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0CutData4 : List Cut := (bittt_node_rpmpmmmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmmppStage0CutBox4 : Box := [((mkRat (500663) 1000000), 1), ((mkRat (157341) 200000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (206383) 1000000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (2751) 10000)), ((mkRat (160951) 1000000), (mkRat (159151) 200000)), ((mkRat (279) 1000), (mkRat (784831) 1000000)), ((mkRat (314101) 500000), 1), ((mkRat (347) 500), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (743347) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (873651) 1000000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmmppStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0CutBox3 bittt_node_rpmpmmmppStage0CutData4 = some bittt_node_rpmpmmmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0CutData5 : List Cut := (bittt_node_rpmpmmmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmmppStage0CutBox5 : Box := [((mkRat (500663) 1000000), 1), ((mkRat (404887) 500000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (206383) 1000000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (2751) 10000)), ((mkRat (160951) 1000000), (mkRat (159151) 200000)), ((mkRat (279) 1000), (mkRat (784831) 1000000)), ((mkRat (314101) 500000), 1), ((mkRat (347) 500), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (743347) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (156453) 200000)), ((mkRat (347) 500), (mkRat (85507) 100000))]
theorem bittt_node_rpmpmmmppStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0CutBox4 bittt_node_rpmpmmmppStage0CutData5 = some bittt_node_rpmpmmmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0CutData6 : List Cut := (bittt_node_rpmpmmmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmmppStage0CutBox6 : Box := [((mkRat (500663) 1000000), 1), ((mkRat (404887) 500000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (222433) 1000000), (mkRat (357279) 500000)), ((mkRat (279) 1000), (mkRat (784831) 1000000)), ((mkRat (314101) 500000), 1), ((mkRat (347) 500), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (743347) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (156453) 200000)), ((mkRat (347) 500), (mkRat (85507) 100000))]
theorem bittt_node_rpmpmmmppStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0CutBox5 bittt_node_rpmpmmmppStage0CutData6 = some bittt_node_rpmpmmmppStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0CutData7 : List Cut := (bittt_node_rpmpmmmppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmmppStage0CutBox7 : Box := [((mkRat (404887) 500000), 1), ((mkRat (404887) 500000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (1913) 6250), (mkRat (357279) 500000)), ((mkRat (279) 1000), (mkRat (784831) 1000000)), ((mkRat (314101) 500000), 1), ((mkRat (347) 500), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (743347) 1000000), 1), ((mkRat (461283) 1000000), (mkRat (156453) 200000)), ((mkRat (347) 500), (mkRat (85507) 100000))]
theorem bittt_node_rpmpmmmppStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0CutBox6 bittt_node_rpmpmmmppStage0CutData7 = some bittt_node_rpmpmmmppStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0CutData8 : List Cut := (bittt_node_rpmpmmmppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmmppStage0CutBox8 : Box := [((mkRat (404887) 500000), (mkRat (15271) 15625)), ((mkRat (404887) 500000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (1913) 6250), (mkRat (357279) 500000)), ((mkRat (279) 1000), (mkRat (784831) 1000000)), ((mkRat (185541) 250000), 1), ((mkRat (347) 500), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (795039) 1000000), 1), ((mkRat (461283) 1000000), (mkRat (156453) 200000)), ((mkRat (347) 500), (mkRat (85507) 100000))]
theorem bittt_node_rpmpmmmppStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0CutBox7 bittt_node_rpmpmmmppStage0CutData8 = some bittt_node_rpmpmmmppStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0CutData9 : List Cut := (bittt_node_rpmpmmmppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmmppStage0CutBox9 : Box := [((mkRat (404887) 500000), (mkRat (185869) 200000)), ((mkRat (811629) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (1913) 6250), (mkRat (357279) 500000)), ((mkRat (279) 1000), (mkRat (95309) 125000)), ((mkRat (185541) 250000), 1), ((mkRat (347) 500), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (108329) 125000), 1), ((mkRat (461283) 1000000), (mkRat (156453) 200000)), ((mkRat (347) 500), (mkRat (169441) 200000))]
theorem bittt_node_rpmpmmmppStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0CutBox8 bittt_node_rpmpmmmppStage0CutData9 = some bittt_node_rpmpmmmppStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0CutData10 : List Cut := (bittt_node_rpmpmmmppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmmppStage0CutBox10 : Box := [((mkRat (404887) 500000), (mkRat (185869) 200000)), ((mkRat (811629) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (342451) 1000000), (mkRat (132609) 200000)), ((mkRat (279) 1000), (mkRat (657503) 1000000)), ((mkRat (185541) 250000), 1), ((mkRat (347) 500), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (108329) 125000), 1), ((mkRat (462803) 1000000), (mkRat (390709) 500000)), ((mkRat (347) 500), (mkRat (169441) 200000))]
theorem bittt_node_rpmpmmmppStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0CutBox9 bittt_node_rpmpmmmppStage0CutData10 = some bittt_node_rpmpmmmppStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0CutData11 : List Cut := (bittt_node_rpmpmmmppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmmppStage0CutBox11 : Box := [((mkRat (811629) 1000000), (mkRat (185869) 200000)), ((mkRat (811629) 1000000), (mkRat (185869) 200000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (342451) 1000000), (mkRat (132609) 200000)), ((mkRat (279) 1000), (mkRat (657503) 1000000)), ((mkRat (185617) 250000), 1), ((mkRat (347) 500), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (108329) 125000), 1), ((mkRat (468527) 1000000), (mkRat (390709) 500000)), ((mkRat (347) 500), (mkRat (169441) 200000))]
theorem bittt_node_rpmpmmmppStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0CutBox10 bittt_node_rpmpmmmppStage0CutData11 = some bittt_node_rpmpmmmppStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0CutData12 : List Cut := (bittt_node_rpmpmmmppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmmppStage0CutBox12 : Box := [((mkRat (811629) 1000000), (mkRat (185869) 200000)), ((mkRat (811629) 1000000), (mkRat (185869) 200000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (10007) 100000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (342451) 1000000), (mkRat (132609) 200000)), ((mkRat (279) 1000), (mkRat (657503) 1000000)), ((mkRat (185617) 250000), 1), ((mkRat (373381) 500000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (108329) 125000), 1), ((mkRat (468527) 1000000), (mkRat (390709) 500000)), ((mkRat (347) 500), (mkRat (169441) 200000))]
theorem bittt_node_rpmpmmmppStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0CutBox11 bittt_node_rpmpmmmppStage0CutData12 = some bittt_node_rpmpmmmppStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0CutData13 : List Cut := (bittt_node_rpmpmmmppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmmppStage0CutBox13 : Box := [((mkRat (811629) 1000000), (mkRat (898541) 1000000)), ((mkRat (811629) 1000000), (mkRat (185869) 200000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (10007) 100000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (91207) 125000)), ((mkRat (10007) 100000), (mkRat (108211) 500000)), ((mkRat (342451) 1000000), (mkRat (132609) 200000)), ((mkRat (300211) 1000000), (mkRat (657503) 1000000)), ((mkRat (185617) 250000), 1), ((mkRat (373381) 500000), (mkRat (174813) 200000)), ((mkRat (261463) 500000), (mkRat (167709) 200000)), ((mkRat (108329) 125000), 1), ((mkRat (468527) 1000000), (mkRat (390709) 500000)), ((mkRat (347) 500), (mkRat (169441) 200000))]
theorem bittt_node_rpmpmmmppStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0CutBox12 bittt_node_rpmpmmmppStage0CutData13 = some bittt_node_rpmpmmmppStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0CutData14 : List Cut := (bittt_node_rpmpmmmppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmmppStage0CutBox14 : Box := [((mkRat (811629) 1000000), (mkRat (898541) 1000000)), ((mkRat (204791) 250000), (mkRat (185869) 200000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (10007) 100000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (91207) 125000)), ((mkRat (10007) 100000), (mkRat (108211) 500000)), ((mkRat (342451) 1000000), (mkRat (132609) 200000)), ((mkRat (300211) 1000000), (mkRat (657503) 1000000)), ((mkRat (195457) 250000), 1), ((mkRat (373381) 500000), (mkRat (174813) 200000)), ((mkRat (261463) 500000), (mkRat (167709) 200000)), ((mkRat (174877) 200000), 1), ((mkRat (468527) 1000000), (mkRat (390709) 500000)), ((mkRat (373381) 500000), (mkRat (422549) 500000))]
theorem bittt_node_rpmpmmmppStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0CutBox13 bittt_node_rpmpmmmppStage0CutData14 = some bittt_node_rpmpmmmppStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0CutData15 : List Cut := (bittt_node_rpmpmmmppStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmmppStage0CutBox15 : Box := [((mkRat (811629) 1000000), (mkRat (898541) 1000000)), ((mkRat (204791) 250000), (mkRat (185869) 200000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (10007) 100000), (mkRat (248261) 1000000)), ((mkRat (47977) 100000), (mkRat (91207) 125000)), ((mkRat (10007) 100000), (mkRat (20063) 100000)), ((mkRat (37493) 100000), (mkRat (630581) 1000000)), ((mkRat (300211) 1000000), (mkRat (657503) 1000000)), ((mkRat (195457) 250000), 1), ((mkRat (373381) 500000), (mkRat (174813) 200000)), ((mkRat (261463) 500000), (mkRat (167709) 200000)), ((mkRat (174877) 200000), 1), ((mkRat (468527) 1000000), (mkRat (30563) 40000)), ((mkRat (373381) 500000), (mkRat (422549) 500000))]
theorem bittt_node_rpmpmmmppStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0CutBox14 bittt_node_rpmpmmmppStage0CutData15 = some bittt_node_rpmpmmmppStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0CutData16 : List Cut := (bittt_node_rpmpmmmppStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmmppStage0CutBox16 : Box := [((mkRat (204791) 250000), (mkRat (898541) 1000000)), ((mkRat (204791) 250000), (mkRat (898541) 1000000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (10007) 100000), (mkRat (248261) 1000000)), ((mkRat (47977) 100000), (mkRat (719631) 1000000)), ((mkRat (10007) 100000), (mkRat (20063) 100000)), ((mkRat (37493) 100000), (mkRat (630581) 1000000)), ((mkRat (300211) 1000000), (mkRat (586023) 1000000)), ((mkRat (195457) 250000), 1), ((mkRat (373381) 500000), (mkRat (174813) 200000)), ((mkRat (261463) 500000), (mkRat (167709) 200000)), ((mkRat (174877) 200000), 1), ((mkRat (9509) 20000), (mkRat (30563) 40000)), ((mkRat (373381) 500000), (mkRat (422549) 500000))]
theorem bittt_node_rpmpmmmppStage0Cut16_checked : fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0CutBox15 bittt_node_rpmpmmmppStage0CutData16 = some bittt_node_rpmpmmmppStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmmppStage0CutData17 : List Cut := (bittt_node_rpmpmmmppStage0.coordinate.updates.drop 80).take 3
def bittt_node_rpmpmmmppStage0CutBox17 : Box := [((mkRat (204791) 250000), (mkRat (898541) 1000000)), ((mkRat (204791) 250000), (mkRat (898541) 1000000)), ((mkRat (300211) 1000000), (mkRat (397727) 1000000)), ((mkRat (10007) 100000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (719631) 1000000)), ((mkRat (10007) 100000), (mkRat (20063) 100000)), ((mkRat (37493) 100000), (mkRat (630581) 1000000)), ((mkRat (300211) 1000000), (mkRat (586023) 1000000)), ((mkRat (195457) 250000), 1), ((mkRat (373381) 500000), (mkRat (174813) 200000)), ((mkRat (261463) 500000), (mkRat (167709) 200000)), ((mkRat (174877) 200000), 1), ((mkRat (481073) 1000000), (mkRat (30563) 40000)), ((mkRat (373381) 500000), (mkRat (422549) 500000))]
theorem bittt_node_rpmpmmmppStage0Cut17_checked : fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0CutBox16 bittt_node_rpmpmmmppStage0CutData17 = some bittt_node_rpmpmmmppStage0CutBox17 := by
  decide +kernel

theorem bittt_node_rpmpmmmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0.coordinate.updates = some bittt_node_rpmpmmmppStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmmppStage0CutData1 ++ (bittt_node_rpmpmmmppStage0CutData2 ++ (bittt_node_rpmpmmmppStage0CutData3 ++ (bittt_node_rpmpmmmppStage0CutData4 ++ (bittt_node_rpmpmmmppStage0CutData5 ++ (bittt_node_rpmpmmmppStage0CutData6 ++ (bittt_node_rpmpmmmppStage0CutData7 ++ (bittt_node_rpmpmmmppStage0CutData8 ++ (bittt_node_rpmpmmmppStage0CutData9 ++ (bittt_node_rpmpmmmppStage0CutData10 ++ (bittt_node_rpmpmmmppStage0CutData11 ++ (bittt_node_rpmpmmmppStage0CutData12 ++ (bittt_node_rpmpmmmppStage0CutData13 ++ (bittt_node_rpmpmmmppStage0CutData14 ++ (bittt_node_rpmpmmmppStage0CutData15 ++ (bittt_node_rpmpmmmppStage0CutData16 ++ (bittt_node_rpmpmmmppStage0CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmmppStage0CutBox17 = bittt_node_rpmpmmmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0Input updates = some bittt_node_rpmpmmmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmmppStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmmppStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmmppStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmmppStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmmppStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmmppStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmmppStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmmppStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmmppStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmmppStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmmppStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmmppStage0Cut16_checked (bittt_node_rpmpmmmppStage0Cut17_checked))))))))))))))))))

theorem bittt_node_rpmpmmmppStage0Coordinate_checked :
    bittt_node_rpmpmmmppStage0.coordinate.check .bittt bittt_node_rpmpmmmppStage0Input bittt_node_rpmpmmmppStage0Facts5 bittt_node_rpmpmmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmmppStage0Factors_checked bittt_node_rpmpmmmppStage0Cuts_checked

theorem bittt_node_rpmpmmmppStage0_checked : bittt_node_rpmpmmmppStage0.check .bittt bittt_node_rpmpmmmppStage0Input (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmmppStage0Signs_checked bittt_node_rpmpmmmppStage0Area_checked (bittt_node_rpmpmmmppStage0Records_eq ▸ bittt_node_rpmpmmmppStage0Coordinate_checked)

def bittt_node_rpmpmmmppEndInput : Box := [((mkRat (204791) 250000), (mkRat (898541) 1000000)), ((mkRat (204791) 250000), (mkRat (898541) 1000000)), ((mkRat (300211) 1000000), (mkRat (397727) 1000000)), ((mkRat (10007) 100000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (719631) 1000000)), ((mkRat (10007) 100000), (mkRat (20063) 100000)), ((mkRat (37493) 100000), (mkRat (630581) 1000000)), ((mkRat (300211) 1000000), (mkRat (586023) 1000000)), ((mkRat (195457) 250000), 1), ((mkRat (373381) 500000), (mkRat (174813) 200000)), ((mkRat (261463) 500000), (mkRat (167709) 200000)), ((mkRat (174877) 200000), 1), ((mkRat (481073) 1000000), (mkRat (30563) 40000)), ((mkRat (373381) 500000), (mkRat (422549) 500000))]

def bittt_node_rpmpmmmppEndFacts0 : List SFact := (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpmmmppEndSignData1 : List SignStep := (bittt_node_rpmpmmmppEnd.signs.drop 0).take 8
def bittt_node_rpmpmmmppEndFacts1 : List SFact := bittt_node_rpmpmmmppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmppEndFacts0
theorem bittt_node_rpmpmmmppEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts0 bittt_node_rpmpmmmppEndSignData1 = some bittt_node_rpmpmmmppEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmmppEndSignData2 : List SignStep := (bittt_node_rpmpmmmppEnd.signs.drop 8).take 8
def bittt_node_rpmpmmmppEndFacts2 : List SFact := bittt_node_rpmpmmmppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmppEndFacts1
theorem bittt_node_rpmpmmmppEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts1 bittt_node_rpmpmmmppEndSignData2 = some bittt_node_rpmpmmmppEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmmppEndSignData3 : List SignStep := (bittt_node_rpmpmmmppEnd.signs.drop 16).take 8
def bittt_node_rpmpmmmppEndFacts3 : List SFact := bittt_node_rpmpmmmppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmppEndFacts2
theorem bittt_node_rpmpmmmppEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts2 bittt_node_rpmpmmmppEndSignData3 = some bittt_node_rpmpmmmppEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmmppEndSignData4 : List SignStep := (bittt_node_rpmpmmmppEnd.signs.drop 24).take 8
def bittt_node_rpmpmmmppEndFacts4 : List SFact := bittt_node_rpmpmmmppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmppEndFacts3
theorem bittt_node_rpmpmmmppEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts3 bittt_node_rpmpmmmppEndSignData4 = some bittt_node_rpmpmmmppEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmmppEndSignData5 : List SignStep := (bittt_node_rpmpmmmppEnd.signs.drop 32).take 8
def bittt_node_rpmpmmmppEndFacts5 : List SFact := bittt_node_rpmpmmmppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmppEndFacts4
theorem bittt_node_rpmpmmmppEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts4 bittt_node_rpmpmmmppEndSignData5 = some bittt_node_rpmpmmmppEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmmppEndSignData6 : List SignStep := (bittt_node_rpmpmmmppEnd.signs.drop 40).take 8
def bittt_node_rpmpmmmppEndFacts6 : List SFact := bittt_node_rpmpmmmppEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmppEndFacts5
theorem bittt_node_rpmpmmmppEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts5 bittt_node_rpmpmmmppEndSignData6 = some bittt_node_rpmpmmmppEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmmppEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts0 bittt_node_rpmpmmmppEnd.signs = some bittt_node_rpmpmmmppEndFacts6 := by
  let chunks := bittt_node_rpmpmmmppEndSignData1 ++ (bittt_node_rpmpmmmppEndSignData2 ++ (bittt_node_rpmpmmmppEndSignData3 ++ (bittt_node_rpmpmmmppEndSignData4 ++ (bittt_node_rpmpmmmppEndSignData5 ++ (bittt_node_rpmpmmmppEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts0 steps = some bittt_node_rpmpmmmppEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmmppEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmmppEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmmppEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmmppEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmmppEndSigns5_checked (bittt_node_rpmpmmmppEndSigns6_checked))))))

theorem bittt_node_rpmpmmmppEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmmppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmmppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmmppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmmppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppEndSeeds4_checked :
    (listSlice bittt_node_rpmpmmmppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppEndSeeds5_checked :
    (listSlice bittt_node_rpmpmmmppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppEndSeeds6_checked :
    (listSlice bittt_node_rpmpmmmppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppEndSeeds7_checked :
    (listSlice bittt_node_rpmpmmmppEnd.area.seeds (56,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppEndSeeds_checked : bittt_node_rpmpmmmppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmppEndSeeds0_checked, bittt_node_rpmpmmmppEndSeeds1_checked, bittt_node_rpmpmmmppEndSeeds2_checked, bittt_node_rpmpmmmppEndSeeds3_checked, bittt_node_rpmpmmmppEndSeeds4_checked, bittt_node_rpmpmmmppEndSeeds5_checked, bittt_node_rpmpmmmppEndSeeds6_checked, bittt_node_rpmpmmmppEndSeeds7_checked]

def bittt_node_rpmpmmmppEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (41939353681) 62500000000))⟩,
    ⟨13, true, ((mkRat (204791) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (204791) 250000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨28, true, ((mkRat (35813235707) 50000000000))⟩,
    ⟨29, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (227580526737) 250000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (69807) 200000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (17714749699) 40000000000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (352863452427) 1000000000000))⟩,
    ⟨124, true, ((mkRat (86514279073) 500000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (7578772849) 50000000000))⟩,
    ⟨145, true, ((mkRat (592584691) 5000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (347) 500))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨23, false, ((mkRat (357374016307) 1000000000000))⟩,
    ⟨26, false, ((mkRat (526565692443) 1000000000000))⟩,
    ⟨27, false, ((mkRat (157076647833) 200000000000))⟩,
    ⟨28, false, ((mkRat (898541) 1000000))⟩,
    ⟨34, false, ((mkRat (96995788523) 100000000000))⟩,
    ⟨38, false, ((mkRat (421505931307) 500000000000))⟩,
    ⟨47, false, ((mkRat (46263576333) 50000000000))⟩,
    ⟨127, false, ((mkRat (54905696371) 62500000000))⟩,
    ⟨129, false, ((mkRat (324602747797) 500000000000))⟩,
    ⟨134, false, ((mkRat (74461861657) 250000000000))⟩,
    ⟨147, false, ((mkRat (24645114169) 125000000000))⟩,
    ⟨158, false, ((mkRat (185641726581) 250000000000))⟩,
    ⟨189, false, ((mkRat (10239790349) 50000000000))⟩,
    ⟨358, false, ((mkRat (57441662363) 125000000000))⟩,
    ⟨457, false, ((mkRat (3810282427) 5000000000))⟩,
    ⟨489, false, ((mkRat (3740198641) 20000000000))⟩,
    ⟨789, false, ((mkRat (65706017813) 500000000000))⟩,
    ⟨89, false, ((mkRat (38393) 125000))⟩,
    ⟨359, false, ((mkRat (136767) 500000))⟩,
    ⟨45, true, ((mkRat (225033) 500000))⟩,
    ⟨59, true, ((mkRat (295849) 1000000))⟩,
    ⟨69, true, ((mkRat (7201) 62500))⟩,
    ⟨147, true, ((mkRat (318) 3125))⟩,
    ⟨258, true, ((mkRat (142929) 1000000))⟩,
    ⟨138, true, ((mkRat (86019) 250000))⟩,
    ⟨48, true, ((mkRat (185677) 500000))⟩,
    ⟨145, true, ((mkRat (29813) 250000))⟩,
    ⟨458, true, ((mkRat (383607) 1000000))⟩,
    ⟨158, true, ((mkRat (24563) 62500))⟩,
    ⟨358, true, ((mkRat (334717) 1000000))⟩,
    ⟨489, true, ((mkRat (134097) 1000000))⟩,
    ⟨89, true, ((mkRat (251159) 1000000))⟩,
    ⟨59, false, ((mkRat (14391) 31250))⟩,
    ⟨479, true, ((mkRat (103127) 1000000))⟩,
    ⟨459, false, ((mkRat (457039) 1000000))⟩,
    ⟨469, true, ((mkRat (83941) 500000))⟩,
    ⟨26, true, ((mkRat (68413) 200000))⟩,
    ⟨78, true, ((mkRat (32733) 100000))⟩,
    ⟨268, true, ((mkRat (226633) 1000000))⟩,
    ⟨128, true, ((mkRat (56489) 125000))⟩,
    ⟨56, true, ((mkRat (38753) 250000))⟩,
    ⟨68, true, ((mkRat (59121) 200000))⟩,
    ⟨26, false, ((mkRat (376303) 1000000))⟩,
    ⟨68, false, ((mkRat (329843) 1000000))⟩,
    ⟨58, true, ((mkRat (543617) 1000000))⟩,
    ⟨58, false, ((mkRat (267963) 500000))⟩]
theorem bittt_node_rpmpmmmppEndRecords_eq : bittt_node_rpmpmmmppEndRecords = bittt_node_rpmpmmmppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmmppEndArea0_checked :
    bittt_node_rpmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts6 bittt_node_rpmpmmmppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppEndArea1_checked :
    bittt_node_rpmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts6 bittt_node_rpmpmmmppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppEndArea2_checked :
    bittt_node_rpmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts6 bittt_node_rpmpmmmppEndRecords (24,5) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmppEndArea_checked :
    bittt_node_rpmpmmmppEnd.area.check .bittt bittt_node_rpmpmmmppEndInput bittt_node_rpmpmmmppEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmmppEndRecords [(0, 12), (12, 12), (24, 5)] bittt_node_rpmpmmmppEndRecords_eq (by decide +kernel) bittt_node_rpmpmmmppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmppEndArea0_checked, bittt_node_rpmpmmmppEndArea1_checked, bittt_node_rpmpmmmppEndArea2_checked]

theorem bittt_node_rpmpmmmppEnd_checked : bittt_node_rpmpmmmppEnd.check .bittt bittt_node_rpmpmmmppEndInput (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmpmmmppEndSigns_checked bittt_node_rpmpmmmppEndArea_checked
  rw [← bittt_node_rpmpmmmppEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmmpp : Branch :=
  .refine bittt_node_rpmpmmmppStage0 (.area bittt_node_rpmpmmmppEnd)

theorem bittt_node_rpmpmmmpp_checked : bittt_node_rpmpmmmpp.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))] (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  change bittt_node_rpmpmmmppStage0.check .bittt bittt_node_rpmpmmmppStage0Input (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) && (bittt_node_rpmpmmmppEnd.check .bittt bittt_node_rpmpmmmppEndInput (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmpmmmppStage0_checked, bittt_node_rpmpmmmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
