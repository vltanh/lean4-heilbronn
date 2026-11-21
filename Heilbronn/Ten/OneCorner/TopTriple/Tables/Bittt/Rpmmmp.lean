module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (16795979453) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3360340687) 45350000000)),
    .support ⟨(0, 1, 5), [], 3, ((1, 3, 5), false)⟩ 2 3 true,
    .support ⟨(0, 2, 6), [], 4, ((2, 4, 6), true)⟩ 8 4 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 5), [], 3, ((3, 4, 5), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 4, 5), [], 0, ((0, 4, 5), false)⟩ 0 2 true,
    .support ⟨(3, 4, 6), [], 0, ((0, 3, 6), true)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 0, ((0, 5, 7), true)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 7), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 0, ((0, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨0, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨5, 0, 4, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 4) false [6], ((mkRat (279) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (22557383) 28343750)))], #[⟨.relation (.fan (0, 1, 4) 6), [27, 11, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 3) 5), [28, 14, 7], ⟨areaIndex (0, 2, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [3, 1, 6, 0, 26], ⟨areaIndex (0, 2, 4), true, ((mkRat (155829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [3, 1, 6, 0, 29], ⟨areaIndex (0, 1, 3), true, ((mkRat (155829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [4, 37, 7, 0, 28], ⟨areaIndex (0, 1, 5), true, ((mkRat (136501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [6, 2, 8, 37, 27], ⟨areaIndex (0, 3, 6), true, ((mkRat (2657) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [36, 7, 4, 6, 28], ⟨areaIndex (0, 4, 5), true, ((mkRat (2657) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [4, 39, 5, 7, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (3147) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 6, 17, 3, 31], ⟨areaIndex (2, 3, 4), true, ((mkRat (23573) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [18, 1, 12, 6, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (94293) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [18, 1, 12, 6, 33], ⟨areaIndex (0, 4, 8), true, ((mkRat (9787) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 4⟩), [10, 8, 11, 5, 34], ⟨areaIndex (2, 4, 6), true, ((mkRat (79927) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [43, 4, 6, 9, 1, 14, 26], ⟨areaIndex (2, 4, 5), true, ((mkRat (7589) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 4, 38], ⟨areaIndex (0, 1, 2), true, ((mkRat (322501) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [46, 4, 40], ⟨areaIndex (0, 2, 4), true, ((mkRat (120031) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [16, 4, 41], ⟨areaIndex (0, 2, 6), true, ((mkRat (7797) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [45, 10, 11], ⟨areaIndex (1, 2, 4), true, ((mkRat (172927) 500000))⟩⟩,
    ⟨.relation (.contact 0), [48], ⟨areaIndex (0, 1, 3), true, ((mkRat (120031) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 3, false⟩, [27, 11, 8, 2, 51, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (304633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 3, true⟩, [27, 11, 8, 2, 26, 30], ⟨areaIndex (0, 3, 6), false, ((mkRat (766901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [27, 11, 8, 2, 48, 50], ⟨areaIndex (2, 4, 6), true, ((mkRat (47721) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [27, 11, 8, 2, 6, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (118629) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [28, 14, 7, 4, 47, 51], ⟨areaIndex (0, 1, 5), true, ((mkRat (185487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [28, 14, 7, 4, 48, 6], ⟨areaIndex (0, 4, 5), true, ((mkRat (304633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [28, 14, 7, 4, 49, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (35619) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 4, 56], ⟨areaIndex (0, 1, 2), true, ((mkRat (371487) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [46, 4, 57], ⟨areaIndex (0, 2, 4), true, ((mkRat (519057) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [16, 4, 58], ⟨areaIndex (0, 2, 6), true, ((mkRat (82119) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [54, 10, 11], ⟨areaIndex (1, 2, 4), true, ((mkRat (94221) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [4, 51, 7, 59, 28], ⟨areaIndex (0, 1, 5), true, ((mkRat (24601) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [60, 7, 4, 6, 28], ⟨areaIndex (0, 4, 5), true, ((mkRat (31363) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [4, 52, 61, 7, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (18289) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [62, 8, 11, 60, 27], ⟨areaIndex (2, 4, 6), true, ((mkRat (207053) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [6, 16, 55, 4, 8, 14, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (70839) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 4, 63], ⟨areaIndex (0, 1, 2), true, ((mkRat (47851) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [67, 4, 64], ⟨areaIndex (0, 2, 4), true, ((mkRat (137077) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [16, 4, 65], ⟨areaIndex (0, 2, 6), true, ((mkRat (41539) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [66, 10, 11], ⟨areaIndex (1, 2, 4), true, ((mkRat (393053) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [69], ⟨areaIndex (0, 1, 3), true, ((mkRat (137077) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 3, false⟩, [27, 11, 8, 2, 72, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (32039) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [27, 11, 8, 2, 69, 71], ⟨areaIndex (2, 4, 6), true, ((mkRat (217549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [28, 14, 7, 4, 68, 72], ⟨areaIndex (0, 1, 5), true, ((mkRat (215181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [28, 14, 7, 4, 69, 6], ⟨areaIndex (0, 4, 5), true, ((mkRat (32039) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [28, 14, 7, 4, 70, 73], ⟨areaIndex (0, 5, 6), true, ((mkRat (3771) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 4, 75], ⟨areaIndex (0, 1, 2), true, ((mkRat (401181) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [67, 4, 76], ⟨areaIndex (0, 2, 4), true, ((mkRat (138767) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [16, 4, 77], ⟨areaIndex (0, 2, 6), true, ((mkRat (8421) 25000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [74, 10, 11], ⟨areaIndex (1, 2, 4), true, ((mkRat (403549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [4, 72, 7, 78, 28], ⟨areaIndex (0, 1, 5), true, ((mkRat (54857) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [79, 7, 4, 6, 28], ⟨areaIndex (0, 4, 5), true, ((mkRat (10061) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [4, 73, 80, 7, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (75943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [81, 8, 11, 79, 27], ⟨areaIndex (2, 4, 6), true, ((mkRat (221537) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 4, 82], ⟨areaIndex (0, 1, 2), true, ((mkRat (101357) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [67, 4, 83], ⟨areaIndex (0, 2, 4), true, ((mkRat (55663) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [16, 4, 84], ⟨areaIndex (0, 2, 6), true, ((mkRat (168943) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [85, 10, 11], ⟨areaIndex (1, 2, 4), true, ((mkRat (407537) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [87], ⟨areaIndex (0, 1, 3), true, ((mkRat (55663) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 3, false⟩, [27, 11, 8, 2, 90, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (322313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [27, 11, 8, 2, 87, 89], ⟨areaIndex (2, 4, 6), true, ((mkRat (11141) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [28, 14, 7, 4, 86, 90], ⟨areaIndex (0, 1, 5), true, ((mkRat (55583) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [28, 14, 7, 4, 87, 6], ⟨areaIndex (0, 4, 5), true, ((mkRat (322313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [28, 14, 7, 4, 88, 91], ⟨areaIndex (0, 5, 6), true, ((mkRat (38143) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 4, 93], ⟨areaIndex (0, 1, 2), true, ((mkRat (102083) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [67, 4, 94], ⟨areaIndex (0, 2, 4), true, ((mkRat (556991) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [16, 4, 95], ⟨areaIndex (0, 2, 6), true, ((mkRat (84643) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [92, 10, 11], ⟨areaIndex (1, 2, 4), true, ((mkRat (20441) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [4, 90, 7, 96, 28], ⟨areaIndex (0, 1, 5), true, ((mkRat (223003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [97, 7, 4, 6, 28], ⟨areaIndex (0, 4, 5), true, ((mkRat (322397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [4, 91, 98, 7, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (152731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [99, 8, 11, 97, 27], ⟨areaIndex (2, 4, 6), true, ((mkRat (279) 1250))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 4, 100], ⟨areaIndex (0, 1, 2), true, ((mkRat (409003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [67, 4, 101], ⟨areaIndex (0, 2, 4), true, ((mkRat (22283) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [16, 4, 102], ⟨areaIndex (0, 2, 6), true, ((mkRat (338731) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [103, 10, 11], ⟨areaIndex (1, 2, 4), true, ((mkRat (1023) 2500))⟩⟩,
    ⟨.relation (.contact 0), [105], ⟨areaIndex (0, 1, 3), true, ((mkRat (22283) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 3, false⟩, [27, 11, 8, 2, 108, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (20151) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [27, 11, 8, 2, 105, 107], ⟨areaIndex (2, 4, 6), true, ((mkRat (223307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [28, 14, 7, 4, 104, 108], ⟨areaIndex (0, 1, 5), true, ((mkRat (223261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [28, 14, 7, 4, 105, 6], ⟨areaIndex (0, 4, 5), true, ((mkRat (20151) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [28, 14, 7, 4, 106, 109], ⟨areaIndex (0, 5, 6), true, ((mkRat (152791) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 4, 111], ⟨areaIndex (0, 1, 2), true, ((mkRat (409261) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [67, 4, 112], ⟨areaIndex (0, 2, 4), true, ((mkRat (278547) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [16, 4, 113], ⟨areaIndex (0, 2, 6), true, ((mkRat (338791) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [110, 10, 11], ⟨areaIndex (1, 2, 4), true, ((mkRat (409307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [4, 108, 7, 114, 28], ⟨areaIndex (0, 1, 5), true, ((mkRat (223321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [115, 7, 4, 6, 28], ⟨areaIndex (0, 4, 5), true, ((mkRat (322421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [4, 109, 116, 7, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (30561) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [117, 8, 11, 115, 27], ⟨areaIndex (2, 4, 6), true, ((mkRat (27917) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 4, 118], ⟨areaIndex (0, 1, 2), true, ((mkRat (409321) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [67, 4, 119], ⟨areaIndex (0, 2, 4), true, ((mkRat (557099) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [16, 4, 120], ⟨areaIndex (0, 2, 6), true, ((mkRat (67761) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [121, 10, 11], ⟨areaIndex (1, 2, 4), true, ((mkRat (51167) 125000))⟩⟩,
    ⟨.relation (.contact 0), [123], ⟨areaIndex (0, 1, 3), true, ((mkRat (557099) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [125], ⟨areaIndex (2, 3, 4), false, ((mkRat (73833) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 3, false⟩, [27, 11, 8, 2, 126, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (161211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [27, 11, 8, 2, 123, 125], ⟨areaIndex (2, 4, 6), true, ((mkRat (13959) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [28, 14, 7, 4, 122, 126], ⟨areaIndex (0, 1, 5), true, ((mkRat (11167) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [28, 14, 7, 4, 123, 6], ⟨areaIndex (0, 4, 5), true, ((mkRat (161211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [28, 14, 7, 4, 124, 128], ⟨areaIndex (0, 5, 6), true, ((mkRat (15281) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 4, 130], ⟨areaIndex (0, 1, 2), true, ((mkRat (20467) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [67, 4, 131], ⟨areaIndex (0, 2, 4), true, ((mkRat (5571) 10000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [16, 4, 132], ⟨areaIndex (0, 2, 6), true, ((mkRat (33881) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [129, 10, 11], ⟨areaIndex (1, 2, 4), true, ((mkRat (6396) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [4, 126, 7, 133, 28], ⟨areaIndex (0, 1, 5), true, ((mkRat (44669) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [4, 128, 135, 7, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (152811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 6, 17, 3, 127], ⟨areaIndex (0, 3, 7), true, ((mkRat (263737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [136, 8, 11, 134, 27], ⟨areaIndex (2, 4, 6), true, ((mkRat (111673) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [42, 44, 18, 134, 30], ⟨areaIndex (2, 4, 8), true, ((mkRat (97011) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 4, 137], ⟨areaIndex (0, 1, 2), true, ((mkRat (81869) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [16, 4, 138], ⟨areaIndex (0, 2, 6), true, ((mkRat (338811) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [140, 10, 11], ⟨areaIndex (1, 2, 4), true, ((mkRat (204673) 500000))⟩⟩,
    ⟨.relation (.contact 0), [134], ⟨areaIndex (0, 1, 3), true, ((mkRat (5571) 10000))⟩⟩,
    ⟨.relation (.anchorQuad true), [144], ⟨areaIndex (2, 3, 4), false, ((mkRat (295327) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [28, 14, 7, 4, 142, 145], ⟨areaIndex (0, 1, 5), true, ((mkRat (111673) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 4, 147], ⟨areaIndex (0, 1, 2), true, ((mkRat (204673) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [17, 145, 43, 139, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (206957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 6, 17, 3, 146], ⟨areaIndex (0, 3, 7), true, ((mkRat (131871) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 7, false⟩, [27, 11, 8, 2, 150, 149, 17], ⟨areaIndex (3, 6, 7), true, ((mkRat (236729) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-279) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 148 (0, 1, 2) false, [((mkRat (-204673) 500000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 150 (0, 3, 7) true, [((mkRat (-131871) 500000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 145 (0, 1, 3) false, [((mkRat (-5571) 10000), []), (1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 141 (2, 4, 8) false, [((mkRat (-97011) 500000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 144 (1, 2, 4) true, [((mkRat (-204673) 500000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 20 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 17 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 18 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 23 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 12 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 147 (0, 1, 5) false, [((mkRat (-111673) 500000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 9 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 35 (0, 2, 5) true, [((mkRat (108211) 500000), []), (-1, [1, 5])]⟩,
    ⟨.endpoint 14 (2, 3, 5) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 143 (0, 2, 6) true, [((mkRat (-338811) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 151 (3, 6, 7) false, [((mkRat (-236729) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 2 (0, 1, 6) false, [((mkRat (-93) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 34 (0, 1, 6) false, [((mkRat (108211) 500000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 21 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 25 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 19 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 24 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 22 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 7 (0, 3, 5) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 8 (0, 4, 6) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 53 (0, 3, 6) true, [((mkRat (766901) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 13 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (693303) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (279) 1000))⟩,
    ⟨1, 0, true, ((mkRat (204673) 500000))⟩,
    ⟨2, 9, true, ((mkRat (216037) 500000))⟩,
    ⟨3, 0, true, ((mkRat (5571) 10000))⟩,
    ⟨4, 0, true, ((mkRat (693303) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (279) 1000))⟩,
    ⟨5, 10, true, ((mkRat (236511) 500000))⟩,
    ⟨6, 0, false, ((mkRat (247103) 250000))⟩,
    ⟨7, 9, true, ((mkRat (455477) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (845813) 1000000))⟩,
    ⟨8, 8, true, ((mkRat (391901) 500000))⟩,
    ⟨8, 9, true, ((mkRat (332981) 500000))⟩,
    ⟨9, 10, true, ((mkRat (332981) 500000))⟩,
    ⟨9, 11, true, ((mkRat (820149) 1000000))⟩,
    ⟨10, 9, false, ((mkRat (33437) 40000))⟩,
    ⟨11, 0, false, ((mkRat (476743) 500000))⟩,
    ⟨12, 4, true, ((mkRat (234241) 1000000))⟩,
    ⟨13, 4, false, ((mkRat (804927) 1000000))⟩,
    ⟨13, 5, false, ((mkRat (637141) 1000000))⟩,
    ⟨14, 5, false, ((mkRat (312161) 1000000))⟩,
    ⟨15, 4, false, ((mkRat (768899) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (338811) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (71867) 125000))⟩,
    ⟨18, 6, true, ((mkRat (1524) 15625))⟩,
    ⟨19, 6, false, ((mkRat (312161) 1000000))⟩,
    ⟨20, 12, false, ((mkRat (420709) 500000))⟩,
    ⟨21, 13, false, ((mkRat (33437) 40000))⟩,
    ⟨22, 12, true, ((mkRat (286031) 500000))⟩,
    ⟨22, 13, true, ((mkRat (566569) 1000000))⟩,
    ⟨23, 13, false, ((mkRat (402161) 500000))⟩,
    ⟨24, 12, false, ((mkRat (202379) 250000))⟩,
    ⟨25, 4, true, ((mkRat (231101) 500000))⟩,
    ⟨25, 5, false, ((mkRat (108211) 500000))⟩,
    ⟨26, 6, false, ((mkRat (67999) 250000))⟩,
    ⟨26, 7, true, ((mkRat (236737) 500000))⟩,
    ⟨27, 7, false, ((mkRat (438179) 500000))⟩,
    ⟨28, 7, true, ((mkRat (8457) 15625))⟩,
    ⟨29, 1, false, ((mkRat (476743) 500000))⟩],
    [((mkRat (693303) 1000000), (mkRat (476743) 500000)), ((mkRat (693303) 1000000), (mkRat (476743) 500000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (1524) 15625), (mkRat (67999) 250000)), ((mkRat (8457) 15625), (mkRat (438179) 500000)), ((mkRat (391901) 500000), 1), ((mkRat (332981) 500000), (mkRat (33437) 40000)), ((mkRat (332981) 500000), (mkRat (845813) 1000000)), ((mkRat (820149) 1000000), 1), ((mkRat (286031) 500000), (mkRat (202379) 250000)), ((mkRat (566569) 1000000), (mkRat (402161) 500000))]⟩⟩

def bittt_node_rpmmmpEnd : CoordinateLeaf := ⟨bittt_node_rpmmmpStage0, 30⟩

def bittt_node_rpmmmpStage0Input : Box := [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]

def bittt_node_rpmmmpStage0Facts0 : List SFact := (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))

def bittt_node_rpmmmpStage0SignData1 : List SignStep := (bittt_node_rpmmmpStage0.signs.drop 0).take 8
def bittt_node_rpmmmpStage0Facts1 : List SFact := bittt_node_rpmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmmpStage0Facts0
theorem bittt_node_rpmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts0 bittt_node_rpmmmpStage0SignData1 = some bittt_node_rpmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmmpStage0SignData2 : List SignStep := (bittt_node_rpmmmpStage0.signs.drop 8).take 8
def bittt_node_rpmmmpStage0Facts2 : List SFact := bittt_node_rpmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmmpStage0Facts1
theorem bittt_node_rpmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts1 bittt_node_rpmmmpStage0SignData2 = some bittt_node_rpmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmmpStage0SignData3 : List SignStep := (bittt_node_rpmmmpStage0.signs.drop 16).take 8
def bittt_node_rpmmmpStage0Facts3 : List SFact := bittt_node_rpmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmmpStage0Facts2
theorem bittt_node_rpmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts2 bittt_node_rpmmmpStage0SignData3 = some bittt_node_rpmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmmpStage0SignData4 : List SignStep := (bittt_node_rpmmmpStage0.signs.drop 24).take 8
def bittt_node_rpmmmpStage0Facts4 : List SFact := bittt_node_rpmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmmpStage0Facts3
theorem bittt_node_rpmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts3 bittt_node_rpmmmpStage0SignData4 = some bittt_node_rpmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmmpStage0SignData5 : List SignStep := (bittt_node_rpmmmpStage0.signs.drop 32).take 7
def bittt_node_rpmmmpStage0Facts5 : List SFact := bittt_node_rpmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmmpStage0Facts4
theorem bittt_node_rpmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts4 bittt_node_rpmmmpStage0SignData5 = some bittt_node_rpmmmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts0 bittt_node_rpmmmpStage0.signs = some bittt_node_rpmmmpStage0Facts5 := by
  let chunks := bittt_node_rpmmmpStage0SignData1 ++ (bittt_node_rpmmmpStage0SignData2 ++ (bittt_node_rpmmmpStage0SignData3 ++ (bittt_node_rpmmmpStage0SignData4 ++ (bittt_node_rpmmmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts0 steps = some bittt_node_rpmmmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmmmpStage0Signs4_checked (bittt_node_rpmmmpStage0Signs5_checked)))))

theorem bittt_node_rpmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmmmpStage0.area.seeds (32,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Seeds_checked : bittt_node_rpmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmmpStage0Seeds0_checked, bittt_node_rpmmmpStage0Seeds1_checked, bittt_node_rpmmmpStage0Seeds2_checked, bittt_node_rpmmmpStage0Seeds3_checked, bittt_node_rpmmmpStage0Seeds4_checked]

def bittt_node_rpmmmpStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (279) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨134, false, ((mkRat (22557383) 28343750))⟩,
    ⟨16, false, ((mkRat (108211) 500000))⟩,
    ⟨25, false, ((mkRat (108211) 500000))⟩,
    ⟨24, true, ((mkRat (155829) 500000))⟩,
    ⟨13, true, ((mkRat (155829) 500000))⟩,
    ⟨15, true, ((mkRat (136501) 1000000))⟩,
    ⟨36, true, ((mkRat (2657) 10000))⟩,
    ⟨45, true, ((mkRat (2657) 10000))⟩,
    ⟨56, true, ((mkRat (3147) 25000))⟩,
    ⟨234, true, ((mkRat (23573) 125000))⟩,
    ⟨134, true, ((mkRat (94293) 500000))⟩,
    ⟨48, true, ((mkRat (9787) 50000))⟩,
    ⟨246, true, ((mkRat (79927) 500000))⟩,
    ⟨245, true, ((mkRat (7589) 62500))⟩,
    ⟨12, true, ((mkRat (322501) 1000000))⟩,
    ⟨24, true, ((mkRat (120031) 250000))⟩,
    ⟨26, true, ((mkRat (7797) 25000))⟩,
    ⟨124, true, ((mkRat (172927) 500000))⟩,
    ⟨13, true, ((mkRat (120031) 250000))⟩,
    ⟨36, true, ((mkRat (304633) 1000000))⟩,
    ⟨36, false, ((mkRat (766901) 1000000))⟩,
    ⟨246, true, ((mkRat (47721) 250000))⟩,
    ⟨346, true, ((mkRat (118629) 500000))⟩,
    ⟨15, true, ((mkRat (185487) 1000000))⟩,
    ⟨45, true, ((mkRat (304633) 1000000))⟩,
    ⟨56, true, ((mkRat (35619) 250000))⟩,
    ⟨12, true, ((mkRat (371487) 1000000))⟩,
    ⟨24, true, ((mkRat (519057) 1000000))⟩,
    ⟨26, true, ((mkRat (82119) 250000))⟩,
    ⟨124, true, ((mkRat (94221) 250000))⟩,
    ⟨15, true, ((mkRat (24601) 125000))⟩,
    ⟨45, true, ((mkRat (31363) 100000))⟩,
    ⟨56, true, ((mkRat (18289) 125000))⟩,
    ⟨246, true, ((mkRat (207053) 1000000))⟩,
    ⟨245, true, ((mkRat (70839) 500000))⟩,
    ⟨12, true, ((mkRat (47851) 125000))⟩,
    ⟨24, true, ((mkRat (137077) 250000))⟩,
    ⟨26, true, ((mkRat (41539) 125000))⟩,
    ⟨124, true, ((mkRat (393053) 1000000))⟩,
    ⟨13, true, ((mkRat (137077) 250000))⟩,
    ⟨36, true, ((mkRat (32039) 100000))⟩,
    ⟨246, true, ((mkRat (217549) 1000000))⟩,
    ⟨15, true, ((mkRat (215181) 1000000))⟩,
    ⟨45, true, ((mkRat (32039) 100000))⟩,
    ⟨56, true, ((mkRat (3771) 25000))⟩,
    ⟨12, true, ((mkRat (401181) 1000000))⟩,
    ⟨24, true, ((mkRat (138767) 250000))⟩,
    ⟨26, true, ((mkRat (8421) 25000))⟩,
    ⟨124, true, ((mkRat (403549) 1000000))⟩,
    ⟨15, true, ((mkRat (54857) 250000))⟩,
    ⟨45, true, ((mkRat (10061) 31250))⟩,
    ⟨56, true, ((mkRat (75943) 500000))⟩,
    ⟨246, true, ((mkRat (221537) 1000000))⟩,
    ⟨12, true, ((mkRat (101357) 250000))⟩,
    ⟨24, true, ((mkRat (55663) 100000))⟩,
    ⟨26, true, ((mkRat (168943) 500000))⟩,
    ⟨124, true, ((mkRat (407537) 1000000))⟩,
    ⟨13, true, ((mkRat (55663) 100000))⟩,
    ⟨36, true, ((mkRat (322313) 1000000))⟩,
    ⟨246, true, ((mkRat (11141) 50000))⟩,
    ⟨15, true, ((mkRat (55583) 250000))⟩,
    ⟨45, true, ((mkRat (322313) 1000000))⟩,
    ⟨56, true, ((mkRat (38143) 250000))⟩,
    ⟨12, true, ((mkRat (102083) 250000))⟩,
    ⟨24, true, ((mkRat (556991) 1000000))⟩,
    ⟨26, true, ((mkRat (84643) 250000))⟩,
    ⟨124, true, ((mkRat (20441) 50000))⟩,
    ⟨15, true, ((mkRat (223003) 1000000))⟩,
    ⟨45, true, ((mkRat (322397) 1000000))⟩,
    ⟨56, true, ((mkRat (152731) 1000000))⟩,
    ⟨246, true, ((mkRat (279) 1250))⟩,
    ⟨12, true, ((mkRat (409003) 1000000))⟩,
    ⟨24, true, ((mkRat (22283) 40000))⟩,
    ⟨26, true, ((mkRat (338731) 1000000))⟩,
    ⟨124, true, ((mkRat (1023) 2500))⟩,
    ⟨13, true, ((mkRat (22283) 40000))⟩,
    ⟨36, true, ((mkRat (20151) 62500))⟩,
    ⟨246, true, ((mkRat (223307) 1000000))⟩,
    ⟨15, true, ((mkRat (223261) 1000000))⟩,
    ⟨45, true, ((mkRat (20151) 62500))⟩,
    ⟨56, true, ((mkRat (152791) 1000000))⟩,
    ⟨12, true, ((mkRat (409261) 1000000))⟩,
    ⟨24, true, ((mkRat (278547) 500000))⟩,
    ⟨26, true, ((mkRat (338791) 1000000))⟩,
    ⟨124, true, ((mkRat (409307) 1000000))⟩,
    ⟨15, true, ((mkRat (223321) 1000000))⟩,
    ⟨45, true, ((mkRat (322421) 1000000))⟩,
    ⟨56, true, ((mkRat (30561) 200000))⟩,
    ⟨246, true, ((mkRat (27917) 125000))⟩,
    ⟨12, true, ((mkRat (409321) 1000000))⟩,
    ⟨24, true, ((mkRat (557099) 1000000))⟩,
    ⟨26, true, ((mkRat (67761) 200000))⟩,
    ⟨124, true, ((mkRat (51167) 125000))⟩,
    ⟨13, true, ((mkRat (557099) 1000000))⟩,
    ⟨234, false, ((mkRat (73833) 125000))⟩,
    ⟨36, true, ((mkRat (161211) 500000))⟩,
    ⟨246, true, ((mkRat (13959) 62500))⟩,
    ⟨15, true, ((mkRat (11167) 50000))⟩,
    ⟨45, true, ((mkRat (161211) 500000))⟩,
    ⟨56, true, ((mkRat (15281) 100000))⟩,
    ⟨12, true, ((mkRat (20467) 50000))⟩,
    ⟨24, true, ((mkRat (5571) 10000))⟩,
    ⟨26, true, ((mkRat (33881) 100000))⟩,
    ⟨124, true, ((mkRat (6396) 15625))⟩,
    ⟨15, true, ((mkRat (44669) 200000))⟩,
    ⟨56, true, ((mkRat (152811) 1000000))⟩,
    ⟨37, true, ((mkRat (263737) 1000000))⟩,
    ⟨246, true, ((mkRat (111673) 500000))⟩,
    ⟨248, true, ((mkRat (97011) 500000))⟩,
    ⟨12, true, ((mkRat (81869) 200000))⟩,
    ⟨26, true, ((mkRat (338811) 1000000))⟩,
    ⟨124, true, ((mkRat (204673) 500000))⟩,
    ⟨13, true, ((mkRat (5571) 10000))⟩,
    ⟨234, false, ((mkRat (295327) 500000))⟩,
    ⟨15, true, ((mkRat (111673) 500000))⟩,
    ⟨12, true, ((mkRat (204673) 500000))⟩,
    ⟨137, true, ((mkRat (206957) 1000000))⟩,
    ⟨37, true, ((mkRat (131871) 500000))⟩,
    ⟨367, true, ((mkRat (236729) 1000000))⟩]
theorem bittt_node_rpmmmpStage0Records_eq : bittt_node_rpmmmpStage0Records = bittt_node_rpmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmmpStage0Area0_checked :
    bittt_node_rpmmmpStage0.area.checkSlice .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 bittt_node_rpmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Area1_checked :
    bittt_node_rpmmmpStage0.area.checkSlice .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 bittt_node_rpmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Area2_checked :
    bittt_node_rpmmmpStage0.area.checkSlice .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 bittt_node_rpmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Area3_checked :
    bittt_node_rpmmmpStage0.area.checkSlice .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 bittt_node_rpmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Area4_checked :
    bittt_node_rpmmmpStage0.area.checkSlice .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 bittt_node_rpmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Area5_checked :
    bittt_node_rpmmmpStage0.area.checkSlice .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 bittt_node_rpmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Area6_checked :
    bittt_node_rpmmmpStage0.area.checkSlice .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 bittt_node_rpmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Area7_checked :
    bittt_node_rpmmmpStage0.area.checkSlice .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 bittt_node_rpmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Area8_checked :
    bittt_node_rpmmmpStage0.area.checkSlice .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 bittt_node_rpmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Area9_checked :
    bittt_node_rpmmmpStage0.area.checkSlice .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 bittt_node_rpmmmpStage0Records (108,10) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Area_checked :
    bittt_node_rpmmmpStage0.area.check .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 10)] bittt_node_rpmmmpStage0Records_eq (by decide +kernel) bittt_node_rpmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmmpStage0Area0_checked, bittt_node_rpmmmpStage0Area1_checked, bittt_node_rpmmmpStage0Area2_checked, bittt_node_rpmmmpStage0Area3_checked, bittt_node_rpmmmpStage0Area4_checked, bittt_node_rpmmmpStage0Area5_checked, bittt_node_rpmmmpStage0Area6_checked, bittt_node_rpmmmpStage0Area7_checked, bittt_node_rpmmmpStage0Area8_checked, bittt_node_rpmmmpStage0Area9_checked]

theorem bittt_node_rpmmmpStage0Factors0_checked :
    (listSlice bittt_node_rpmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 bittt_node_rpmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Factors1_checked :
    (listSlice bittt_node_rpmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 bittt_node_rpmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Factors2_checked :
    (listSlice bittt_node_rpmmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 bittt_node_rpmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Factors3_checked :
    (listSlice bittt_node_rpmmmpStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 bittt_node_rpmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Factors_checked : bittt_node_rpmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 bittt_node_rpmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmmpStage0Factors0_checked, bittt_node_rpmmmpStage0Factors1_checked, bittt_node_rpmmmpStage0Factors2_checked, bittt_node_rpmmmpStage0Factors3_checked]

def bittt_node_rpmmmpStage0CutData1 : List Cut := (bittt_node_rpmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmmpStage0CutBox1 : Box := [((mkRat (5571) 10000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (216037) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rpmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0CutData1 = some bittt_node_rpmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmmpStage0CutData2 : List Cut := (bittt_node_rpmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmmpStage0CutBox2 : Box := [((mkRat (693303) 1000000), (mkRat (247103) 250000)), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (455477) 1000000), (mkRat (11027) 12500)), ((mkRat (236511) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rpmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmpStage0CutBox1 bittt_node_rpmmmpStage0CutData2 = some bittt_node_rpmmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmmpStage0CutData3 : List Cut := (bittt_node_rpmmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmmpStage0CutBox3 : Box := [((mkRat (693303) 1000000), (mkRat (247103) 250000)), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (391901) 500000), 1), ((mkRat (332981) 500000), (mkRat (11027) 12500)), ((mkRat (332981) 500000), (mkRat (845813) 1000000)), ((mkRat (820149) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rpmmmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmpStage0CutBox2 bittt_node_rpmmmpStage0CutData3 = some bittt_node_rpmmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmmpStage0CutData4 : List Cut := (bittt_node_rpmmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmmpStage0CutBox4 : Box := [((mkRat (693303) 1000000), (mkRat (476743) 500000)), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (234241) 1000000), (mkRat (804927) 1000000)), ((mkRat (93) 1000), (mkRat (637141) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (391901) 500000), 1), ((mkRat (332981) 500000), (mkRat (33437) 40000)), ((mkRat (332981) 500000), (mkRat (845813) 1000000)), ((mkRat (820149) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rpmmmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmpStage0CutBox3 bittt_node_rpmmmpStage0CutData4 = some bittt_node_rpmmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmmpStage0CutData5 : List Cut := (bittt_node_rpmmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmmpStage0CutBox5 : Box := [((mkRat (693303) 1000000), (mkRat (476743) 500000)), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (234241) 1000000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (1524) 15625), (mkRat (71867) 125000)), ((mkRat (338811) 1000000), (mkRat (907) 1000)), ((mkRat (391901) 500000), 1), ((mkRat (332981) 500000), (mkRat (33437) 40000)), ((mkRat (332981) 500000), (mkRat (845813) 1000000)), ((mkRat (820149) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rpmmmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmpStage0CutBox4 bittt_node_rpmmmpStage0CutData5 = some bittt_node_rpmmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmmpStage0CutData6 : List Cut := (bittt_node_rpmmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmmpStage0CutBox6 : Box := [((mkRat (693303) 1000000), (mkRat (476743) 500000)), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (234241) 1000000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (1524) 15625), (mkRat (312161) 1000000)), ((mkRat (338811) 1000000), (mkRat (907) 1000)), ((mkRat (391901) 500000), 1), ((mkRat (332981) 500000), (mkRat (33437) 40000)), ((mkRat (332981) 500000), (mkRat (845813) 1000000)), ((mkRat (820149) 1000000), 1), ((mkRat (286031) 500000), (mkRat (420709) 500000)), ((mkRat (566569) 1000000), (mkRat (33437) 40000))]
theorem bittt_node_rpmmmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmpStage0CutBox5 bittt_node_rpmmmpStage0CutData6 = some bittt_node_rpmmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmmpStage0CutData7 : List Cut := (bittt_node_rpmmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmmpStage0CutBox7 : Box := [((mkRat (693303) 1000000), (mkRat (476743) 500000)), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (1524) 15625), (mkRat (67999) 250000)), ((mkRat (338811) 1000000), (mkRat (907) 1000)), ((mkRat (391901) 500000), 1), ((mkRat (332981) 500000), (mkRat (33437) 40000)), ((mkRat (332981) 500000), (mkRat (845813) 1000000)), ((mkRat (820149) 1000000), 1), ((mkRat (286031) 500000), (mkRat (202379) 250000)), ((mkRat (566569) 1000000), (mkRat (402161) 500000))]
theorem bittt_node_rpmmmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmpStage0CutBox6 bittt_node_rpmmmpStage0CutData7 = some bittt_node_rpmmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmmmpStage0CutData8 : List Cut := (bittt_node_rpmmmpStage0.coordinate.updates.drop 35).take 4
def bittt_node_rpmmmpStage0CutBox8 : Box := [((mkRat (693303) 1000000), (mkRat (476743) 500000)), ((mkRat (693303) 1000000), (mkRat (476743) 500000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (1524) 15625), (mkRat (67999) 250000)), ((mkRat (8457) 15625), (mkRat (438179) 500000)), ((mkRat (391901) 500000), 1), ((mkRat (332981) 500000), (mkRat (33437) 40000)), ((mkRat (332981) 500000), (mkRat (845813) 1000000)), ((mkRat (820149) 1000000), 1), ((mkRat (286031) 500000), (mkRat (202379) 250000)), ((mkRat (566569) 1000000), (mkRat (402161) 500000))]
theorem bittt_node_rpmmmpStage0Cut8_checked : fastRefineBox (bittt_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmpStage0CutBox7 bittt_node_rpmmmpStage0CutData8 = some bittt_node_rpmmmpStage0CutBox8 := by
  decide +kernel

theorem bittt_node_rpmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0.coordinate.updates = some bittt_node_rpmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmmmpStage0CutData1 ++ (bittt_node_rpmmmpStage0CutData2 ++ (bittt_node_rpmmmpStage0CutData3 ++ (bittt_node_rpmmmpStage0CutData4 ++ (bittt_node_rpmmmpStage0CutData5 ++ (bittt_node_rpmmmpStage0CutData6 ++ (bittt_node_rpmmmpStage0CutData7 ++ (bittt_node_rpmmmpStage0CutData8)))))))
  have hUpdates : chunks = bittt_node_rpmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmmpStage0CutBox8 = bittt_node_rpmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmpStage0Input updates = some bittt_node_rpmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmmmpStage0Cut7_checked (bittt_node_rpmmmpStage0Cut8_checked)))))))))

theorem bittt_node_rpmmmpStage0Coordinate_checked :
    bittt_node_rpmmmpStage0.coordinate.check .bittt bittt_node_rpmmmpStage0Input bittt_node_rpmmmpStage0Facts5 bittt_node_rpmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmmpStage0Factors_checked bittt_node_rpmmmpStage0Cuts_checked

theorem bittt_node_rpmmmpStage0_checked : bittt_node_rpmmmpStage0.check .bittt bittt_node_rpmmmpStage0Input (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmmpStage0Signs_checked bittt_node_rpmmmpStage0Area_checked (bittt_node_rpmmmpStage0Records_eq ▸ bittt_node_rpmmmpStage0Coordinate_checked)

theorem bittt_node_rpmmmpEnd_checked : bittt_node_rpmmmpEnd.check .bittt [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))] (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rpmmmpStage0_checked
  decide +kernel

def bittt_node_rpmmmp : Branch :=
  .coordinateEnd bittt_node_rpmmmpEnd

theorem bittt_node_rpmmmp_checked : bittt_node_rpmmmp.check .bittt [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))] (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true := by
  change bittt_node_rpmmmpEnd.check .bittt [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))] (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true
  rw [bittt_node_rpmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
