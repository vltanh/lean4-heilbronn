module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (14255421721) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-13462689029) 226750000000)),
    .support ⟨(0, 1, 5), [], 3, ((1, 3, 5), false)⟩ 2 3 true,
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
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
    .support ⟨(4, 6, 8), [], 0, ((0, 4, 6), false)⟩ 0 2 true,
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
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 2, false⟩,
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (307607) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [5], ((mkRat (279) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (307607) 1000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 8) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (176582786893) 226750000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (183395967079) 226750000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 2, 3) 5), [36, 14, 9], ⟨areaIndex (0, 2, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 1, 9, 0, 36], ⟨areaIndex (0, 1, 5), true, ((mkRat (27113) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 9, 5, 8, 36], ⟨areaIndex (0, 4, 5), true, ((mkRat (66191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 8, 19, 3, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (200037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [20, 2, 13, 8, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [18, 47, 25, 8, 42], ⟨areaIndex (0, 4, 6), true, ((mkRat (126807) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [49, 5, 8, 12, 2, 14, 35], ⟨areaIndex (2, 4, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 5, 46], ⟨areaIndex (0, 1, 2), true, ((mkRat (64313) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [51, 5, 47], ⟨areaIndex (0, 2, 4), true, ((mkRat (28503) 62500))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [6, 36], ⟨areaIndex (0, 3, 6), true, ((mkRat (5289) 31250))⟩⟩,
    ⟨.relation (.contact 0), [53], ⟨areaIndex (0, 1, 3), true, ((mkRat (28503) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [36, 14, 9, 5, 52, 55], ⟨areaIndex (0, 1, 5), true, ((mkRat (179707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [36, 14, 9, 5, 53, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (299069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [36, 14, 9, 5, 6, 54], ⟨areaIndex (0, 5, 6), true, ((mkRat (10359) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 4, true⟩, [36, 14, 9, 5, 38, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (356559) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [37, 51, 57, 5, 48, 15, 19], ⟨areaIndex (3, 5, 7), true, ((mkRat (60409) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 5, true⟩, [39, 27, 10, 50, 9, 17, 60], ⟨areaIndex (3, 5, 6), true, ((mkRat (114631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [43, 32, 24, 21, 59, 44], ⟨areaIndex (4, 5, 9), false, ((mkRat (31121) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [62, 34, 29, 25, 19, 60, 23], ⟨areaIndex (3, 6, 7), true, ((mkRat (124947) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 5, 56], ⟨areaIndex (0, 1, 2), true, ((mkRat (365707) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [51, 5, 57], ⟨areaIndex (0, 2, 4), true, ((mkRat (490353) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [16, 5, 58], ⟨areaIndex (0, 2, 6), true, ((mkRat (28959) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 61, 25], ⟨areaIndex (3, 4, 5), true, ((mkRat (300631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 55, 9, 64, 36], ⟨areaIndex (0, 1, 5), true, ((mkRat (47477) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [65, 9, 5, 8, 36], ⟨areaIndex (0, 4, 5), true, ((mkRat (306997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 54, 66, 9, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (106037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [18, 69, 25, 8, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (14933) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 5, 68], ⟨areaIndex (0, 1, 2), true, ((mkRat (93977) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [51, 5, 69], ⟨areaIndex (0, 2, 4), true, ((mkRat (498281) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [16, 5, 70], ⟨areaIndex (0, 2, 6), true, ((mkRat (292037) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [74, 36], ⟨areaIndex (0, 3, 6), true, ((mkRat (177157) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [73], ⟨areaIndex (0, 1, 3), true, ((mkRat (498281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [36, 14, 9, 5, 72, 76], ⟨areaIndex (0, 1, 5), true, ((mkRat (101013) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [36, 14, 9, 5, 73, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (308829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [36, 14, 9, 5, 74, 75], ⟨areaIndex (0, 5, 6), true, ((mkRat (108431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 5, true⟩, [39, 27, 10, 71, 9, 67, 60], ⟨areaIndex (3, 5, 6), true, ((mkRat (117371) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 5, 77], ⟨areaIndex (0, 1, 2), true, ((mkRat (194013) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [51, 5, 78], ⟨areaIndex (0, 2, 4), true, ((mkRat (500113) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [16, 5, 79], ⟨areaIndex (0, 2, 6), true, ((mkRat (294431) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 80, 25], ⟨areaIndex (3, 4, 5), true, ((mkRat (303371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 76, 9, 81, 36], ⟨areaIndex (0, 1, 5), true, ((mkRat (102413) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [82, 9, 5, 8, 36], ⟨areaIndex (0, 4, 5), true, ((mkRat (77313) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 75, 83, 9, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (13623) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [18, 86, 25, 8, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (18703) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 5, 85], ⟨areaIndex (0, 1, 2), true, ((mkRat (195413) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [51, 5, 86], ⟨areaIndex (0, 2, 4), true, ((mkRat (62567) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [16, 5, 87], ⟨areaIndex (0, 2, 6), true, ((mkRat (36873) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [91, 36], ⟨areaIndex (0, 3, 6), true, ((mkRat (35789) 200000))⟩⟩,
    ⟨.relation (.contact 0), [90], ⟨areaIndex (0, 1, 3), true, ((mkRat (62567) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [36, 14, 9, 5, 89, 93], ⟨areaIndex (0, 1, 5), true, ((mkRat (102997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [36, 14, 9, 5, 90, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (6187) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [36, 14, 9, 5, 91, 92], ⟨areaIndex (0, 5, 6), true, ((mkRat (4381) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 5, true⟩, [39, 27, 10, 88, 9, 84, 60], ⟨areaIndex (3, 5, 6), true, ((mkRat (29411) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 5, 94], ⟨areaIndex (0, 1, 2), true, ((mkRat (195997) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [51, 5, 95], ⟨areaIndex (0, 2, 4), true, ((mkRat (250317) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [16, 5, 96], ⟨areaIndex (0, 2, 6), true, ((mkRat (11821) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 97, 25], ⟨areaIndex (3, 4, 5), true, ((mkRat (75911) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 93, 9, 98, 36], ⟨areaIndex (0, 1, 5), true, ((mkRat (25783) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [99, 9, 5, 8, 36], ⟨areaIndex (0, 4, 5), true, ((mkRat (309373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 92, 100, 9, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (2193) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [18, 103, 25, 8, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (3741) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 5, 102], ⟨areaIndex (0, 1, 2), true, ((mkRat (49033) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [51, 5, 103], ⟨areaIndex (0, 2, 4), true, ((mkRat (500657) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [16, 5, 104], ⟨areaIndex (0, 2, 6), true, ((mkRat (5913) 20000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [108, 36], ⟨areaIndex (0, 3, 6), true, ((mkRat (179349) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [107], ⟨areaIndex (0, 1, 3), true, ((mkRat (500657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [36, 14, 9, 5, 106, 110], ⟨areaIndex (0, 1, 5), true, ((mkRat (41271) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [36, 14, 9, 5, 107, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (154689) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [36, 14, 9, 5, 108, 109], ⟨areaIndex (0, 5, 6), true, ((mkRat (27443) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 5, true⟩, [39, 27, 10, 105, 9, 101, 60], ⟨areaIndex (3, 5, 6), true, ((mkRat (117671) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 5, 111], ⟨areaIndex (0, 1, 2), true, ((mkRat (78471) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [51, 5, 112], ⟨areaIndex (0, 2, 4), true, ((mkRat (250331) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [16, 5, 113], ⟨areaIndex (0, 2, 6), true, ((mkRat (73943) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 114, 25], ⟨areaIndex (3, 4, 5), true, ((mkRat (303671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 110, 9, 115, 36], ⟨areaIndex (0, 1, 5), true, ((mkRat (25797) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [116, 9, 5, 8, 36], ⟨areaIndex (0, 4, 5), true, ((mkRat (309379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 109, 117, 9, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (109801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 5, 119], ⟨areaIndex (0, 1, 2), true, ((mkRat (49047) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [51, 5, 120], ⟨areaIndex (0, 2, 4), true, ((mkRat (500663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [16, 5, 121], ⟨areaIndex (0, 2, 6), true, ((mkRat (295801) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [124, 36], ⟨areaIndex (0, 3, 6), true, ((mkRat (2243) 12500))⟩⟩,
    ⟨.relation (.contact 0), [123], ⟨areaIndex (0, 1, 3), true, ((mkRat (500663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [36, 14, 9, 5, 122, 126], ⟨areaIndex (0, 1, 5), true, ((mkRat (103191) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [36, 14, 9, 5, 124, 125], ⟨areaIndex (0, 5, 6), true, ((mkRat (27457) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 5, true⟩, [39, 27, 10, 105, 9, 118, 60], ⟨areaIndex (3, 5, 6), true, ((mkRat (58837) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [59, 25, 129, 18, 126, 2, 127], ⟨areaIndex (0, 1, 6), true, ((mkRat (160951) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 5, 127], ⟨areaIndex (0, 1, 2), true, ((mkRat (196191) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [16, 5, 128], ⟨areaIndex (0, 2, 6), true, ((mkRat (73957) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 126, 9, 131, 36], ⟨areaIndex (0, 1, 5), true, ((mkRat (206383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 125, 132, 9, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (54917) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 5, 133], ⟨areaIndex (0, 1, 2), true, ((mkRat (392383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [16, 5, 134], ⟨areaIndex (0, 2, 6), true, ((mkRat (147917) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [136, 36], ⟨areaIndex (0, 3, 6), true, ((mkRat (8973) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [36, 14, 9, 5, 136, 137], ⟨areaIndex (0, 5, 6), true, ((mkRat (1373) 12500))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [16, 5, 138], ⟨areaIndex (0, 2, 6), true, ((mkRat (1849) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 137, 139, 9, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (54921) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [16, 5, 140], ⟨areaIndex (0, 2, 6), true, ((mkRat (147921) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [141, 36], ⟨areaIndex (0, 3, 6), true, ((mkRat (35893) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [36, 14, 9, 5, 141, 142], ⟨areaIndex (0, 5, 6), true, ((mkRat (27461) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [16, 5, 143], ⟨areaIndex (0, 2, 6), true, ((mkRat (73961) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-279) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 7 (0, 2, 8) true, [((mkRat (-347) 500), []), (1, [1, 11])]⟩,
    ⟨.endpoint 135 (0, 1, 2) false, [((mkRat (-392383) 1000000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 126 (0, 1, 3) false, [((mkRat (-500663) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 22 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 19 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 20 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 30 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 133 (0, 1, 5) false, [((mkRat (-206383) 1000000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 45 (0, 2, 5) true, [((mkRat (108211) 500000), []), (-1, [1, 5])]⟩,
    ⟨.endpoint 14 (2, 3, 5) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 144 (0, 2, 6) true, [((mkRat (-73961) 250000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 63 (3, 6, 7) false, [((mkRat (-124947) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 130 (0, 1, 6) false, [((mkRat (-160951) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 23 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 21 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 31 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 24 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 25 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 9 (0, 3, 5) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 11 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 26 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 13 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 18 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 28 (4, 6, 8) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 33 (5, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 11]), (1, [5, 6]), (-1, [5, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 29 (4, 6, 9) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 13]), (-1, [6]), (1, [6, 13]), (-1, [7, 12]), (1, [12])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 12 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 5 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩],
    [⟨0, 1, true, ((mkRat (693303) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (279) 1000))⟩,
    ⟨1, 1, true, ((mkRat (347) 500))⟩,
    ⟨1, 11, true, ((mkRat (347) 500))⟩,
    ⟨2, 0, true, ((mkRat (392383) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (500663) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (108539) 250000))⟩,
    ⟨4, 10, false, ((mkRat (845813) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (314101) 500000))⟩,
    ⟨5, 9, true, ((mkRat (586607) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (239981) 500000))⟩,
    ⟨6, 11, true, ((mkRat (28367) 40000))⟩,
    ⟨7, 9, false, ((mkRat (54779) 62500))⟩,
    ⟨8, 4, true, ((mkRat (206383) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (38981) 125000))⟩,
    ⟨10, 4, false, ((mkRat (768899) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (73961) 250000))⟩,
    ⟨12, 6, false, ((mkRat (820013) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (160951) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (873651) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (240987) 500000))⟩,
    ⟨16, 13, false, ((mkRat (85507) 100000))⟩,
    ⟨17, 12, false, ((mkRat (827607) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (207161) 1000000))⟩,
    ⟨19, 4, true, ((mkRat (231101) 500000))⟩,
    ⟨19, 5, false, ((mkRat (108211) 500000))⟩,
    ⟨20, 6, true, ((mkRat (234993) 1000000))⟩,
    ⟨21, 12, true, ((mkRat (229801) 500000))⟩,
    ⟨22, 0, true, ((mkRat (347) 500))⟩,
    ⟨23, 3, false, ((mkRat (248261) 1000000))⟩,
    ⟨24, 8, true, ((mkRat (185541) 250000))⟩,
    ⟨24, 11, true, ((mkRat (795039) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (844343) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (438111) 500000))⟩,
    ⟨25, 0, false, ((mkRat (185869) 200000))⟩,
    ⟨26, 7, false, ((mkRat (889013) 1000000))⟩,
    ⟨12, 6, false, ((mkRat (397143) 500000))⟩,
    ⟨27, 7, false, ((mkRat (438111) 500000))⟩,
    ⟨15, 13, true, ((mkRat (20743) 40000))⟩,
    ⟨16, 13, false, ((mkRat (169487) 200000))⟩,
    ⟨17, 12, false, ((mkRat (819291) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (1537) 6250))⟩,
    ⟨28, 6, false, ((mkRat (756063) 1000000))⟩,
    ⟨21, 12, true, ((mkRat (46271) 100000))⟩,
    ⟨29, 7, false, ((mkRat (83983) 100000))⟩,
    ⟨22, 1, false, ((mkRat (185869) 200000))⟩,
    ⟨24, 8, true, ((mkRat (185617) 250000))⟩,
    ⟨24, 11, true, ((mkRat (795281) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (300211) 1000000))⟩,
    ⟨30, 3, true, ((mkRat (10007) 100000))⟩,
    ⟨4, 10, false, ((mkRat (167709) 200000))⟩,
    ⟨5, 9, true, ((mkRat (122047) 200000))⟩,
    ⟨6, 10, true, ((mkRat (498761) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (174813) 200000))⟩,
    ⟨25, 0, false, ((mkRat (18571) 20000))⟩,
    ⟨31, 4, false, ((mkRat (73611) 100000))⟩,
    ⟨32, 5, true, ((mkRat (10007) 100000))⟩,
    ⟨11, 7, true, ((mkRat (4974) 15625))⟩,
    ⟨15, 13, true, ((mkRat (68009) 125000))⟩,
    ⟨16, 13, false, ((mkRat (105739) 125000))⟩,
    ⟨17, 12, false, ((mkRat (20271) 25000))⟩,
    ⟨18, 6, true, ((mkRat (267863) 1000000))⟩,
    ⟨28, 6, false, ((mkRat (728889) 1000000))⟩,
    ⟨19, 4, true, ((mkRat (47977) 100000))⟩,
    ⟨19, 5, false, ((mkRat (203227) 1000000))⟩,
    ⟨21, 12, true, ((mkRat (475107) 1000000))⟩,
    ⟨29, 7, false, ((mkRat (832781) 1000000))⟩,
    ⟨22, 1, false, ((mkRat (18571) 20000))⟩,
    ⟨23, 2, false, ((mkRat (397727) 1000000))⟩,
    ⟨23, 3, false, ((mkRat (56369) 250000))⟩,
    ⟨24, 8, true, ((mkRat (770747) 1000000))⟩,
    ⟨24, 11, true, ((mkRat (205433) 250000))⟩],
    [((mkRat (347) 500), (mkRat (18571) 20000)), ((mkRat (347) 500), (mkRat (18571) 20000)), ((mkRat (300211) 1000000), (mkRat (397727) 1000000)), ((mkRat (10007) 100000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (73611) 100000)), ((mkRat (10007) 100000), (mkRat (203227) 1000000)), ((mkRat (267863) 1000000), (mkRat (728889) 1000000)), ((mkRat (4974) 15625), (mkRat (832781) 1000000)), ((mkRat (770747) 1000000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (205433) 250000), 1), ((mkRat (475107) 1000000), (mkRat (20271) 25000)), ((mkRat (68009) 125000), (mkRat (105739) 125000))]⟩⟩

def bittt_node_rpmpmmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-28437164697) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-5539475983) 25000000000)),
    .box (0, 4, 5) false ((mkRat (-108486797237) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-20022717811) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-8886692059) 31250000000)),
    .box (0, 5, 7) true ((mkRat (-1790908919) 20000000000)),
    .box (0, 5, 8) true ((mkRat (-8953095077) 40000000000)),
    .box (0, 5, 9) true ((mkRat (-2406121069) 25000000000)),
    .box (1, 2, 9) true ((mkRat (-1683071159) 20000000000)),
    .box (1, 3, 5) false ((mkRat (-20090097921) 100000000000)),
    .box (1, 5, 7) true ((mkRat (-316601563281) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-283133026823) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-61587933981) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (82159436929) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (16674670179) 250000000000)),
    .box (2, 4, 9) false ((mkRat (4432507667) 62500000000)),
    .box (2, 5, 7) false ((mkRat (1456340243) 50000000000)),
    .box (2, 5, 8) false ((mkRat (81787836253) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (80106322031) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (598450613) 62500000000)),
    .box (2, 7, 9) true ((mkRat (30828344743) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-129891877413) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-2865873539) 20000000000)),
    .box (3, 5, 9) false ((mkRat (-1508212041) 20000000000)),
    .box (4, 5, 7) true ((mkRat (-235429949473) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (33913097589) 1000000000000)),
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 2, false⟩,
    .capacity ⟨(1, 3, 8), [9], 6, ((1, 3, 6), false)⟩ true ((mkRat (127241959401) 200000000000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (2658303227) 4000000000)),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 1, 2, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 5, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (16648019) 50000000))),
    (.cost (0, 2, 3) true [5], ((mkRat (279) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 8) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (227580526737) 250000000000))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 3, 7) true, ((mkRat (53127) 250000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (108486797237) 250000000000))),
    (.floor (0, 4, 7) false, ((mkRat (28683316003) 50000000000))),
    (.floor (0, 4, 8) false, ((mkRat (54657) 200000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (12456945761) 100000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 5) false, ((mkRat (10686263911) 100000000000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (141260274307) 500000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (344882041) 400000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (18571) 20000))),
    (.cap (0, 2, 3) true .box, ((mkRat (7386188117) 20000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (18571) 20000))),
    (.cap (0, 2, 8) true .box, ((mkRat (18571) 20000))),
    (.cap (0, 3, 8) true .box, ((mkRat (850266461429) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (18778675671) 20000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (18907856969) 25000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (57380704929) 100000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (54222199711) 100000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (16502668509) 20000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (1452977367) 2500000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (20671067271) 40000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (464369706169) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (2658303227) 4000000000)))], #[⟨.relation (.fan (3, 5, 8) 9), [57, 36, 42], ⟨areaIndex (3, 5, 9), false, ((mkRat (27837) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [7, 9, 5, 11, 46], ⟨areaIndex (0, 5, 8), true, ((mkRat (43691) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 6, 8⟩), [4, 16, 6, 14, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (151621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [8, 15, 10, 61, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (62241) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [18, 62, 19, 8, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (53937) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 8, 29, 3, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (149847) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 8⟩), [30, 9, 32, 8, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (164611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [31, 11, 36, 8, 56], ⟨areaIndex (0, 3, 9), true, ((mkRat (72179) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [30, 1, 22, 8, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (36561) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [63, 12, 37, 8, 55], ⟨areaIndex (0, 4, 6), true, ((mkRat (22621) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [37, 60, 12, 40, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (54819) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 8⟩), [31, 42, 36, 38, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (3107) 25000))⟩⟩,
    ⟨.relation (.six 0 6 2 3 4 7), [24, 15, 29, 6, 26, 68, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (37919) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [67, 5, 8, 17, 1, 25, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (1799) 15625))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [0, 37, 19, 12, 71, 20, 55], ⟨areaIndex (0, 1, 6), true, ((mkRat (104189) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [8, 42, 12, 36, 9, 70, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (234991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [28, 5, 69], ⟨areaIndex (0, 2, 6), true, ((mkRat (147819) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [75, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (18891) 100000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [33, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (6903) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 2, true⟩, [45, 19, 76, 73, 44, 46], ⟨areaIndex (0, 2, 6), false, ((mkRat (665239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [45, 19, 76, 73, 13, 21, 29], ⟨areaIndex (4, 6, 7), true, ((mkRat (91441) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [46, 25, 9, 5, 75, 76], ⟨areaIndex (0, 5, 6), true, ((mkRat (122019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [47, 72, 12, 5, 64, 26, 29], ⟨areaIndex (3, 5, 7), true, ((mkRat (68629) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [78, 28, 80, 5, 66, 27, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (3009) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 2, true⟩, [49, 33, 16, 76, 46, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (112539) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [49, 36, 74, 66, 1, 67, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (21543) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 5, true⟩, [50, 79, 15, 68, 9, 65, 81], ⟨areaIndex (3, 5, 6), true, ((mkRat (6353) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [52, 85, 23, 19, 84, 31, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (31601) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [55, 37, 85, 77, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (246171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [55, 37, 85, 77, 56, 57], ⟨areaIndex (3, 6, 8), false, ((mkRat (84327) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, true⟩, [57, 42, 36, 82, 9, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (245537) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [28, 5, 80], ⟨areaIndex (0, 2, 6), true, ((mkRat (308019) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [37, 86, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (78101) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 76, 90, 9, 46], ⟨areaIndex (0, 5, 6), true, ((mkRat (125137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 8⟩), [31, 42, 36, 91, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (1693) 12500))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [8, 42, 12, 36, 9, 93, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (236777) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [28, 5, 92], ⟨areaIndex (0, 2, 6), true, ((mkRat (311137) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [31, 8, 89], ⟨areaIndex (0, 4, 9), true, ((mkRat (64031) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [95, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (99407) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [46, 25, 9, 5, 95, 97], ⟨areaIndex (0, 5, 6), true, ((mkRat (4013) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [83, 28, 98, 5, 66, 27, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (125347) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [28, 5, 98], ⟨areaIndex (0, 2, 6), true, ((mkRat (19651) 62500))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [36, 99, 42], ⟨areaIndex (3, 5, 8), true, ((mkRat (311347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 97, 100, 9, 46], ⟨areaIndex (0, 5, 6), true, ((mkRat (64621) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 94, 36, 96, 89], ⟨areaIndex (4, 8, 9), true, ((mkRat (2837) 20000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [8, 42, 12, 36, 9, 103, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (237803) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [28, 5, 102], ⟨areaIndex (0, 2, 6), true, ((mkRat (157621) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [105, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (201437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [46, 25, 9, 5, 105, 106], ⟨areaIndex (0, 5, 6), true, ((mkRat (13011) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [28, 5, 107], ⟨areaIndex (0, 2, 6), true, ((mkRat (31611) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 106, 108, 9, 46], ⟨areaIndex (0, 5, 6), true, ((mkRat (130329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 104, 36, 96, 89], ⟨areaIndex (4, 8, 9), true, ((mkRat (28409) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [8, 42, 12, 36, 9, 110, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (118917) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [28, 5, 109], ⟨areaIndex (0, 2, 6), true, ((mkRat (316329) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [112, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (50533) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [46, 25, 9, 5, 112, 113], ⟨areaIndex (0, 5, 6), true, ((mkRat (130559) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [28, 5, 114], ⟨areaIndex (0, 2, 6), true, ((mkRat (316559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 113, 115, 9, 46], ⟨areaIndex (0, 5, 6), true, ((mkRat (130617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [31, 111, 36, 96, 89], ⟨areaIndex (4, 8, 9), true, ((mkRat (142051) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [28, 5, 116], ⟨areaIndex (0, 2, 6), true, ((mkRat (316617) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 36, 117], ⟨areaIndex (3, 4, 8), true, ((mkRat (328051) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [118, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (50579) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 4, 1, 6, 3) true)) ⟨areaIndex (3, 4, 8), areaIndex (3, 6, 8), areaIndex (4, 6, 8), (mkRat (1023) 1000)⟩, [119, 88], ⟨areaIndex (4, 6, 8), true, ((mkRat (192843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [46, 25, 9, 5, 118, 120], ⟨areaIndex (0, 5, 6), true, ((mkRat (65339) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [28, 5, 122], ⟨areaIndex (0, 2, 6), true, ((mkRat (158339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 120, 123, 9, 46], ⟨areaIndex (0, 5, 6), true, ((mkRat (130693) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [28, 5, 124], ⟨areaIndex (0, 2, 6), true, ((mkRat (316693) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [125, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (50591) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [46, 25, 9, 5, 125, 126], ⟨areaIndex (0, 5, 6), true, ((mkRat (130709) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [28, 5, 127], ⟨areaIndex (0, 2, 6), true, ((mkRat (316709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 126, 128, 9, 46], ⟨areaIndex (0, 5, 6), true, ((mkRat (130713) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [28, 5, 129], ⟨areaIndex (0, 2, 6), true, ((mkRat (316713) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [130, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (202377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [46, 25, 9, 5, 130, 131], ⟨areaIndex (0, 5, 6), true, ((mkRat (130717) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [28, 5, 132], ⟨areaIndex (0, 2, 6), true, ((mkRat (316717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 131, 133, 9, 46], ⟨areaIndex (0, 5, 6), true, ((mkRat (65359) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [28, 5, 134], ⟨areaIndex (0, 2, 6), true, ((mkRat (158359) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [135, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (10119) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [46, 25, 9, 5, 135, 136], ⟨areaIndex (0, 5, 6), true, ((mkRat (130719) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [28, 5, 137], ⟨areaIndex (0, 2, 6), true, ((mkRat (316719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 136, 138, 9, 46], ⟨areaIndex (0, 5, 6), true, ((mkRat (817) 6250))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [28, 5, 139], ⟨areaIndex (0, 2, 6), true, ((mkRat (3959) 12500))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-279) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 11 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 35 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 29 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 119 (3, 4, 8) false, [((mkRat (-1328051) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 39 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 22 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 5 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 77 (3, 4, 6) true, [((mkRat (43097) 50000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 140 (0, 2, 6) true, [((mkRat (-3959) 12500), []), (1, [1, 7])]⟩,
    ⟨.endpoint 121 (4, 6, 8) true, [((mkRat (-192843) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 87 (0, 1, 6) false, [((mkRat (-246171) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 117 (4, 8, 9) false, [((mkRat (-142051) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 31 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 36 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 37 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 40 (5, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 11]), (1, [5, 6]), (-1, [5, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 9 (0, 3, 5) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 96 (0, 4, 9) false, [((mkRat (-64031) 125000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 101 (3, 5, 8) false, [((mkRat (-311347) 1000000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 33 (3, 6, 8) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 19 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 42 (5, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [4, 13]), (1, [5, 10]), (-1, [5, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [1, 2]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [9] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 10]), (-1, [4, 11]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 43 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩],
    [⟨0, 1, true, ((mkRat (350743) 500000))⟩,
    ⟨0, 2, true, ((mkRat (75117) 250000))⟩,
    ⟨1, 11, true, ((mkRat (843861) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (25039) 250000))⟩,
    ⟨3, 10, false, ((mkRat (418933) 500000))⟩,
    ⟨4, 9, true, ((mkRat (610521) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (569113) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (174787) 200000))⟩,
    ⟨7, 0, false, ((mkRat (1449) 1600))⟩,
    ⟨8, 4, false, ((mkRat (90407) 125000))⟩,
    ⟨9, 5, true, ((mkRat (25039) 250000))⟩,
    ⟨10, 7, false, ((mkRat (788789) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (34109) 100000))⟩,
    ⟨12, 7, false, ((mkRat (738593) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (16989) 62500))⟩,
    ⟨14, 13, false, ((mkRat (201861) 250000))⟩,
    ⟨15, 12, true, ((mkRat (120199) 250000))⟩,
    ⟨15, 13, true, ((mkRat (55087) 100000))⟩,
    ⟨16, 12, false, ((mkRat (404509) 500000))⟩,
    ⟨17, 6, true, ((mkRat (156893) 500000))⟩,
    ⟨18, 6, false, ((mkRat (701221) 1000000))⟩,
    ⟨19, 4, true, ((mkRat (485649) 1000000))⟩,
    ⟨19, 5, false, ((mkRat (194659) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (28371) 50000))⟩,
    ⟨21, 4, false, ((mkRat (34797) 50000))⟩,
    ⟨22, 6, false, ((mkRat (591747) 1000000))⟩,
    ⟨23, 7, false, ((mkRat (326627) 500000))⟩,
    ⟨24, 12, true, ((mkRat (126161) 200000))⟩,
    ⟨25, 0, true, ((mkRat (350743) 500000))⟩,
    ⟨25, 1, false, ((mkRat (1449) 1600))⟩,
    ⟨26, 2, false, ((mkRat (397669) 1000000))⟩,
    ⟨26, 3, false, ((mkRat (225191) 1000000))⟩,
    ⟨27, 11, true, ((mkRat (888157) 1000000))⟩,
    ⟨28, 4, false, ((mkRat (651117) 1000000))⟩,
    ⟨29, 8, true, ((mkRat (24101) 31250))⟩,
    ⟨0, 1, true, ((mkRat (175397) 250000))⟩,
    ⟨0, 2, true, ((mkRat (154037) 500000))⟩,
    ⟨2, 3, true, ((mkRat (102691) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (835649) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (619003) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (576803) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (873117) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (888913) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (102691) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (13989) 40000))⟩,
    ⟨30, 8, true, ((mkRat (399563) 500000))⟩,
    ⟨14, 13, false, ((mkRat (161239) 200000))⟩,
    ⟨15, 13, true, ((mkRat (111797) 200000))⟩,
    ⟨16, 12, false, ((mkRat (161199) 200000))⟩,
    ⟨17, 6, true, ((mkRat (4429) 12500))⟩,
    ⟨19, 4, true, ((mkRat (98419) 200000))⟩,
    ⟨19, 5, false, ((mkRat (16593) 100000))⟩,
    ⟨22, 6, false, ((mkRat (117377) 200000))⟩,
    ⟨23, 7, false, ((mkRat (19433) 31250))⟩,
    ⟨24, 12, true, ((mkRat (638813) 1000000))⟩,
    ⟨25, 0, true, ((mkRat (175397) 250000))⟩,
    ⟨25, 1, false, ((mkRat (888913) 1000000))⟩,
    ⟨26, 2, false, ((mkRat (6187) 15625))⟩,
    ⟨26, 3, false, ((mkRat (108337) 500000))⟩,
    ⟨27, 10, false, ((mkRat (833409) 1000000))⟩,
    ⟨27, 11, true, ((mkRat (112299) 125000))⟩,
    ⟨28, 4, false, ((mkRat (128507) 200000))⟩,
    ⟨0, 1, true, ((mkRat (352301) 500000))⟩,
    ⟨0, 2, true, ((mkRat (156933) 500000))⟩,
    ⟨2, 3, true, ((mkRat (52311) 500000))⟩,
    ⟨4, 9, true, ((mkRat (312733) 500000))⟩,
    ⟨5, 10, true, ((mkRat (582737) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (872391) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (443489) 500000))⟩,
    ⟨9, 5, true, ((mkRat (52311) 500000))⟩,
    ⟨11, 7, true, ((mkRat (3563) 10000))⟩,
    ⟨30, 8, true, ((mkRat (809839) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (402543) 500000))⟩,
    ⟨15, 13, true, ((mkRat (354) 625))⟩,
    ⟨16, 12, false, ((mkRat (100393) 125000))⟩,
    ⟨17, 6, true, ((mkRat (372129) 1000000))⟩,
    ⟨19, 4, true, ((mkRat (99817) 200000))⟩,
    ⟨19, 5, false, ((mkRat (10089) 62500))⟩,
    ⟨22, 6, false, ((mkRat (18221) 31250))⟩,
    ⟨23, 7, false, ((mkRat (611259) 1000000))⟩,
    ⟨24, 12, true, ((mkRat (323047) 500000))⟩,
    ⟨25, 0, true, ((mkRat (352301) 500000))⟩,
    ⟨25, 1, false, ((mkRat (443489) 500000))⟩,
    ⟨26, 2, false, ((mkRat (78933) 200000))⟩,
    ⟨26, 3, false, ((mkRat (105031) 500000))⟩,
    ⟨27, 10, false, ((mkRat (831291) 1000000))⟩,
    ⟨27, 11, true, ((mkRat (56369) 62500))⟩,
    ⟨28, 4, false, ((mkRat (639243) 1000000))⟩],
    [((mkRat (352301) 500000), (mkRat (443489) 500000)), ((mkRat (352301) 500000), (mkRat (443489) 500000)), ((mkRat (156933) 500000), (mkRat (78933) 200000)), ((mkRat (52311) 500000), (mkRat (105031) 500000)), ((mkRat (99817) 200000), (mkRat (639243) 1000000)), ((mkRat (52311) 500000), (mkRat (10089) 62500)), ((mkRat (372129) 1000000), (mkRat (18221) 31250)), ((mkRat (3563) 10000), (mkRat (611259) 1000000)), ((mkRat (809839) 1000000), 1), ((mkRat (312733) 500000), (mkRat (872391) 1000000)), ((mkRat (582737) 1000000), (mkRat (831291) 1000000)), ((mkRat (56369) 62500), 1), ((mkRat (323047) 500000), (mkRat (100393) 125000)), ((mkRat (354) 625), (mkRat (402543) 500000))]⟩⟩

def bittt_node_rpmpmmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-788636807) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-6235679331) 25000000000)),
    .box (0, 4, 5) false ((mkRat (-14536748491) 31250000000)),
    .box (0, 4, 6) false ((mkRat (-121863355971) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-119244006167) 250000000000)),
    .box (0, 5, 7) true ((mkRat (-15073669861) 100000000000)),
    .box (0, 5, 8) true ((mkRat (-9873013733) 31250000000)),
    .box (0, 5, 9) true ((mkRat (-298896537) 1953125000)),
    .box (0, 8, 9) false ((mkRat (1730919661) 20000000000)),
    .box (1, 2, 9) true ((mkRat (-36090691331) 125000000000)),
    .box (1, 3, 5) false ((mkRat (-18337671697) 62500000000)),
    .box (1, 3, 9) true ((mkRat (1248762289) 500000000000)),
    .box (1, 5, 6) true ((mkRat (2163516009) 31250000000)),
    .box (1, 5, 7) true ((mkRat (-194649797147) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-51875048357) 125000000000)),
    .box (1, 5, 9) true ((mkRat (-131299692823) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-5890163197) 200000000000)),
    .box (1, 6, 8) true ((mkRat (-127816215749) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (10136682151) 500000000000)),
    .box (1, 8, 9) false ((mkRat (-5493024193) 125000000000)),
    .box (2, 4, 5) true ((mkRat (24603259) 781250000)),
    .box (2, 4, 9) false ((mkRat (-22268941) 156250000)),
    .box (2, 5, 6) false ((mkRat (7595427463) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-12972484427) 250000000000)),
    .box (2, 5, 8) false ((mkRat (-1227362743) 31250000000)),
    .box (2, 5, 9) false ((mkRat (-430855347) 15625000000)),
    .box (2, 6, 7) false ((mkRat (-709430163) 6250000000)),
    .box (2, 6, 8) false ((mkRat (-7023463017) 200000000000)),
    .box (2, 6, 9) false ((mkRat (-6222461361) 250000000000)),
    .box (2, 7, 9) true ((mkRat (13180458561) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-183973686017) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-13896242237) 62500000000)),
    .box (3, 5, 9) false ((mkRat (-107869493691) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-24215682381) 200000000000)),
    .box (3, 6, 9) false ((mkRat (1263196521) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-171107860449) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-2805517013) 15625000000)),
    .box (4, 6, 7) true ((mkRat (-93452983417) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (-94888961) 31250000000)),
    .box (5, 6, 7) false ((mkRat (-33860443) 40000000000)),
    .box (5, 7, 9) true ((mkRat (90328003149) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (38506078423) 500000000000)),
    .capacity ⟨(0, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (289137944793) 500000000000)),
    .capacity ⟨(0, 7, 8), [6], 9, ((0, 7, 9), false)⟩ true ((mkRat (317758909779) 500000000000)),
    .capacity ⟨(1, 3, 8), [9], 6, ((1, 3, 6), false)⟩ true ((mkRat (38763332511) 62500000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), false),
    .plucker ⟨7, 0, 1, 2, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), false)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (352301) 500000))),
    (.floor (0, 1, 7) false, ((mkRat (285307089539) 500000000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (91709588077) 100000000000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (313291400879) 500000000000))),
    (.floor (0, 5, 9) true, ((mkRat (298896537) 1953125000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (11188367631) 31250000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (82264385343) 500000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.floor (1, 4, 5) false, ((mkRat (66158247729) 500000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (183973686017) 500000000000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.floor (3, 5, 9) false, ((mkRat (107869493691) 1000000000000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 5) false .box, ((mkRat (283497238827) 500000000000))),
    (.cap (0, 5, 7) true .box, ((mkRat (94588572831) 200000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (438349985313) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (22341) 40000))),
    (.cap (3, 4, 7) false .box, ((mkRat (10001819949) 20000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (249296153823) 500000000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (14027266011) 40000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (751364733917) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (325321717941) 500000000000)))], #[⟨.relation (.fan (0, 5, 7) 9), [8, 7, 29], ⟨areaIndex (0, 5, 7), true, ((mkRat (67807) 200000))⟩⟩,
    ⟨.relation (.fan (0, 5, 7) 9), [33, 8, 29], ⟨areaIndex (0, 5, 9), false, ((mkRat (286943) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [36, 20, 23], ⟨areaIndex (4, 7, 9), false, ((mkRat (314091) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [24, 21, 30], ⟨areaIndex (3, 5, 8), true, ((mkRat (293869) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [38, 22, 31], ⟨areaIndex (3, 7, 9), false, ((mkRat (82341) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [39, 25, 28], ⟨areaIndex (4, 6, 7), false, ((mkRat (75873) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 5, 7⟩), [9, 17, 10, 13, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (78253) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [20, 5, 24, 4, 37], ⟨areaIndex (0, 3, 9), true, ((mkRat (300509) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [20, 44, 19, 24, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (24689) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [27, 14, 26, 15, 40], ⟨areaIndex (1, 4, 7), true, ((mkRat (118109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 7⟩), [10, 41, 17, 2, 32], ⟨areaIndex (2, 5, 7), true, ((mkRat (169441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 5, 9⟩), [17, 8, 1, 29, 33], ⟨areaIndex (1, 7, 9), true, ((mkRat (9947) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 5, 9⟩), [51, 8, 3, 29, 33], ⟨areaIndex (2, 7, 9), true, ((mkRat (169787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 9⟩), [26, 8, 6, 29, 43], ⟨areaIndex (0, 5, 7), true, ((mkRat (195507) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 5, 7⟩), [49, 8, 48, 29, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (68703) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 5, 7⟩), [45, 42, 49, 8, 29], ⟨areaIndex (0, 3, 9), false, ((mkRat (384667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [20, 52, 55, 16, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (22863) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 9), [54, 57, 29, 0, 8, 47, 42], ⟨areaIndex (1, 3, 7), true, ((mkRat (48559) 100000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [25, 58, 28, 11, 26, 12, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (410173) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [4, 52, 20, 1, 48, 50, 35], ⟨areaIndex (0, 4, 9), true, ((mkRat (566883) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [4, 53, 20, 3, 60, 18, 56], ⟨areaIndex (2, 4, 7), true, ((mkRat (354817) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 5), [11, 51, 14, 18, 59, 61, 34], ⟨areaIndex (3, 4, 5), true, ((mkRat (94461) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [42, 36, 29, 4, 8, 62, 20], ⟨areaIndex (0, 5, 7), false, ((mkRat (124023) 500000))⟩⟩]⟩, .interval 54 63⟩

def bittt_node_rpmpmmmmpStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]

def bittt_node_rpmpmmmmpStage0Facts0 : List SFact := (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpmmmmpStage0SignData1 : List SignStep := (bittt_node_rpmpmmmmpStage0.signs.drop 0).take 8
def bittt_node_rpmpmmmmpStage0Facts1 : List SFact := bittt_node_rpmpmmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmpStage0Facts0
theorem bittt_node_rpmpmmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts0 bittt_node_rpmpmmmmpStage0SignData1 = some bittt_node_rpmpmmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0SignData2 : List SignStep := (bittt_node_rpmpmmmmpStage0.signs.drop 8).take 8
def bittt_node_rpmpmmmmpStage0Facts2 : List SFact := bittt_node_rpmpmmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmpStage0Facts1
theorem bittt_node_rpmpmmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts1 bittt_node_rpmpmmmmpStage0SignData2 = some bittt_node_rpmpmmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0SignData3 : List SignStep := (bittt_node_rpmpmmmmpStage0.signs.drop 16).take 8
def bittt_node_rpmpmmmmpStage0Facts3 : List SFact := bittt_node_rpmpmmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmpStage0Facts2
theorem bittt_node_rpmpmmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts2 bittt_node_rpmpmmmmpStage0SignData3 = some bittt_node_rpmpmmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0SignData4 : List SignStep := (bittt_node_rpmpmmmmpStage0.signs.drop 24).take 8
def bittt_node_rpmpmmmmpStage0Facts4 : List SFact := bittt_node_rpmpmmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmpStage0Facts3
theorem bittt_node_rpmpmmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts3 bittt_node_rpmpmmmmpStage0SignData4 = some bittt_node_rpmpmmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0SignData5 : List SignStep := (bittt_node_rpmpmmmmpStage0.signs.drop 32).take 3
def bittt_node_rpmpmmmmpStage0Facts5 : List SFact := bittt_node_rpmpmmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmpStage0Facts4
theorem bittt_node_rpmpmmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts4 bittt_node_rpmpmmmmpStage0SignData5 = some bittt_node_rpmpmmmmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts0 bittt_node_rpmpmmmmpStage0.signs = some bittt_node_rpmpmmmmpStage0Facts5 := by
  let chunks := bittt_node_rpmpmmmmpStage0SignData1 ++ (bittt_node_rpmpmmmmpStage0SignData2 ++ (bittt_node_rpmpmmmmpStage0SignData3 ++ (bittt_node_rpmpmmmmpStage0SignData4 ++ (bittt_node_rpmpmmmmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts0 steps = some bittt_node_rpmpmmmmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmmmpStage0Signs4_checked (bittt_node_rpmpmmmmpStage0Signs5_checked)))))

theorem bittt_node_rpmpmmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmmmpStage0.area.seeds (40,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Seeds_checked : bittt_node_rpmpmmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmpStage0Seeds0_checked, bittt_node_rpmpmmmmpStage0Seeds1_checked, bittt_node_rpmpmmmmpStage0Seeds2_checked, bittt_node_rpmpmmmmpStage0Seeds3_checked, bittt_node_rpmpmmmmpStage0Seeds4_checked, bittt_node_rpmpmmmmpStage0Seeds5_checked]

def bittt_node_rpmpmmmmpStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (307607) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (279) 1000))⟩,
    ⟨24, true, ((mkRat (307607) 1000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨234, false, ((mkRat (176582786893) 226750000000))⟩,
    ⟨345, false, ((mkRat (183395967079) 226750000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨458, false, ((mkRat (357881339) 500000000))⟩,
    ⟨25, false, ((mkRat (108211) 500000))⟩,
    ⟨15, true, ((mkRat (27113) 200000))⟩,
    ⟨45, true, ((mkRat (66191) 250000))⟩,
    ⟨37, true, ((mkRat (200037) 1000000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨46, true, ((mkRat (126807) 1000000))⟩,
    ⟨245, true, ((mkRat (24571) 250000))⟩,
    ⟨12, true, ((mkRat (64313) 200000))⟩,
    ⟨24, true, ((mkRat (28503) 62500))⟩,
    ⟨36, true, ((mkRat (5289) 31250))⟩,
    ⟨13, true, ((mkRat (28503) 62500))⟩,
    ⟨15, true, ((mkRat (179707) 1000000))⟩,
    ⟨45, true, ((mkRat (299069) 1000000))⟩,
    ⟨56, true, ((mkRat (10359) 100000))⟩,
    ⟨345, false, ((mkRat (356559) 500000))⟩,
    ⟨357, true, ((mkRat (60409) 500000))⟩,
    ⟨356, true, ((mkRat (114631) 1000000))⟩,
    ⟨459, false, ((mkRat (31121) 50000))⟩,
    ⟨367, true, ((mkRat (124947) 1000000))⟩,
    ⟨12, true, ((mkRat (365707) 1000000))⟩,
    ⟨24, true, ((mkRat (490353) 1000000))⟩,
    ⟨26, true, ((mkRat (28959) 100000))⟩,
    ⟨345, true, ((mkRat (300631) 1000000))⟩,
    ⟨15, true, ((mkRat (47477) 250000))⟩,
    ⟨45, true, ((mkRat (306997) 1000000))⟩,
    ⟨56, true, ((mkRat (106037) 1000000))⟩,
    ⟨46, true, ((mkRat (14933) 100000))⟩,
    ⟨12, true, ((mkRat (93977) 250000))⟩,
    ⟨24, true, ((mkRat (498281) 1000000))⟩,
    ⟨26, true, ((mkRat (292037) 1000000))⟩,
    ⟨36, true, ((mkRat (177157) 1000000))⟩,
    ⟨13, true, ((mkRat (498281) 1000000))⟩,
    ⟨15, true, ((mkRat (101013) 500000))⟩,
    ⟨45, true, ((mkRat (308829) 1000000))⟩,
    ⟨56, true, ((mkRat (108431) 1000000))⟩,
    ⟨356, true, ((mkRat (117371) 1000000))⟩,
    ⟨12, true, ((mkRat (194013) 500000))⟩,
    ⟨24, true, ((mkRat (500113) 1000000))⟩,
    ⟨26, true, ((mkRat (294431) 1000000))⟩,
    ⟨345, true, ((mkRat (303371) 1000000))⟩,
    ⟨15, true, ((mkRat (102413) 500000))⟩,
    ⟨45, true, ((mkRat (77313) 250000))⟩,
    ⟨56, true, ((mkRat (13623) 125000))⟩,
    ⟨46, true, ((mkRat (18703) 125000))⟩,
    ⟨12, true, ((mkRat (195413) 500000))⟩,
    ⟨24, true, ((mkRat (62567) 125000))⟩,
    ⟨26, true, ((mkRat (36873) 125000))⟩,
    ⟨36, true, ((mkRat (35789) 200000))⟩,
    ⟨13, true, ((mkRat (62567) 125000))⟩,
    ⟨15, true, ((mkRat (102997) 500000))⟩,
    ⟨45, true, ((mkRat (6187) 20000))⟩,
    ⟨56, true, ((mkRat (4381) 40000))⟩,
    ⟨356, true, ((mkRat (29411) 250000))⟩,
    ⟨12, true, ((mkRat (195997) 500000))⟩,
    ⟨24, true, ((mkRat (250317) 500000))⟩,
    ⟨26, true, ((mkRat (11821) 40000))⟩,
    ⟨345, true, ((mkRat (75911) 250000))⟩,
    ⟨15, true, ((mkRat (25783) 125000))⟩,
    ⟨45, true, ((mkRat (309373) 1000000))⟩,
    ⟨56, true, ((mkRat (2193) 20000))⟩,
    ⟨46, true, ((mkRat (3741) 25000))⟩,
    ⟨12, true, ((mkRat (49033) 125000))⟩,
    ⟨24, true, ((mkRat (500657) 1000000))⟩,
    ⟨26, true, ((mkRat (5913) 20000))⟩,
    ⟨36, true, ((mkRat (179349) 1000000))⟩,
    ⟨13, true, ((mkRat (500657) 1000000))⟩,
    ⟨15, true, ((mkRat (41271) 200000))⟩,
    ⟨45, true, ((mkRat (154689) 500000))⟩,
    ⟨56, true, ((mkRat (27443) 250000))⟩,
    ⟨356, true, ((mkRat (117671) 1000000))⟩,
    ⟨12, true, ((mkRat (78471) 200000))⟩,
    ⟨24, true, ((mkRat (250331) 500000))⟩,
    ⟨26, true, ((mkRat (73943) 250000))⟩,
    ⟨345, true, ((mkRat (303671) 1000000))⟩,
    ⟨15, true, ((mkRat (25797) 125000))⟩,
    ⟨45, true, ((mkRat (309379) 1000000))⟩,
    ⟨56, true, ((mkRat (109801) 1000000))⟩,
    ⟨12, true, ((mkRat (49047) 125000))⟩,
    ⟨24, true, ((mkRat (500663) 1000000))⟩,
    ⟨26, true, ((mkRat (295801) 1000000))⟩,
    ⟨36, true, ((mkRat (2243) 12500))⟩,
    ⟨13, true, ((mkRat (500663) 1000000))⟩,
    ⟨15, true, ((mkRat (103191) 500000))⟩,
    ⟨56, true, ((mkRat (27457) 250000))⟩,
    ⟨356, true, ((mkRat (58837) 500000))⟩,
    ⟨16, true, ((mkRat (160951) 1000000))⟩,
    ⟨12, true, ((mkRat (196191) 500000))⟩,
    ⟨26, true, ((mkRat (73957) 250000))⟩,
    ⟨15, true, ((mkRat (206383) 1000000))⟩,
    ⟨56, true, ((mkRat (54917) 500000))⟩,
    ⟨12, true, ((mkRat (392383) 1000000))⟩,
    ⟨26, true, ((mkRat (147917) 500000))⟩,
    ⟨36, true, ((mkRat (8973) 50000))⟩,
    ⟨56, true, ((mkRat (1373) 12500))⟩,
    ⟨26, true, ((mkRat (1849) 6250))⟩,
    ⟨56, true, ((mkRat (54921) 500000))⟩,
    ⟨26, true, ((mkRat (147921) 500000))⟩,
    ⟨36, true, ((mkRat (35893) 200000))⟩,
    ⟨56, true, ((mkRat (27461) 250000))⟩,
    ⟨26, true, ((mkRat (73961) 250000))⟩]
theorem bittt_node_rpmpmmmmpStage0Records_eq : bittt_node_rpmpmmmmpStage0Records = bittt_node_rpmpmmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmmmpStage0Area0_checked :
    bittt_node_rpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 bittt_node_rpmpmmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Area1_checked :
    bittt_node_rpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 bittt_node_rpmpmmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Area2_checked :
    bittt_node_rpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 bittt_node_rpmpmmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Area3_checked :
    bittt_node_rpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 bittt_node_rpmpmmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Area4_checked :
    bittt_node_rpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 bittt_node_rpmpmmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Area5_checked :
    bittt_node_rpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 bittt_node_rpmpmmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Area6_checked :
    bittt_node_rpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 bittt_node_rpmpmmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Area7_checked :
    bittt_node_rpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 bittt_node_rpmpmmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Area8_checked :
    bittt_node_rpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 bittt_node_rpmpmmmmpStage0Records (96,4) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Area_checked :
    bittt_node_rpmpmmmmpStage0.area.check .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 4)] bittt_node_rpmpmmmmpStage0Records_eq (by decide +kernel) bittt_node_rpmpmmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmpStage0Area0_checked, bittt_node_rpmpmmmmpStage0Area1_checked, bittt_node_rpmpmmmmpStage0Area2_checked, bittt_node_rpmpmmmmpStage0Area3_checked, bittt_node_rpmpmmmmpStage0Area4_checked, bittt_node_rpmpmmmmpStage0Area5_checked, bittt_node_rpmpmmmmpStage0Area6_checked, bittt_node_rpmpmmmmpStage0Area7_checked, bittt_node_rpmpmmmmpStage0Area8_checked]

theorem bittt_node_rpmpmmmmpStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 bittt_node_rpmpmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 bittt_node_rpmpmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 bittt_node_rpmpmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmmmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 bittt_node_rpmpmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Factors4_checked :
    (listSlice bittt_node_rpmpmmmmpStage0.coordinate.factors (32,1)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 bittt_node_rpmpmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Factors_checked : bittt_node_rpmpmmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 bittt_node_rpmpmmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmpStage0Factors0_checked, bittt_node_rpmpmmmmpStage0Factors1_checked, bittt_node_rpmpmmmmpStage0Factors2_checked, bittt_node_rpmpmmmmpStage0Factors3_checked, bittt_node_rpmpmmmmpStage0Factors4_checked]

def bittt_node_rpmpmmmmpStage0CutData1 : List Cut := (bittt_node_rpmpmmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmmmpStage0CutBox1 : Box := [((mkRat (392383) 1000000), 1), ((mkRat (347) 500), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (347) 500), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0CutData1 = some bittt_node_rpmpmmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0CutData2 : List Cut := (bittt_node_rpmpmmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmmmpStage0CutBox2 : Box := [((mkRat (500663) 1000000), 1), ((mkRat (347) 500), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (845813) 1000000)), ((mkRat (347) 500), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0CutBox1 bittt_node_rpmpmmmmpStage0CutData2 = some bittt_node_rpmpmmmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0CutData3 : List Cut := (bittt_node_rpmpmmmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmmmpStage0CutBox3 : Box := [((mkRat (500663) 1000000), 1), ((mkRat (347) 500), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (206383) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (38981) 125000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (28367) 40000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmmmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0CutBox2 bittt_node_rpmpmmmmpStage0CutData3 = some bittt_node_rpmpmmmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0CutData4 : List Cut := (bittt_node_rpmpmmmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmmmpStage0CutBox4 : Box := [((mkRat (500663) 1000000), 1), ((mkRat (347) 500), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (206383) 1000000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (38981) 125000)), ((mkRat (160951) 1000000), (mkRat (820013) 1000000)), ((mkRat (73961) 250000), (mkRat (907) 1000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (28367) 40000), 1), ((mkRat (404259) 1000000), (mkRat (873651) 1000000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmmmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0CutBox3 bittt_node_rpmpmmmmpStage0CutData4 = some bittt_node_rpmpmmmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0CutData5 : List Cut := (bittt_node_rpmpmmmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmmmpStage0CutBox5 : Box := [((mkRat (500663) 1000000), 1), ((mkRat (347) 500), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (38981) 125000)), ((mkRat (207161) 1000000), (mkRat (820013) 1000000)), ((mkRat (73961) 250000), (mkRat (907) 1000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (28367) 40000), 1), ((mkRat (404259) 1000000), (mkRat (827607) 1000000)), ((mkRat (240987) 500000), (mkRat (85507) 100000))]
theorem bittt_node_rpmpmmmmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0CutBox4 bittt_node_rpmpmmmmpStage0CutData5 = some bittt_node_rpmpmmmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0CutData6 : List Cut := (bittt_node_rpmpmmmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmmmpStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (234993) 1000000), (mkRat (820013) 1000000)), ((mkRat (73961) 250000), (mkRat (907) 1000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (28367) 40000), 1), ((mkRat (229801) 500000), (mkRat (827607) 1000000)), ((mkRat (240987) 500000), (mkRat (85507) 100000))]
theorem bittt_node_rpmpmmmmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0CutBox5 bittt_node_rpmpmmmmpStage0CutData6 = some bittt_node_rpmpmmmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0CutData7 : List Cut := (bittt_node_rpmpmmmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmmmpStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (185869) 200000)), ((mkRat (347) 500), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (234993) 1000000), (mkRat (820013) 1000000)), ((mkRat (73961) 250000), (mkRat (907) 1000)), ((mkRat (185541) 250000), 1), ((mkRat (586607) 1000000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (795039) 1000000), 1), ((mkRat (229801) 500000), (mkRat (827607) 1000000)), ((mkRat (240987) 500000), (mkRat (85507) 100000))]
theorem bittt_node_rpmpmmmmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0CutBox6 bittt_node_rpmpmmmmpStage0CutData7 = some bittt_node_rpmpmmmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0CutData8 : List Cut := (bittt_node_rpmpmmmmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmmmpStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (185869) 200000)), ((mkRat (347) 500), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (234993) 1000000), (mkRat (397143) 500000)), ((mkRat (73961) 250000), (mkRat (438111) 500000)), ((mkRat (185541) 250000), 1), ((mkRat (586607) 1000000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (795039) 1000000), 1), ((mkRat (229801) 500000), (mkRat (827607) 1000000)), ((mkRat (20743) 40000), (mkRat (169487) 200000))]
theorem bittt_node_rpmpmmmmpStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0CutBox7 bittt_node_rpmpmmmmpStage0CutData8 = some bittt_node_rpmpmmmmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0CutData9 : List Cut := (bittt_node_rpmpmmmmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmmmpStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (185869) 200000)), ((mkRat (347) 500), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (1537) 6250), (mkRat (756063) 1000000)), ((mkRat (73961) 250000), (mkRat (83983) 100000)), ((mkRat (185541) 250000), 1), ((mkRat (586607) 1000000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (795039) 1000000), 1), ((mkRat (46271) 100000), (mkRat (819291) 1000000)), ((mkRat (20743) 40000), (mkRat (169487) 200000))]
theorem bittt_node_rpmpmmmmpStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0CutBox8 bittt_node_rpmpmmmmpStage0CutData9 = some bittt_node_rpmpmmmmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0CutData10 : List Cut := (bittt_node_rpmpmmmmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmmmpStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (185869) 200000)), ((mkRat (347) 500), (mkRat (185869) 200000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (10007) 100000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (1537) 6250), (mkRat (756063) 1000000)), ((mkRat (73961) 250000), (mkRat (83983) 100000)), ((mkRat (185617) 250000), 1), ((mkRat (586607) 1000000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (795281) 1000000), 1), ((mkRat (46271) 100000), (mkRat (819291) 1000000)), ((mkRat (20743) 40000), (mkRat (169487) 200000))]
theorem bittt_node_rpmpmmmmpStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0CutBox9 bittt_node_rpmpmmmmpStage0CutData10 = some bittt_node_rpmpmmmmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0CutData11 : List Cut := (bittt_node_rpmpmmmmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmmmpStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (18571) 20000)), ((mkRat (347) 500), (mkRat (185869) 200000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (10007) 100000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (1537) 6250), (mkRat (756063) 1000000)), ((mkRat (73961) 250000), (mkRat (83983) 100000)), ((mkRat (185617) 250000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (795281) 1000000), 1), ((mkRat (46271) 100000), (mkRat (819291) 1000000)), ((mkRat (20743) 40000), (mkRat (169487) 200000))]
theorem bittt_node_rpmpmmmmpStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0CutBox10 bittt_node_rpmpmmmmpStage0CutData11 = some bittt_node_rpmpmmmmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0CutData12 : List Cut := (bittt_node_rpmpmmmmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmmmpStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (18571) 20000)), ((mkRat (347) 500), (mkRat (185869) 200000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (10007) 100000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (73611) 100000)), ((mkRat (10007) 100000), (mkRat (108211) 500000)), ((mkRat (1537) 6250), (mkRat (756063) 1000000)), ((mkRat (4974) 15625), (mkRat (83983) 100000)), ((mkRat (185617) 250000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (795281) 1000000), 1), ((mkRat (46271) 100000), (mkRat (819291) 1000000)), ((mkRat (68009) 125000), (mkRat (105739) 125000))]
theorem bittt_node_rpmpmmmmpStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0CutBox11 bittt_node_rpmpmmmmpStage0CutData12 = some bittt_node_rpmpmmmmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0CutData13 : List Cut := (bittt_node_rpmpmmmmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmmmpStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (18571) 20000)), ((mkRat (347) 500), (mkRat (185869) 200000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (10007) 100000), (mkRat (248261) 1000000)), ((mkRat (47977) 100000), (mkRat (73611) 100000)), ((mkRat (10007) 100000), (mkRat (203227) 1000000)), ((mkRat (267863) 1000000), (mkRat (728889) 1000000)), ((mkRat (4974) 15625), (mkRat (83983) 100000)), ((mkRat (185617) 250000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (795281) 1000000), 1), ((mkRat (46271) 100000), (mkRat (20271) 25000)), ((mkRat (68009) 125000), (mkRat (105739) 125000))]
theorem bittt_node_rpmpmmmmpStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0CutBox12 bittt_node_rpmpmmmmpStage0CutData13 = some bittt_node_rpmpmmmmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0CutData14 : List Cut := (bittt_node_rpmpmmmmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmmmpStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (18571) 20000)), ((mkRat (347) 500), (mkRat (18571) 20000)), ((mkRat (300211) 1000000), (mkRat (397727) 1000000)), ((mkRat (10007) 100000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (73611) 100000)), ((mkRat (10007) 100000), (mkRat (203227) 1000000)), ((mkRat (267863) 1000000), (mkRat (728889) 1000000)), ((mkRat (4974) 15625), (mkRat (832781) 1000000)), ((mkRat (185617) 250000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (795281) 1000000), 1), ((mkRat (475107) 1000000), (mkRat (20271) 25000)), ((mkRat (68009) 125000), (mkRat (105739) 125000))]
theorem bittt_node_rpmpmmmmpStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0CutBox13 bittt_node_rpmpmmmmpStage0CutData14 = some bittt_node_rpmpmmmmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage0CutData15 : List Cut := (bittt_node_rpmpmmmmpStage0.coordinate.updates.drop 70).take 2
def bittt_node_rpmpmmmmpStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (18571) 20000)), ((mkRat (347) 500), (mkRat (18571) 20000)), ((mkRat (300211) 1000000), (mkRat (397727) 1000000)), ((mkRat (10007) 100000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (73611) 100000)), ((mkRat (10007) 100000), (mkRat (203227) 1000000)), ((mkRat (267863) 1000000), (mkRat (728889) 1000000)), ((mkRat (4974) 15625), (mkRat (832781) 1000000)), ((mkRat (770747) 1000000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (205433) 250000), 1), ((mkRat (475107) 1000000), (mkRat (20271) 25000)), ((mkRat (68009) 125000), (mkRat (105739) 125000))]
theorem bittt_node_rpmpmmmmpStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0CutBox14 bittt_node_rpmpmmmmpStage0CutData15 = some bittt_node_rpmpmmmmpStage0CutBox15 := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0.coordinate.updates = some bittt_node_rpmpmmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmmmpStage0CutData1 ++ (bittt_node_rpmpmmmmpStage0CutData2 ++ (bittt_node_rpmpmmmmpStage0CutData3 ++ (bittt_node_rpmpmmmmpStage0CutData4 ++ (bittt_node_rpmpmmmmpStage0CutData5 ++ (bittt_node_rpmpmmmmpStage0CutData6 ++ (bittt_node_rpmpmmmmpStage0CutData7 ++ (bittt_node_rpmpmmmmpStage0CutData8 ++ (bittt_node_rpmpmmmmpStage0CutData9 ++ (bittt_node_rpmpmmmmpStage0CutData10 ++ (bittt_node_rpmpmmmmpStage0CutData11 ++ (bittt_node_rpmpmmmmpStage0CutData12 ++ (bittt_node_rpmpmmmmpStage0CutData13 ++ (bittt_node_rpmpmmmmpStage0CutData14 ++ (bittt_node_rpmpmmmmpStage0CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmmmpStage0CutBox15 = bittt_node_rpmpmmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0Input updates = some bittt_node_rpmpmmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage0Cut14_checked (bittt_node_rpmpmmmmpStage0Cut15_checked))))))))))))))))

theorem bittt_node_rpmpmmmmpStage0Coordinate_checked :
    bittt_node_rpmpmmmmpStage0.coordinate.check .bittt bittt_node_rpmpmmmmpStage0Input bittt_node_rpmpmmmmpStage0Facts5 bittt_node_rpmpmmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmmmpStage0Factors_checked bittt_node_rpmpmmmmpStage0Cuts_checked

theorem bittt_node_rpmpmmmmpStage0_checked : bittt_node_rpmpmmmmpStage0.check .bittt bittt_node_rpmpmmmmpStage0Input (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmmmpStage0Signs_checked bittt_node_rpmpmmmmpStage0Area_checked (bittt_node_rpmpmmmmpStage0Records_eq ▸ bittt_node_rpmpmmmmpStage0Coordinate_checked)

def bittt_node_rpmpmmmmpStage1Input : Box := [((mkRat (347) 500), (mkRat (18571) 20000)), ((mkRat (347) 500), (mkRat (18571) 20000)), ((mkRat (300211) 1000000), (mkRat (397727) 1000000)), ((mkRat (10007) 100000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (73611) 100000)), ((mkRat (10007) 100000), (mkRat (203227) 1000000)), ((mkRat (267863) 1000000), (mkRat (728889) 1000000)), ((mkRat (4974) 15625), (mkRat (832781) 1000000)), ((mkRat (770747) 1000000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (205433) 250000), 1), ((mkRat (475107) 1000000), (mkRat (20271) 25000)), ((mkRat (68009) 125000), (mkRat (105739) 125000))]

def bittt_node_rpmpmmmmpStage1Facts0 : List SFact := (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpmmmmpStage1SignData1 : List SignStep := (bittt_node_rpmpmmmmpStage1.signs.drop 0).take 8
def bittt_node_rpmpmmmmpStage1Facts1 : List SFact := bittt_node_rpmpmmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmpStage1Facts0
theorem bittt_node_rpmpmmmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts0 bittt_node_rpmpmmmmpStage1SignData1 = some bittt_node_rpmpmmmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1SignData2 : List SignStep := (bittt_node_rpmpmmmmpStage1.signs.drop 8).take 8
def bittt_node_rpmpmmmmpStage1Facts2 : List SFact := bittt_node_rpmpmmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmpStage1Facts1
theorem bittt_node_rpmpmmmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts1 bittt_node_rpmpmmmmpStage1SignData2 = some bittt_node_rpmpmmmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1SignData3 : List SignStep := (bittt_node_rpmpmmmmpStage1.signs.drop 16).take 8
def bittt_node_rpmpmmmmpStage1Facts3 : List SFact := bittt_node_rpmpmmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmpStage1Facts2
theorem bittt_node_rpmpmmmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts2 bittt_node_rpmpmmmmpStage1SignData3 = some bittt_node_rpmpmmmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1SignData4 : List SignStep := (bittt_node_rpmpmmmmpStage1.signs.drop 24).take 8
def bittt_node_rpmpmmmmpStage1Facts4 : List SFact := bittt_node_rpmpmmmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmpStage1Facts3
theorem bittt_node_rpmpmmmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts3 bittt_node_rpmpmmmmpStage1SignData4 = some bittt_node_rpmpmmmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1SignData5 : List SignStep := (bittt_node_rpmpmmmmpStage1.signs.drop 32).take 8
def bittt_node_rpmpmmmmpStage1Facts5 : List SFact := bittt_node_rpmpmmmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmpStage1Facts4
theorem bittt_node_rpmpmmmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts4 bittt_node_rpmpmmmmpStage1SignData5 = some bittt_node_rpmpmmmmpStage1Facts5 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1SignData6 : List SignStep := (bittt_node_rpmpmmmmpStage1.signs.drop 40).take 3
def bittt_node_rpmpmmmmpStage1Facts6 : List SFact := bittt_node_rpmpmmmmpStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmpStage1Facts5
theorem bittt_node_rpmpmmmmpStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts5 bittt_node_rpmpmmmmpStage1SignData6 = some bittt_node_rpmpmmmmpStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts0 bittt_node_rpmpmmmmpStage1.signs = some bittt_node_rpmpmmmmpStage1Facts6 := by
  let chunks := bittt_node_rpmpmmmmpStage1SignData1 ++ (bittt_node_rpmpmmmmpStage1SignData2 ++ (bittt_node_rpmpmmmmpStage1SignData3 ++ (bittt_node_rpmpmmmmpStage1SignData4 ++ (bittt_node_rpmpmmmmpStage1SignData5 ++ (bittt_node_rpmpmmmmpStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts0 steps = some bittt_node_rpmpmmmmpStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmmmpStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmmmpStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmmmpStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmmmpStage1Signs4_checked (replaySigns_compose bittt_node_rpmpmmmmpStage1Signs5_checked (bittt_node_rpmpmmmmpStage1Signs6_checked))))))

theorem bittt_node_rpmpmmmmpStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmmmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmmmpStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmmmpStage1.area.seeds (56,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Seeds_checked : bittt_node_rpmpmmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmpStage1Seeds0_checked, bittt_node_rpmpmmmmpStage1Seeds1_checked, bittt_node_rpmpmmmmpStage1Seeds2_checked, bittt_node_rpmpmmmmpStage1Seeds3_checked, bittt_node_rpmpmmmmpStage1Seeds4_checked, bittt_node_rpmpmmmmpStage1Seeds5_checked, bittt_node_rpmpmmmmpStage1Seeds6_checked, bittt_node_rpmpmmmmpStage1Seeds7_checked]

def bittt_node_rpmpmmmmpStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (16648019) 50000000))⟩,
    ⟨23, true, ((mkRat (279) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (227580526737) 250000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (53127) 250000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (108486797237) 250000000000))⟩,
    ⟨47, true, ((mkRat (28683316003) 50000000000))⟩,
    ⟨48, true, ((mkRat (54657) 200000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (12456945761) 100000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (10686263911) 100000000000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (141260274307) 500000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (344882041) 400000000))⟩,
    ⟨13, false, ((mkRat (18571) 20000))⟩,
    ⟨23, false, ((mkRat (7386188117) 20000000000))⟩,
    ⟨24, false, ((mkRat (18571) 20000))⟩,
    ⟨28, false, ((mkRat (18571) 20000))⟩,
    ⟨38, false, ((mkRat (850266461429) 1000000000000))⟩,
    ⟨47, false, ((mkRat (18778675671) 20000000000))⟩,
    ⟨48, false, ((mkRat (18907856969) 25000000000))⟩,
    ⟨135, false, ((mkRat (57380704929) 100000000000))⟩,
    ⟨234, false, ((mkRat (54222199711) 100000000000))⟩,
    ⟨247, false, ((mkRat (16502668509) 20000000000))⟩,
    ⟨345, false, ((mkRat (1452977367) 2500000000))⟩,
    ⟨348, false, ((mkRat (20671067271) 40000000000))⟩,
    ⟨358, false, ((mkRat (464369706169) 1000000000000))⟩,
    ⟨458, false, ((mkRat (2658303227) 4000000000))⟩,
    ⟨359, false, ((mkRat (27837) 100000))⟩,
    ⟨58, true, ((mkRat (43691) 125000))⟩,
    ⟨46, true, ((mkRat (151621) 1000000))⟩,
    ⟨36, true, ((mkRat (62241) 500000))⟩,
    ⟨346, true, ((mkRat (53937) 500000))⟩,
    ⟨37, true, ((mkRat (149847) 500000))⟩,
    ⟨345, true, ((mkRat (164611) 500000))⟩,
    ⟨39, true, ((mkRat (72179) 250000))⟩,
    ⟨134, true, ((mkRat (36561) 250000))⟩,
    ⟨46, true, ((mkRat (22621) 100000))⟩,
    ⟨56, true, ((mkRat (54819) 500000))⟩,
    ⟨489, true, ((mkRat (3107) 25000))⟩,
    ⟨36, true, ((mkRat (37919) 250000))⟩,
    ⟨245, true, ((mkRat (1799) 15625))⟩,
    ⟨16, true, ((mkRat (104189) 500000))⟩,
    ⟨89, true, ((mkRat (234991) 1000000))⟩,
    ⟨26, true, ((mkRat (147819) 500000))⟩,
    ⟨36, true, ((mkRat (18891) 100000))⟩,
    ⟨346, true, ((mkRat (6903) 50000))⟩,
    ⟨26, false, ((mkRat (665239) 1000000))⟩,
    ⟨467, true, ((mkRat (91441) 500000))⟩,
    ⟨56, true, ((mkRat (122019) 1000000))⟩,
    ⟨357, true, ((mkRat (68629) 500000))⟩,
    ⟨359, true, ((mkRat (3009) 25000))⟩,
    ⟨26, false, ((mkRat (112539) 200000))⟩,
    ⟨149, true, ((mkRat (21543) 200000))⟩,
    ⟨356, true, ((mkRat (6353) 50000))⟩,
    ⟨469, true, ((mkRat (31601) 250000))⟩,
    ⟨16, true, ((mkRat (246171) 1000000))⟩,
    ⟨368, false, ((mkRat (84327) 200000))⟩,
    ⟨39, false, ((mkRat (245537) 500000))⟩,
    ⟨26, true, ((mkRat (308019) 1000000))⟩,
    ⟨459, true, ((mkRat (78101) 250000))⟩,
    ⟨56, true, ((mkRat (125137) 1000000))⟩,
    ⟨489, true, ((mkRat (1693) 12500))⟩,
    ⟨89, true, ((mkRat (236777) 1000000))⟩,
    ⟨26, true, ((mkRat (311137) 1000000))⟩,
    ⟨49, true, ((mkRat (64031) 125000))⟩,
    ⟨36, true, ((mkRat (99407) 500000))⟩,
    ⟨56, true, ((mkRat (4013) 31250))⟩,
    ⟨359, true, ((mkRat (125347) 1000000))⟩,
    ⟨26, true, ((mkRat (19651) 62500))⟩,
    ⟨358, true, ((mkRat (311347) 1000000))⟩,
    ⟨56, true, ((mkRat (64621) 500000))⟩,
    ⟨489, true, ((mkRat (2837) 20000))⟩,
    ⟨89, true, ((mkRat (237803) 1000000))⟩,
    ⟨26, true, ((mkRat (157621) 500000))⟩,
    ⟨36, true, ((mkRat (201437) 1000000))⟩,
    ⟨56, true, ((mkRat (13011) 100000))⟩,
    ⟨26, true, ((mkRat (31611) 100000))⟩,
    ⟨56, true, ((mkRat (130329) 1000000))⟩,
    ⟨489, true, ((mkRat (28409) 200000))⟩,
    ⟨89, true, ((mkRat (118917) 500000))⟩,
    ⟨26, true, ((mkRat (316329) 1000000))⟩,
    ⟨36, true, ((mkRat (50533) 250000))⟩,
    ⟨56, true, ((mkRat (130559) 1000000))⟩,
    ⟨26, true, ((mkRat (316559) 1000000))⟩,
    ⟨56, true, ((mkRat (130617) 1000000))⟩,
    ⟨489, true, ((mkRat (142051) 1000000))⟩,
    ⟨26, true, ((mkRat (316617) 1000000))⟩,
    ⟨348, true, ((mkRat (328051) 1000000))⟩,
    ⟨36, true, ((mkRat (50579) 250000))⟩,
    ⟨468, true, ((mkRat (192843) 1000000))⟩,
    ⟨56, true, ((mkRat (65339) 500000))⟩,
    ⟨26, true, ((mkRat (158339) 500000))⟩,
    ⟨56, true, ((mkRat (130693) 1000000))⟩,
    ⟨26, true, ((mkRat (316693) 1000000))⟩,
    ⟨36, true, ((mkRat (50591) 250000))⟩,
    ⟨56, true, ((mkRat (130709) 1000000))⟩,
    ⟨26, true, ((mkRat (316709) 1000000))⟩,
    ⟨56, true, ((mkRat (130713) 1000000))⟩,
    ⟨26, true, ((mkRat (316713) 1000000))⟩,
    ⟨36, true, ((mkRat (202377) 1000000))⟩,
    ⟨56, true, ((mkRat (130717) 1000000))⟩,
    ⟨26, true, ((mkRat (316717) 1000000))⟩,
    ⟨56, true, ((mkRat (65359) 500000))⟩,
    ⟨26, true, ((mkRat (158359) 500000))⟩,
    ⟨36, true, ((mkRat (10119) 50000))⟩,
    ⟨56, true, ((mkRat (130719) 1000000))⟩,
    ⟨26, true, ((mkRat (316719) 1000000))⟩,
    ⟨56, true, ((mkRat (817) 6250))⟩,
    ⟨26, true, ((mkRat (3959) 12500))⟩]
theorem bittt_node_rpmpmmmmpStage1Records_eq : bittt_node_rpmpmmmmpStage1Records = bittt_node_rpmpmmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmmmpStage1Area0_checked :
    bittt_node_rpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 bittt_node_rpmpmmmmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Area1_checked :
    bittt_node_rpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 bittt_node_rpmpmmmmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Area2_checked :
    bittt_node_rpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 bittt_node_rpmpmmmmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Area3_checked :
    bittt_node_rpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 bittt_node_rpmpmmmmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Area4_checked :
    bittt_node_rpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 bittt_node_rpmpmmmmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Area5_checked :
    bittt_node_rpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 bittt_node_rpmpmmmmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Area6_checked :
    bittt_node_rpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 bittt_node_rpmpmmmmpStage1Records (72,10) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Area_checked :
    bittt_node_rpmpmmmmpStage1.area.check .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 10)] bittt_node_rpmpmmmmpStage1Records_eq (by decide +kernel) bittt_node_rpmpmmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmpStage1Area0_checked, bittt_node_rpmpmmmmpStage1Area1_checked, bittt_node_rpmpmmmmpStage1Area2_checked, bittt_node_rpmpmmmmpStage1Area3_checked, bittt_node_rpmpmmmmpStage1Area4_checked, bittt_node_rpmpmmmmpStage1Area5_checked, bittt_node_rpmpmmmmpStage1Area6_checked]

theorem bittt_node_rpmpmmmmpStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 bittt_node_rpmpmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmmmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 bittt_node_rpmpmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmmmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 bittt_node_rpmpmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Factors3_checked :
    (listSlice bittt_node_rpmpmmmmpStage1.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 bittt_node_rpmpmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Factors_checked : bittt_node_rpmpmmmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 bittt_node_rpmpmmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmpStage1Factors0_checked, bittt_node_rpmpmmmmpStage1Factors1_checked, bittt_node_rpmpmmmmpStage1Factors2_checked, bittt_node_rpmpmmmmpStage1Factors3_checked]

def bittt_node_rpmpmmmmpStage1CutData1 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmmmpStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (18571) 20000)), ((mkRat (350743) 500000), (mkRat (18571) 20000)), ((mkRat (75117) 250000), (mkRat (397727) 1000000)), ((mkRat (25039) 250000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (73611) 100000)), ((mkRat (10007) 100000), (mkRat (203227) 1000000)), ((mkRat (267863) 1000000), (mkRat (728889) 1000000)), ((mkRat (4974) 15625), (mkRat (832781) 1000000)), ((mkRat (770747) 1000000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (418933) 500000)), ((mkRat (843861) 1000000), 1), ((mkRat (475107) 1000000), (mkRat (20271) 25000)), ((mkRat (68009) 125000), (mkRat (105739) 125000))]
theorem bittt_node_rpmpmmmmpStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1CutData1 = some bittt_node_rpmpmmmmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1CutData2 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmmmpStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (1449) 1600)), ((mkRat (350743) 500000), (mkRat (18571) 20000)), ((mkRat (75117) 250000), (mkRat (397727) 1000000)), ((mkRat (25039) 250000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (90407) 125000)), ((mkRat (10007) 100000), (mkRat (203227) 1000000)), ((mkRat (267863) 1000000), (mkRat (728889) 1000000)), ((mkRat (4974) 15625), (mkRat (832781) 1000000)), ((mkRat (770747) 1000000), 1), ((mkRat (610521) 1000000), (mkRat (174787) 200000)), ((mkRat (569113) 1000000), (mkRat (418933) 500000)), ((mkRat (843861) 1000000), 1), ((mkRat (475107) 1000000), (mkRat (20271) 25000)), ((mkRat (68009) 125000), (mkRat (105739) 125000))]
theorem bittt_node_rpmpmmmmpStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1CutBox1 bittt_node_rpmpmmmmpStage1CutData2 = some bittt_node_rpmpmmmmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1CutData3 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmmmpStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (1449) 1600)), ((mkRat (350743) 500000), (mkRat (18571) 20000)), ((mkRat (75117) 250000), (mkRat (397727) 1000000)), ((mkRat (25039) 250000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (90407) 125000)), ((mkRat (25039) 250000), (mkRat (203227) 1000000)), ((mkRat (16989) 62500), (mkRat (728889) 1000000)), ((mkRat (34109) 100000), (mkRat (738593) 1000000)), ((mkRat (770747) 1000000), 1), ((mkRat (610521) 1000000), (mkRat (174787) 200000)), ((mkRat (569113) 1000000), (mkRat (418933) 500000)), ((mkRat (843861) 1000000), 1), ((mkRat (475107) 1000000), (mkRat (20271) 25000)), ((mkRat (68009) 125000), (mkRat (105739) 125000))]
theorem bittt_node_rpmpmmmmpStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1CutBox2 bittt_node_rpmpmmmmpStage1CutData3 = some bittt_node_rpmpmmmmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1CutData4 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmmmpStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (1449) 1600)), ((mkRat (350743) 500000), (mkRat (18571) 20000)), ((mkRat (75117) 250000), (mkRat (397727) 1000000)), ((mkRat (25039) 250000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (90407) 125000)), ((mkRat (25039) 250000), (mkRat (203227) 1000000)), ((mkRat (156893) 500000), (mkRat (728889) 1000000)), ((mkRat (34109) 100000), (mkRat (738593) 1000000)), ((mkRat (770747) 1000000), 1), ((mkRat (610521) 1000000), (mkRat (174787) 200000)), ((mkRat (569113) 1000000), (mkRat (418933) 500000)), ((mkRat (843861) 1000000), 1), ((mkRat (120199) 250000), (mkRat (404509) 500000)), ((mkRat (55087) 100000), (mkRat (201861) 250000))]
theorem bittt_node_rpmpmmmmpStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1CutBox3 bittt_node_rpmpmmmmpStage1CutData4 = some bittt_node_rpmpmmmmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1CutData5 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmmmpStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (1449) 1600)), ((mkRat (350743) 500000), (mkRat (18571) 20000)), ((mkRat (75117) 250000), (mkRat (397727) 1000000)), ((mkRat (25039) 250000), (mkRat (56369) 250000)), ((mkRat (485649) 1000000), (mkRat (34797) 50000)), ((mkRat (25039) 250000), (mkRat (194659) 1000000)), ((mkRat (156893) 500000), (mkRat (701221) 1000000)), ((mkRat (34109) 100000), (mkRat (738593) 1000000)), ((mkRat (770747) 1000000), 1), ((mkRat (610521) 1000000), (mkRat (174787) 200000)), ((mkRat (569113) 1000000), (mkRat (418933) 500000)), ((mkRat (843861) 1000000), 1), ((mkRat (28371) 50000), (mkRat (404509) 500000)), ((mkRat (55087) 100000), (mkRat (201861) 250000))]
theorem bittt_node_rpmpmmmmpStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1CutBox4 bittt_node_rpmpmmmmpStage1CutData5 = some bittt_node_rpmpmmmmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1CutData6 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmmmpStage1CutBox6 : Box := [((mkRat (350743) 500000), (mkRat (1449) 1600)), ((mkRat (350743) 500000), (mkRat (1449) 1600)), ((mkRat (75117) 250000), (mkRat (397727) 1000000)), ((mkRat (25039) 250000), (mkRat (56369) 250000)), ((mkRat (485649) 1000000), (mkRat (34797) 50000)), ((mkRat (25039) 250000), (mkRat (194659) 1000000)), ((mkRat (156893) 500000), (mkRat (591747) 1000000)), ((mkRat (34109) 100000), (mkRat (326627) 500000)), ((mkRat (770747) 1000000), 1), ((mkRat (610521) 1000000), (mkRat (174787) 200000)), ((mkRat (569113) 1000000), (mkRat (418933) 500000)), ((mkRat (843861) 1000000), 1), ((mkRat (126161) 200000), (mkRat (404509) 500000)), ((mkRat (55087) 100000), (mkRat (201861) 250000))]
theorem bittt_node_rpmpmmmmpStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1CutBox5 bittt_node_rpmpmmmmpStage1CutData6 = some bittt_node_rpmpmmmmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1CutData7 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmmmpStage1CutBox7 : Box := [((mkRat (350743) 500000), (mkRat (1449) 1600)), ((mkRat (350743) 500000), (mkRat (1449) 1600)), ((mkRat (75117) 250000), (mkRat (397669) 1000000)), ((mkRat (25039) 250000), (mkRat (225191) 1000000)), ((mkRat (485649) 1000000), (mkRat (651117) 1000000)), ((mkRat (25039) 250000), (mkRat (194659) 1000000)), ((mkRat (156893) 500000), (mkRat (591747) 1000000)), ((mkRat (34109) 100000), (mkRat (326627) 500000)), ((mkRat (24101) 31250), 1), ((mkRat (610521) 1000000), (mkRat (174787) 200000)), ((mkRat (569113) 1000000), (mkRat (418933) 500000)), ((mkRat (888157) 1000000), 1), ((mkRat (126161) 200000), (mkRat (404509) 500000)), ((mkRat (55087) 100000), (mkRat (201861) 250000))]
theorem bittt_node_rpmpmmmmpStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1CutBox6 bittt_node_rpmpmmmmpStage1CutData7 = some bittt_node_rpmpmmmmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1CutData8 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmmmpStage1CutBox8 : Box := [((mkRat (350743) 500000), (mkRat (1449) 1600)), ((mkRat (175397) 250000), (mkRat (1449) 1600)), ((mkRat (154037) 500000), (mkRat (397669) 1000000)), ((mkRat (102691) 1000000), (mkRat (225191) 1000000)), ((mkRat (485649) 1000000), (mkRat (651117) 1000000)), ((mkRat (25039) 250000), (mkRat (194659) 1000000)), ((mkRat (156893) 500000), (mkRat (591747) 1000000)), ((mkRat (34109) 100000), (mkRat (326627) 500000)), ((mkRat (24101) 31250), 1), ((mkRat (619003) 1000000), (mkRat (174787) 200000)), ((mkRat (569113) 1000000), (mkRat (835649) 1000000)), ((mkRat (888157) 1000000), 1), ((mkRat (126161) 200000), (mkRat (404509) 500000)), ((mkRat (55087) 100000), (mkRat (201861) 250000))]
theorem bittt_node_rpmpmmmmpStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1CutBox7 bittt_node_rpmpmmmmpStage1CutData8 = some bittt_node_rpmpmmmmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1CutData9 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmmmpStage1CutBox9 : Box := [((mkRat (350743) 500000), (mkRat (888913) 1000000)), ((mkRat (175397) 250000), (mkRat (1449) 1600)), ((mkRat (154037) 500000), (mkRat (397669) 1000000)), ((mkRat (102691) 1000000), (mkRat (225191) 1000000)), ((mkRat (485649) 1000000), (mkRat (651117) 1000000)), ((mkRat (102691) 1000000), (mkRat (194659) 1000000)), ((mkRat (156893) 500000), (mkRat (591747) 1000000)), ((mkRat (13989) 40000), (mkRat (326627) 500000)), ((mkRat (24101) 31250), 1), ((mkRat (619003) 1000000), (mkRat (873117) 1000000)), ((mkRat (576803) 1000000), (mkRat (835649) 1000000)), ((mkRat (888157) 1000000), 1), ((mkRat (126161) 200000), (mkRat (404509) 500000)), ((mkRat (55087) 100000), (mkRat (201861) 250000))]
theorem bittt_node_rpmpmmmmpStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1CutBox8 bittt_node_rpmpmmmmpStage1CutData9 = some bittt_node_rpmpmmmmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1CutData10 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmmmpStage1CutBox10 : Box := [((mkRat (350743) 500000), (mkRat (888913) 1000000)), ((mkRat (175397) 250000), (mkRat (1449) 1600)), ((mkRat (154037) 500000), (mkRat (397669) 1000000)), ((mkRat (102691) 1000000), (mkRat (225191) 1000000)), ((mkRat (485649) 1000000), (mkRat (651117) 1000000)), ((mkRat (102691) 1000000), (mkRat (194659) 1000000)), ((mkRat (4429) 12500), (mkRat (591747) 1000000)), ((mkRat (13989) 40000), (mkRat (326627) 500000)), ((mkRat (399563) 500000), 1), ((mkRat (619003) 1000000), (mkRat (873117) 1000000)), ((mkRat (576803) 1000000), (mkRat (835649) 1000000)), ((mkRat (888157) 1000000), 1), ((mkRat (126161) 200000), (mkRat (161199) 200000)), ((mkRat (111797) 200000), (mkRat (161239) 200000))]
theorem bittt_node_rpmpmmmmpStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1CutBox9 bittt_node_rpmpmmmmpStage1CutData10 = some bittt_node_rpmpmmmmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1CutData11 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmmmpStage1CutBox11 : Box := [((mkRat (350743) 500000), (mkRat (888913) 1000000)), ((mkRat (175397) 250000), (mkRat (1449) 1600)), ((mkRat (154037) 500000), (mkRat (397669) 1000000)), ((mkRat (102691) 1000000), (mkRat (225191) 1000000)), ((mkRat (98419) 200000), (mkRat (651117) 1000000)), ((mkRat (102691) 1000000), (mkRat (16593) 100000)), ((mkRat (4429) 12500), (mkRat (117377) 200000)), ((mkRat (13989) 40000), (mkRat (19433) 31250)), ((mkRat (399563) 500000), 1), ((mkRat (619003) 1000000), (mkRat (873117) 1000000)), ((mkRat (576803) 1000000), (mkRat (835649) 1000000)), ((mkRat (888157) 1000000), 1), ((mkRat (638813) 1000000), (mkRat (161199) 200000)), ((mkRat (111797) 200000), (mkRat (161239) 200000))]
theorem bittt_node_rpmpmmmmpStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1CutBox10 bittt_node_rpmpmmmmpStage1CutData11 = some bittt_node_rpmpmmmmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1CutData12 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmmmpStage1CutBox12 : Box := [((mkRat (175397) 250000), (mkRat (888913) 1000000)), ((mkRat (175397) 250000), (mkRat (888913) 1000000)), ((mkRat (154037) 500000), (mkRat (6187) 15625)), ((mkRat (102691) 1000000), (mkRat (108337) 500000)), ((mkRat (98419) 200000), (mkRat (651117) 1000000)), ((mkRat (102691) 1000000), (mkRat (16593) 100000)), ((mkRat (4429) 12500), (mkRat (117377) 200000)), ((mkRat (13989) 40000), (mkRat (19433) 31250)), ((mkRat (399563) 500000), 1), ((mkRat (619003) 1000000), (mkRat (873117) 1000000)), ((mkRat (576803) 1000000), (mkRat (833409) 1000000)), ((mkRat (888157) 1000000), 1), ((mkRat (638813) 1000000), (mkRat (161199) 200000)), ((mkRat (111797) 200000), (mkRat (161239) 200000))]
theorem bittt_node_rpmpmmmmpStage1Cut12_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1CutBox11 bittt_node_rpmpmmmmpStage1CutData12 = some bittt_node_rpmpmmmmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1CutData13 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmmmpStage1CutBox13 : Box := [((mkRat (175397) 250000), (mkRat (888913) 1000000)), ((mkRat (352301) 500000), (mkRat (888913) 1000000)), ((mkRat (156933) 500000), (mkRat (6187) 15625)), ((mkRat (52311) 500000), (mkRat (108337) 500000)), ((mkRat (98419) 200000), (mkRat (128507) 200000)), ((mkRat (102691) 1000000), (mkRat (16593) 100000)), ((mkRat (4429) 12500), (mkRat (117377) 200000)), ((mkRat (13989) 40000), (mkRat (19433) 31250)), ((mkRat (399563) 500000), 1), ((mkRat (619003) 1000000), (mkRat (873117) 1000000)), ((mkRat (576803) 1000000), (mkRat (833409) 1000000)), ((mkRat (112299) 125000), 1), ((mkRat (638813) 1000000), (mkRat (161199) 200000)), ((mkRat (111797) 200000), (mkRat (161239) 200000))]
theorem bittt_node_rpmpmmmmpStage1Cut13_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1CutBox12 bittt_node_rpmpmmmmpStage1CutData13 = some bittt_node_rpmpmmmmpStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1CutData14 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmmmpStage1CutBox14 : Box := [((mkRat (175397) 250000), (mkRat (443489) 500000)), ((mkRat (352301) 500000), (mkRat (888913) 1000000)), ((mkRat (156933) 500000), (mkRat (6187) 15625)), ((mkRat (52311) 500000), (mkRat (108337) 500000)), ((mkRat (98419) 200000), (mkRat (128507) 200000)), ((mkRat (52311) 500000), (mkRat (16593) 100000)), ((mkRat (4429) 12500), (mkRat (117377) 200000)), ((mkRat (13989) 40000), (mkRat (19433) 31250)), ((mkRat (399563) 500000), 1), ((mkRat (312733) 500000), (mkRat (872391) 1000000)), ((mkRat (582737) 1000000), (mkRat (833409) 1000000)), ((mkRat (112299) 125000), 1), ((mkRat (638813) 1000000), (mkRat (161199) 200000)), ((mkRat (111797) 200000), (mkRat (161239) 200000))]
theorem bittt_node_rpmpmmmmpStage1Cut14_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1CutBox13 bittt_node_rpmpmmmmpStage1CutData14 = some bittt_node_rpmpmmmmpStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1CutData15 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmmmpStage1CutBox15 : Box := [((mkRat (175397) 250000), (mkRat (443489) 500000)), ((mkRat (352301) 500000), (mkRat (888913) 1000000)), ((mkRat (156933) 500000), (mkRat (6187) 15625)), ((mkRat (52311) 500000), (mkRat (108337) 500000)), ((mkRat (98419) 200000), (mkRat (128507) 200000)), ((mkRat (52311) 500000), (mkRat (16593) 100000)), ((mkRat (4429) 12500), (mkRat (117377) 200000)), ((mkRat (3563) 10000), (mkRat (19433) 31250)), ((mkRat (809839) 1000000), 1), ((mkRat (312733) 500000), (mkRat (872391) 1000000)), ((mkRat (582737) 1000000), (mkRat (833409) 1000000)), ((mkRat (112299) 125000), 1), ((mkRat (638813) 1000000), (mkRat (100393) 125000)), ((mkRat (354) 625), (mkRat (402543) 500000))]
theorem bittt_node_rpmpmmmmpStage1Cut15_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1CutBox14 bittt_node_rpmpmmmmpStage1CutData15 = some bittt_node_rpmpmmmmpStage1CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1CutData16 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmmmpStage1CutBox16 : Box := [((mkRat (175397) 250000), (mkRat (443489) 500000)), ((mkRat (352301) 500000), (mkRat (888913) 1000000)), ((mkRat (156933) 500000), (mkRat (6187) 15625)), ((mkRat (52311) 500000), (mkRat (108337) 500000)), ((mkRat (99817) 200000), (mkRat (128507) 200000)), ((mkRat (52311) 500000), (mkRat (10089) 62500)), ((mkRat (372129) 1000000), (mkRat (18221) 31250)), ((mkRat (3563) 10000), (mkRat (611259) 1000000)), ((mkRat (809839) 1000000), 1), ((mkRat (312733) 500000), (mkRat (872391) 1000000)), ((mkRat (582737) 1000000), (mkRat (833409) 1000000)), ((mkRat (112299) 125000), 1), ((mkRat (638813) 1000000), (mkRat (100393) 125000)), ((mkRat (354) 625), (mkRat (402543) 500000))]
theorem bittt_node_rpmpmmmmpStage1Cut16_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1CutBox15 bittt_node_rpmpmmmmpStage1CutData16 = some bittt_node_rpmpmmmmpStage1CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1CutData17 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 80).take 5
def bittt_node_rpmpmmmmpStage1CutBox17 : Box := [((mkRat (352301) 500000), (mkRat (443489) 500000)), ((mkRat (352301) 500000), (mkRat (443489) 500000)), ((mkRat (156933) 500000), (mkRat (78933) 200000)), ((mkRat (52311) 500000), (mkRat (105031) 500000)), ((mkRat (99817) 200000), (mkRat (128507) 200000)), ((mkRat (52311) 500000), (mkRat (10089) 62500)), ((mkRat (372129) 1000000), (mkRat (18221) 31250)), ((mkRat (3563) 10000), (mkRat (611259) 1000000)), ((mkRat (809839) 1000000), 1), ((mkRat (312733) 500000), (mkRat (872391) 1000000)), ((mkRat (582737) 1000000), (mkRat (833409) 1000000)), ((mkRat (112299) 125000), 1), ((mkRat (323047) 500000), (mkRat (100393) 125000)), ((mkRat (354) 625), (mkRat (402543) 500000))]
theorem bittt_node_rpmpmmmmpStage1Cut17_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1CutBox16 bittt_node_rpmpmmmmpStage1CutData17 = some bittt_node_rpmpmmmmpStage1CutBox17 := by
  decide +kernel

def bittt_node_rpmpmmmmpStage1CutData18 : List Cut := (bittt_node_rpmpmmmmpStage1.coordinate.updates.drop 85).take 3
def bittt_node_rpmpmmmmpStage1CutBox18 : Box := [((mkRat (352301) 500000), (mkRat (443489) 500000)), ((mkRat (352301) 500000), (mkRat (443489) 500000)), ((mkRat (156933) 500000), (mkRat (78933) 200000)), ((mkRat (52311) 500000), (mkRat (105031) 500000)), ((mkRat (99817) 200000), (mkRat (639243) 1000000)), ((mkRat (52311) 500000), (mkRat (10089) 62500)), ((mkRat (372129) 1000000), (mkRat (18221) 31250)), ((mkRat (3563) 10000), (mkRat (611259) 1000000)), ((mkRat (809839) 1000000), 1), ((mkRat (312733) 500000), (mkRat (872391) 1000000)), ((mkRat (582737) 1000000), (mkRat (831291) 1000000)), ((mkRat (56369) 62500), 1), ((mkRat (323047) 500000), (mkRat (100393) 125000)), ((mkRat (354) 625), (mkRat (402543) 500000))]
theorem bittt_node_rpmpmmmmpStage1Cut18_checked : fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1CutBox17 bittt_node_rpmpmmmmpStage1CutData18 = some bittt_node_rpmpmmmmpStage1CutBox18 := by
  decide +kernel

theorem bittt_node_rpmpmmmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1.coordinate.updates = some bittt_node_rpmpmmmmpStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmmmpStage1CutData1 ++ (bittt_node_rpmpmmmmpStage1CutData2 ++ (bittt_node_rpmpmmmmpStage1CutData3 ++ (bittt_node_rpmpmmmmpStage1CutData4 ++ (bittt_node_rpmpmmmmpStage1CutData5 ++ (bittt_node_rpmpmmmmpStage1CutData6 ++ (bittt_node_rpmpmmmmpStage1CutData7 ++ (bittt_node_rpmpmmmmpStage1CutData8 ++ (bittt_node_rpmpmmmmpStage1CutData9 ++ (bittt_node_rpmpmmmmpStage1CutData10 ++ (bittt_node_rpmpmmmmpStage1CutData11 ++ (bittt_node_rpmpmmmmpStage1CutData12 ++ (bittt_node_rpmpmmmmpStage1CutData13 ++ (bittt_node_rpmpmmmmpStage1CutData14 ++ (bittt_node_rpmpmmmmpStage1CutData15 ++ (bittt_node_rpmpmmmmpStage1CutData16 ++ (bittt_node_rpmpmmmmpStage1CutData17 ++ (bittt_node_rpmpmmmmpStage1CutData18)))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmmmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmmmpStage1CutBox18 = bittt_node_rpmpmmmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1Input updates = some bittt_node_rpmpmmmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmmmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage1Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage1Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage1Cut16_checked (fastRefineBox_compose bittt_node_rpmpmmmmpStage1Cut17_checked (bittt_node_rpmpmmmmpStage1Cut18_checked)))))))))))))))))))

theorem bittt_node_rpmpmmmmpStage1Coordinate_checked :
    bittt_node_rpmpmmmmpStage1.coordinate.check .bittt bittt_node_rpmpmmmmpStage1Input bittt_node_rpmpmmmmpStage1Facts6 bittt_node_rpmpmmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmmmpStage1Factors_checked bittt_node_rpmpmmmmpStage1Cuts_checked

theorem bittt_node_rpmpmmmmpStage1_checked : bittt_node_rpmpmmmmpStage1.check .bittt bittt_node_rpmpmmmmpStage1Input (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmmmpStage1Signs_checked bittt_node_rpmpmmmmpStage1Area_checked (bittt_node_rpmpmmmmpStage1Records_eq ▸ bittt_node_rpmpmmmmpStage1Coordinate_checked)

def bittt_node_rpmpmmmmpEndInput : Box := [((mkRat (352301) 500000), (mkRat (443489) 500000)), ((mkRat (352301) 500000), (mkRat (443489) 500000)), ((mkRat (156933) 500000), (mkRat (78933) 200000)), ((mkRat (52311) 500000), (mkRat (105031) 500000)), ((mkRat (99817) 200000), (mkRat (639243) 1000000)), ((mkRat (52311) 500000), (mkRat (10089) 62500)), ((mkRat (372129) 1000000), (mkRat (18221) 31250)), ((mkRat (3563) 10000), (mkRat (611259) 1000000)), ((mkRat (809839) 1000000), 1), ((mkRat (312733) 500000), (mkRat (872391) 1000000)), ((mkRat (582737) 1000000), (mkRat (831291) 1000000)), ((mkRat (56369) 62500), 1), ((mkRat (323047) 500000), (mkRat (100393) 125000)), ((mkRat (354) 625), (mkRat (402543) 500000))]

def bittt_node_rpmpmmmmpEndFacts0 : List SFact := (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpmmmmpEndSignData1 : List SignStep := (bittt_node_rpmpmmmmpEnd.signs.drop 0).take 8
def bittt_node_rpmpmmmmpEndFacts1 : List SFact := bittt_node_rpmpmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmpEndFacts0
theorem bittt_node_rpmpmmmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts0 bittt_node_rpmpmmmmpEndSignData1 = some bittt_node_rpmpmmmmpEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmmmpEndSignData2 : List SignStep := (bittt_node_rpmpmmmmpEnd.signs.drop 8).take 8
def bittt_node_rpmpmmmmpEndFacts2 : List SFact := bittt_node_rpmpmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmpEndFacts1
theorem bittt_node_rpmpmmmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts1 bittt_node_rpmpmmmmpEndSignData2 = some bittt_node_rpmpmmmmpEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmmmpEndSignData3 : List SignStep := (bittt_node_rpmpmmmmpEnd.signs.drop 16).take 8
def bittt_node_rpmpmmmmpEndFacts3 : List SFact := bittt_node_rpmpmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmpEndFacts2
theorem bittt_node_rpmpmmmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts2 bittt_node_rpmpmmmmpEndSignData3 = some bittt_node_rpmpmmmmpEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmmmpEndSignData4 : List SignStep := (bittt_node_rpmpmmmmpEnd.signs.drop 24).take 8
def bittt_node_rpmpmmmmpEndFacts4 : List SFact := bittt_node_rpmpmmmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmpEndFacts3
theorem bittt_node_rpmpmmmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts3 bittt_node_rpmpmmmmpEndSignData4 = some bittt_node_rpmpmmmmpEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmmmpEndSignData5 : List SignStep := (bittt_node_rpmpmmmmpEnd.signs.drop 32).take 8
def bittt_node_rpmpmmmmpEndFacts5 : List SFact := bittt_node_rpmpmmmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmpEndFacts4
theorem bittt_node_rpmpmmmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts4 bittt_node_rpmpmmmmpEndSignData5 = some bittt_node_rpmpmmmmpEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmmmpEndSignData6 : List SignStep := (bittt_node_rpmpmmmmpEnd.signs.drop 40).take 8
def bittt_node_rpmpmmmmpEndFacts6 : List SFact := bittt_node_rpmpmmmmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmpEndFacts5
theorem bittt_node_rpmpmmmmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts5 bittt_node_rpmpmmmmpEndSignData6 = some bittt_node_rpmpmmmmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts0 bittt_node_rpmpmmmmpEnd.signs = some bittt_node_rpmpmmmmpEndFacts6 := by
  let chunks := bittt_node_rpmpmmmmpEndSignData1 ++ (bittt_node_rpmpmmmmpEndSignData2 ++ (bittt_node_rpmpmmmmpEndSignData3 ++ (bittt_node_rpmpmmmmpEndSignData4 ++ (bittt_node_rpmpmmmmpEndSignData5 ++ (bittt_node_rpmpmmmmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts0 steps = some bittt_node_rpmpmmmmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmmmpEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmmmpEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmmmpEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmmmpEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmmmpEndSigns5_checked (bittt_node_rpmpmmmmpEndSigns6_checked))))))

theorem bittt_node_rpmpmmmmpEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpEndSeeds4_checked :
    (listSlice bittt_node_rpmpmmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpEndSeeds5_checked :
    (listSlice bittt_node_rpmpmmmmpEnd.area.seeds (40,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpEndSeeds_checked : bittt_node_rpmpmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmpEndSeeds0_checked, bittt_node_rpmpmmmmpEndSeeds1_checked, bittt_node_rpmpmmmmpEndSeeds2_checked, bittt_node_rpmpmmmmpEndSeeds3_checked, bittt_node_rpmpmmmmpEndSeeds4_checked, bittt_node_rpmpmmmmpEndSeeds5_checked]

def bittt_node_rpmpmmmmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (352301) 500000))⟩,
    ⟨17, true, ((mkRat (285307089539) 500000000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (91709588077) 100000000000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (313291400879) 500000000000))⟩,
    ⟨59, true, ((mkRat (298896537) 1953125000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (11188367631) 31250000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (82264385343) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (66158247729) 500000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (347) 500))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (183973686017) 500000000000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (107869493691) 1000000000000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨15, false, ((mkRat (283497238827) 500000000000))⟩,
    ⟨57, false, ((mkRat (94588572831) 200000000000))⟩,
    ⟨127, false, ((mkRat (438349985313) 500000000000))⟩,
    ⟨137, false, ((mkRat (22341) 40000))⟩,
    ⟨347, false, ((mkRat (10001819949) 20000000000))⟩,
    ⟨348, false, ((mkRat (249296153823) 500000000000))⟩,
    ⟨367, false, ((mkRat (14027266011) 40000000000))⟩,
    ⟨457, false, ((mkRat (751364733917) 1000000000000))⟩,
    ⟨458, false, ((mkRat (325321717941) 500000000000))⟩,
    ⟨57, true, ((mkRat (67807) 200000))⟩,
    ⟨59, false, ((mkRat (286943) 1000000))⟩,
    ⟨479, false, ((mkRat (314091) 1000000))⟩,
    ⟨358, true, ((mkRat (293869) 1000000))⟩,
    ⟨379, false, ((mkRat (82341) 500000))⟩,
    ⟨467, false, ((mkRat (75873) 200000))⟩,
    ⟨135, true, ((mkRat (78253) 250000))⟩,
    ⟨39, true, ((mkRat (300509) 1000000))⟩,
    ⟨359, true, ((mkRat (24689) 200000))⟩,
    ⟨147, true, ((mkRat (118109) 1000000))⟩,
    ⟨257, true, ((mkRat (169441) 1000000))⟩,
    ⟨179, true, ((mkRat (9947) 40000))⟩,
    ⟨279, true, ((mkRat (169787) 1000000))⟩,
    ⟨57, true, ((mkRat (195507) 500000))⟩,
    ⟨379, true, ((mkRat (68703) 500000))⟩,
    ⟨39, false, ((mkRat (384667) 1000000))⟩,
    ⟨139, true, ((mkRat (22863) 200000))⟩,
    ⟨137, true, ((mkRat (48559) 100000))⟩,
    ⟨135, true, ((mkRat (410173) 1000000))⟩,
    ⟨49, true, ((mkRat (566883) 1000000))⟩,
    ⟨247, true, ((mkRat (354817) 500000))⟩,
    ⟨345, true, ((mkRat (94461) 250000))⟩,
    ⟨57, false, ((mkRat (124023) 500000))⟩]
theorem bittt_node_rpmpmmmmpEndRecords_eq : bittt_node_rpmpmmmmpEndRecords = bittt_node_rpmpmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmmmpEndArea0_checked :
    bittt_node_rpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts6 bittt_node_rpmpmmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpEndArea1_checked :
    bittt_node_rpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts6 bittt_node_rpmpmmmmpEndRecords (12,11) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmpEndArea_checked :
    bittt_node_rpmpmmmmpEnd.area.check .bittt bittt_node_rpmpmmmmpEndInput bittt_node_rpmpmmmmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmmmpEndRecords [(0, 12), (12, 11)] bittt_node_rpmpmmmmpEndRecords_eq (by decide +kernel) bittt_node_rpmpmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmpEndArea0_checked, bittt_node_rpmpmmmmpEndArea1_checked]

theorem bittt_node_rpmpmmmmpEnd_checked : bittt_node_rpmpmmmmpEnd.check .bittt bittt_node_rpmpmmmmpEndInput (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmpmmmmpEndSigns_checked bittt_node_rpmpmmmmpEndArea_checked
  rw [← bittt_node_rpmpmmmmpEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmmmp : Branch :=
  .refine bittt_node_rpmpmmmmpStage0 (.refine bittt_node_rpmpmmmmpStage1 (.area bittt_node_rpmpmmmmpEnd))

theorem bittt_node_rpmpmmmmp_checked : bittt_node_rpmpmmmmp.check .bittt [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))] (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  change bittt_node_rpmpmmmmpStage0.check .bittt bittt_node_rpmpmmmmpStage0Input (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) && (bittt_node_rpmpmmmmpStage1.check .bittt bittt_node_rpmpmmmmpStage1Input (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) && (bittt_node_rpmpmmmmpEnd.check .bittt bittt_node_rpmpmmmmpEndInput (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true
  rw [bittt_node_rpmpmmmmpStage0_checked, bittt_node_rpmpmmmmpStage1_checked, bittt_node_rpmpmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
