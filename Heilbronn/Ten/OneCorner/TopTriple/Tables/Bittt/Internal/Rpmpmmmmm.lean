module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (14255421721) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-13462689029) 226750000000)),
    .support ⟨(0, 1, 5), [], 3, ((1, 3, 5), false)⟩ 2 3 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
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
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (307607) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [5], ((mkRat (279) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (307607) 1000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 8) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (7039044363) 28343750000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 8) false [], ((mkRat (93) 1000))),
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
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (176582786893) 226750000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (183395967079) 226750000000)))], #[⟨.relation (.fan (0, 2, 3) 5), [35, 14, 9], ⟨areaIndex (0, 2, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 1, 9, 0, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (27113) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 9, 5, 8, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (66191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [7, 9, 5, 10, 35], ⟨areaIndex (0, 5, 8), true, ((mkRat (12187) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 8, 21, 3, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (23573) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 8, 21, 3, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (200037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [22, 2, 13, 8, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [20, 45, 27, 8, 42], ⟨areaIndex (0, 4, 6), true, ((mkRat (126807) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [49, 5, 8, 12, 2, 14, 34], ⟨areaIndex (2, 4, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [8, 33, 21, 11, 48, 29, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (127229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 5, 44], ⟨areaIndex (0, 1, 2), true, ((mkRat (64313) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [51, 5, 45], ⟨areaIndex (0, 2, 4), true, ((mkRat (28503) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [18, 5, 46], ⟨areaIndex (0, 2, 8), true, ((mkRat (30787) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [22, 8, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (145507) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [6, 35], ⟨areaIndex (0, 3, 6), true, ((mkRat (5289) 31250))⟩⟩,
    ⟨.relation (.contact 0), [54], ⟨areaIndex (0, 1, 3), true, ((mkRat (28503) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [35, 14, 9, 5, 53, 58], ⟨areaIndex (0, 1, 5), true, ((mkRat (179707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [35, 14, 9, 5, 54, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (299069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [35, 14, 9, 5, 6, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (10359) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 8, true⟩, [35, 14, 9, 5, 55, 56], ⟨areaIndex (0, 5, 8), true, ((mkRat (69201) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 4, true⟩, [35, 14, 9, 5, 37, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (356559) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [36, 51, 60, 5, 56, 16, 22], ⟨areaIndex (3, 5, 8), true, ((mkRat (129759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [40, 29, 11, 50, 9, 19, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (119583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [40, 29, 11, 50, 48, 21, 24], ⟨areaIndex (3, 6, 7), true, ((mkRat (125991) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 5, 59], ⟨areaIndex (0, 1, 2), true, ((mkRat (365707) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [51, 5, 60], ⟨areaIndex (0, 2, 4), true, ((mkRat (490353) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [17, 5, 61], ⟨areaIndex (0, 2, 6), true, ((mkRat (28959) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [18, 5, 62], ⟨areaIndex (0, 2, 8), true, ((mkRat (162201) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [20, 65, 27], ⟨areaIndex (3, 4, 5), true, ((mkRat (305583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 58, 9, 67, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (47477) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [68, 9, 5, 8, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (306997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 57, 69, 9, 35], ⟨areaIndex (0, 5, 6), true, ((mkRat (106037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [70, 9, 5, 56, 35], ⟨areaIndex (0, 5, 8), true, ((mkRat (142223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [20, 73, 27, 8, 63], ⟨areaIndex (0, 4, 6), true, ((mkRat (14933) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 5, 72], ⟨areaIndex (0, 1, 2), true, ((mkRat (93977) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [51, 5, 73], ⟨areaIndex (0, 2, 4), true, ((mkRat (498281) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [17, 5, 74], ⟨areaIndex (0, 2, 6), true, ((mkRat (292037) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [18, 5, 75], ⟨areaIndex (0, 2, 8), true, ((mkRat (328223) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [79, 35], ⟨areaIndex (0, 3, 6), true, ((mkRat (177157) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [78], ⟨areaIndex (0, 1, 3), true, ((mkRat (498281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [35, 14, 9, 5, 77, 82], ⟨areaIndex (0, 1, 5), true, ((mkRat (101013) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [35, 14, 9, 5, 78, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (308829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [35, 14, 9, 5, 79, 81], ⟨areaIndex (0, 5, 6), true, ((mkRat (108431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 8, true⟩, [35, 14, 9, 5, 80, 56], ⟨areaIndex (0, 5, 8), true, ((mkRat (71553) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [40, 29, 11, 76, 9, 71, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (61789) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 5, 83], ⟨areaIndex (0, 1, 2), true, ((mkRat (194013) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [51, 5, 84], ⟨areaIndex (0, 2, 4), true, ((mkRat (500113) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [17, 5, 85], ⟨areaIndex (0, 2, 6), true, ((mkRat (294431) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [18, 5, 86], ⟨areaIndex (0, 2, 8), true, ((mkRat (164553) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [20, 87, 27], ⟨areaIndex (3, 4, 5), true, ((mkRat (154789) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 82, 9, 88, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (102413) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [89, 9, 5, 8, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (77313) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 81, 90, 9, 35], ⟨areaIndex (0, 5, 6), true, ((mkRat (13623) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [91, 9, 5, 56, 35], ⟨areaIndex (0, 5, 8), true, ((mkRat (14331) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [20, 94, 27, 8, 63], ⟨areaIndex (0, 4, 6), true, ((mkRat (18703) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 5, 93], ⟨areaIndex (0, 1, 2), true, ((mkRat (195413) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [51, 5, 94], ⟨areaIndex (0, 2, 4), true, ((mkRat (62567) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [17, 5, 95], ⟨areaIndex (0, 2, 6), true, ((mkRat (36873) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [18, 5, 96], ⟨areaIndex (0, 2, 8), true, ((mkRat (32931) 100000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [100, 35], ⟨areaIndex (0, 3, 6), true, ((mkRat (35789) 200000))⟩⟩,
    ⟨.relation (.contact 0), [99], ⟨areaIndex (0, 1, 3), true, ((mkRat (62567) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [35, 14, 9, 5, 98, 103], ⟨areaIndex (0, 1, 5), true, ((mkRat (102997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [35, 14, 9, 5, 99, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (6187) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [35, 14, 9, 5, 100, 102], ⟨areaIndex (0, 5, 6), true, ((mkRat (4381) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 8, true⟩, [35, 14, 9, 5, 101, 56], ⟨areaIndex (0, 5, 8), true, ((mkRat (143357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [40, 29, 11, 97, 9, 92, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (124041) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 5, 104], ⟨areaIndex (0, 1, 2), true, ((mkRat (195997) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [51, 5, 105], ⟨areaIndex (0, 2, 4), true, ((mkRat (250317) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [17, 5, 106], ⟨areaIndex (0, 2, 6), true, ((mkRat (11821) 40000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [18, 5, 107], ⟨areaIndex (0, 2, 8), true, ((mkRat (329357) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [20, 108, 27], ⟨areaIndex (3, 4, 5), true, ((mkRat (310041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 103, 9, 109, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (25783) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [110, 9, 5, 8, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (309373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 102, 111, 9, 35], ⟨areaIndex (0, 5, 6), true, ((mkRat (2193) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [112, 9, 5, 56, 35], ⟨areaIndex (0, 5, 8), true, ((mkRat (17921) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [20, 115, 27, 8, 63], ⟨areaIndex (0, 4, 6), true, ((mkRat (3741) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 5, 114], ⟨areaIndex (0, 1, 2), true, ((mkRat (49033) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [51, 5, 115], ⟨areaIndex (0, 2, 4), true, ((mkRat (500657) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [17, 5, 116], ⟨areaIndex (0, 2, 6), true, ((mkRat (5913) 20000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [18, 5, 117], ⟨areaIndex (0, 2, 8), true, ((mkRat (41171) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [121, 35], ⟨areaIndex (0, 3, 6), true, ((mkRat (179349) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [120], ⟨areaIndex (0, 1, 3), true, ((mkRat (500657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [35, 14, 9, 5, 119, 124], ⟨areaIndex (0, 1, 5), true, ((mkRat (41271) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [35, 14, 9, 5, 120, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (154689) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [35, 14, 9, 5, 121, 123], ⟨areaIndex (0, 5, 6), true, ((mkRat (27443) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 8, true⟩, [35, 14, 9, 5, 122, 56], ⟨areaIndex (0, 5, 8), true, ((mkRat (143371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [40, 29, 11, 118, 9, 113, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (62047) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 5, 125], ⟨areaIndex (0, 1, 2), true, ((mkRat (78471) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [51, 5, 126], ⟨areaIndex (0, 2, 4), true, ((mkRat (250331) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [17, 5, 127], ⟨areaIndex (0, 2, 6), true, ((mkRat (73943) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [18, 5, 128], ⟨areaIndex (0, 2, 8), true, ((mkRat (329371) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [20, 129, 27], ⟨areaIndex (3, 4, 5), true, ((mkRat (155047) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 124, 9, 130, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (25797) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [131, 9, 5, 8, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (309379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 123, 132, 9, 35], ⟨areaIndex (0, 5, 6), true, ((mkRat (109801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 5, 135], ⟨areaIndex (0, 1, 2), true, ((mkRat (49047) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [51, 5, 136], ⟨areaIndex (0, 2, 4), true, ((mkRat (500663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [17, 5, 137], ⟨areaIndex (0, 2, 6), true, ((mkRat (295801) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [140, 35], ⟨areaIndex (0, 3, 6), true, ((mkRat (2243) 12500))⟩⟩,
    ⟨.relation (.contact 0), [139], ⟨areaIndex (0, 1, 3), true, ((mkRat (500663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [35, 14, 9, 5, 138, 142], ⟨areaIndex (0, 1, 5), true, ((mkRat (103191) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [35, 14, 9, 5, 140, 141], ⟨areaIndex (0, 5, 6), true, ((mkRat (27457) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [40, 29, 11, 118, 9, 134, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (1241) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [63, 27, 145, 20, 142, 2, 143], ⟨areaIndex (0, 1, 6), true, ((mkRat (160951) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 5, 143], ⟨areaIndex (0, 1, 2), true, ((mkRat (196191) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [17, 5, 144], ⟨areaIndex (0, 2, 6), true, ((mkRat (73957) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 142, 9, 147, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (206383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 141, 148, 9, 35], ⟨areaIndex (0, 5, 6), true, ((mkRat (54917) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 5, 149], ⟨areaIndex (0, 1, 2), true, ((mkRat (392383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [17, 5, 150], ⟨areaIndex (0, 2, 6), true, ((mkRat (147917) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [152, 35], ⟨areaIndex (0, 3, 6), true, ((mkRat (8973) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [35, 14, 9, 5, 152, 153], ⟨areaIndex (0, 5, 6), true, ((mkRat (1373) 12500))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [17, 5, 154], ⟨areaIndex (0, 2, 6), true, ((mkRat (1849) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 6⟩), [5, 153, 155, 9, 35], ⟨areaIndex (0, 5, 6), true, ((mkRat (54921) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [155, 22, 11, 47, 133, 20, 37], ⟨areaIndex (2, 6, 8), true, ((mkRat (131849) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [17, 5, 156], ⟨areaIndex (0, 2, 6), true, ((mkRat (147921) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 3, 2) false)) ⟨areaIndex (0, 2, 6), areaIndex (0, 2, 3), areaIndex (0, 3, 6), (mkRat (1023) 1000)⟩, [158, 35], ⟨areaIndex (0, 3, 6), true, ((mkRat (35893) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 6, true⟩, [35, 14, 9, 5, 158, 159], ⟨areaIndex (0, 5, 6), true, ((mkRat (27461) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 6, 8, true⟩, [35, 14, 9, 5, 11, 157, 52], ⟨areaIndex (5, 6, 8), true, ((mkRat (1717) 15625))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [17, 5, 160], ⟨areaIndex (0, 2, 6), true, ((mkRat (73961) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-279) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 151 (0, 1, 2) false, [((mkRat (-392383) 1000000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 142 (0, 1, 3) false, [((mkRat (-500663) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 24 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 21 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 22 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 31 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 149 (0, 1, 5) false, [((mkRat (-206383) 1000000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 43 (0, 2, 5) true, [((mkRat (108211) 500000), []), (-1, [1, 5])]⟩,
    ⟨.endpoint 14 (2, 3, 5) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 162 (0, 2, 6) true, [((mkRat (-73961) 250000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 66 (3, 6, 7) false, [((mkRat (-125991) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 146 (0, 1, 6) false, [((mkRat (-160951) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 25 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 23 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 32 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 26 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 9 (0, 3, 5) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 28 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 13 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 29 (4, 6, 8) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 161 (5, 6, 8) false, [((mkRat (-1717) 15625), []), (-1, [4, 7]), (1, [4, 11]), (1, [5, 6]), (-1, [5, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 11 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 30 (4, 6, 9) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 13]), (-1, [6]), (1, [6, 13]), (-1, [7, 12]), (1, [12])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 12 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 5 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩],
    [⟨0, 1, true, ((mkRat (693303) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (279) 1000))⟩,
    ⟨1, 0, true, ((mkRat (392383) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (500663) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (108539) 250000))⟩,
    ⟨3, 10, false, ((mkRat (845813) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (314101) 500000))⟩,
    ⟨4, 9, true, ((mkRat (586607) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (239981) 500000))⟩,
    ⟨5, 11, true, ((mkRat (28367) 40000))⟩,
    ⟨6, 9, false, ((mkRat (54779) 62500))⟩,
    ⟨7, 4, true, ((mkRat (206383) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (312161) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (768899) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (73961) 250000))⟩,
    ⟨11, 6, false, ((mkRat (817811) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (160951) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (873651) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (240987) 500000))⟩,
    ⟨15, 13, false, ((mkRat (85507) 100000))⟩,
    ⟨16, 12, false, ((mkRat (827607) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (207161) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (231101) 500000))⟩,
    ⟨18, 5, false, ((mkRat (108211) 500000))⟩,
    ⟨19, 12, true, ((mkRat (229801) 500000))⟩,
    ⟨20, 0, true, ((mkRat (693303) 1000000))⟩,
    ⟨21, 3, false, ((mkRat (248261) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (185541) 250000))⟩,
    ⟨22, 11, true, ((mkRat (795039) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (844343) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (438111) 500000))⟩,
    ⟨23, 0, false, ((mkRat (185869) 200000))⟩,
    ⟨11, 6, false, ((mkRat (792083) 1000000))⟩,
    ⟨24, 7, false, ((mkRat (438111) 500000))⟩,
    ⟨14, 13, true, ((mkRat (20743) 40000))⟩,
    ⟨15, 13, false, ((mkRat (169487) 200000))⟩,
    ⟨16, 12, false, ((mkRat (819291) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (1537) 6250))⟩,
    ⟨25, 6, false, ((mkRat (732007) 1000000))⟩,
    ⟨26, 7, true, ((mkRat (42713) 125000))⟩,
    ⟨19, 12, true, ((mkRat (46271) 100000))⟩,
    ⟨27, 7, false, ((mkRat (83983) 100000))⟩,
    ⟨20, 1, false, ((mkRat (185869) 200000))⟩,
    ⟨22, 8, true, ((mkRat (185617) 250000))⟩,
    ⟨22, 11, true, ((mkRat (795281) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (300211) 1000000))⟩,
    ⟨28, 3, true, ((mkRat (10007) 100000))⟩,
    ⟨3, 10, false, ((mkRat (167709) 200000))⟩,
    ⟨4, 9, true, ((mkRat (122047) 200000))⟩,
    ⟨5, 10, true, ((mkRat (498761) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (174813) 200000))⟩,
    ⟨23, 0, false, ((mkRat (18571) 20000))⟩,
    ⟨29, 4, false, ((mkRat (73611) 100000))⟩,
    ⟨30, 5, true, ((mkRat (10007) 100000))⟩,
    ⟨14, 13, true, ((mkRat (68009) 125000))⟩,
    ⟨15, 13, false, ((mkRat (105739) 125000))⟩,
    ⟨16, 12, false, ((mkRat (20271) 25000))⟩,
    ⟨17, 6, true, ((mkRat (267863) 1000000))⟩,
    ⟨25, 6, false, ((mkRat (704597) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (47977) 100000))⟩,
    ⟨18, 5, false, ((mkRat (203227) 1000000))⟩,
    ⟨26, 7, true, ((mkRat (364949) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (475107) 1000000))⟩,
    ⟨27, 7, false, ((mkRat (832781) 1000000))⟩,
    ⟨20, 1, false, ((mkRat (18571) 20000))⟩,
    ⟨21, 2, false, ((mkRat (397727) 1000000))⟩,
    ⟨21, 3, false, ((mkRat (56369) 250000))⟩,
    ⟨22, 8, true, ((mkRat (770747) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (205433) 250000))⟩],
    [((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (300211) 1000000), (mkRat (397727) 1000000)), ((mkRat (10007) 100000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (73611) 100000)), ((mkRat (10007) 100000), (mkRat (203227) 1000000)), ((mkRat (267863) 1000000), (mkRat (704597) 1000000)), ((mkRat (364949) 1000000), (mkRat (832781) 1000000)), ((mkRat (770747) 1000000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (205433) 250000), 1), ((mkRat (475107) 1000000), (mkRat (20271) 25000)), ((mkRat (68009) 125000), (mkRat (105739) 125000))]⟩⟩

def bittt_node_rpmpmmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-84711748981) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-5539475983) 25000000000)),
    .box (0, 4, 5) false ((mkRat (-108486797237) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-20022717811) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-8886692059) 31250000000)),
    .box (0, 5, 7) true ((mkRat (-1790908919) 20000000000)),
    .box (0, 5, 8) true ((mkRat (-8953095077) 40000000000)),
    .box (0, 5, 9) true ((mkRat (-2406121069) 25000000000)),
    .box (1, 2, 9) true ((mkRat (-1683071159) 20000000000)),
    .box (1, 3, 5) false ((mkRat (-5017926197) 25000000000)),
    .box (1, 5, 7) true ((mkRat (-79144355323) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-283133026823) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-61587933981) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (82557202283) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (33475998501) 500000000000)),
    .box (2, 4, 9) false ((mkRat (4432507667) 62500000000)),
    .box (2, 5, 7) false ((mkRat (47466047) 1600000000)),
    .box (2, 5, 8) false ((mkRat (41171593517) 500000000000)),
    .box (2, 5, 9) false ((mkRat (20138568369) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-1312154703) 250000000000)),
    .box (2, 7, 9) true ((mkRat (30828344743) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-129891877413) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-2865873539) 20000000000)),
    .box (3, 5, 9) false ((mkRat (-1508212041) 20000000000)),
    .box (4, 5, 7) true ((mkRat (-235429949473) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (33913097589) 1000000000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 3, 8), [9], 6, ((1, 3, 6), false)⟩ true ((mkRat (31816116557) 50000000000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (2658303227) 4000000000)),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 1, 2, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), false),
    .support ⟨(6, 8, 9), [], 0, ((0, 6, 9), false)⟩ 0 2 true],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (693303) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (33262598031) 100000000000))),
    (.floor (0, 1, 6) false, ((mkRat (185710221489) 1000000000000))),
    (.cost (0, 2, 3) true [5], ((mkRat (279) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (693303) 1000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (142427315199) 250000000000))),
    (.floor (0, 2, 9) true, ((mkRat (47150843727) 125000000000))),
    (.floor (0, 3, 4) true, ((mkRat (227580526737) 250000000000))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (97644002557) 200000000000))),
    (.floor (0, 3, 9) true, ((mkRat (5539475983) 25000000000))),
    (.floor (0, 4, 5) false, ((mkRat (108486797237) 250000000000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (1641487117) 5000000000))),
    (.floor (1, 2, 4) true, ((mkRat (2849129957) 20000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (12456945761) 100000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 5) false, ((mkRat (10686263911) 100000000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (141260274307) 500000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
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
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (18571) 20000))),
    (.cap (0, 1, 8) false .box, ((mkRat (3114523839) 4000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (7386188117) 20000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (96995788523) 100000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (850266461429) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (18907856969) 25000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (173229852697) 200000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (24708113237) 62500000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (57380704929) 100000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (542641781391) 1000000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (1452977367) 2500000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (20671067271) 40000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (464369706169) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (2658303227) 4000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [17, 6, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (4149) 8000))⟩⟩,
    ⟨.relation (.fan (0, 2, 3) 5), [46, 26, 6], ⟨areaIndex (0, 3, 5), false, ((mkRat (18331) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [56, 36, 41], ⟨areaIndex (3, 5, 9), false, ((mkRat (27837) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 8⟩), [11, 3, 0, 14, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (199253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [7, 10, 6, 11, 46], ⟨areaIndex (0, 5, 8), true, ((mkRat (266409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 9⟩), [8, 10, 6, 12, 46], ⟨areaIndex (0, 5, 9), true, ((mkRat (150787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [19, 61, 20, 9, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (23581) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 9, 29, 4, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (149731) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 8⟩), [30, 10, 32, 9, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (164611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [31, 11, 36, 9, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (251683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [31, 32, 66, 36, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (6841) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [30, 1, 23, 9, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (36561) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [30, 1, 23, 9, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (279783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [64, 13, 37, 9, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (2337) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 9⟩), [36, 62, 11, 41, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (15113) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 8⟩), [31, 41, 36, 38, 60], ⟨areaIndex (4, 8, 9), true, ((mkRat (3107) 25000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [66, 14, 37, 11, 64, 62, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (4439) 31250))⟩⟩,
    ⟨.relation (.six 1 2 0 3 6 8), [33, 58, 14, 15, 11, 18, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (31841) 125000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [0, 37, 20, 13, 75, 21, 54], ⟨areaIndex (0, 1, 6), true, ((mkRat (113607) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [33, 13, 14, 66, 11, 37, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (29657) 100000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 8 9), [14, 38, 42, 13, 72, 37, 57], ⟨areaIndex (0, 6, 9), true, ((mkRat (60459) 500000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [20, 70, 77, 23, 76, 30, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (25199) 200000))⟩⟩,
    ⟨.relation (.six 5 9 0 3 6 8), [77, 41, 33, 63, 14, 68, 48], ⟨areaIndex (5, 6, 9), true, ((mkRat (1467) 15625))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 79, 25, 14, 5, 33, 47], ⟨areaIndex (2, 6, 8), true, ((mkRat (8211) 31250))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [66, 14, 13, 33, 10, 79, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (168467) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [9, 41, 13, 36, 10, 73, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (234991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [36, 67, 83], ⟨areaIndex (0, 3, 8), true, ((mkRat (289837) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [79, 71, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (90539) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [39, 71, 78], ⟨areaIndex (0, 4, 9), true, ((mkRat (223809) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [64, 74, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (352953) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 36, 73], ⟨areaIndex (3, 4, 8), true, ((mkRat (7757) 25000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [36, 68, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (9233) 31250))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [37, 79, 82], ⟨areaIndex (4, 5, 8), true, ((mkRat (193731) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [37, 39, 80], ⟨areaIndex (4, 5, 9), true, ((mkRat (17493) 62500))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [33, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (6903) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [44, 20, 77, 76, 85, 23, 88], ⟨areaIndex (4, 6, 8), true, ((mkRat (182193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [44, 20, 77, 76, 86, 24, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (128517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 8, true⟩, [46, 26, 10, 6, 7, 84], ⟨areaIndex (0, 5, 8), true, ((mkRat (289439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 9, true⟩, [46, 26, 10, 6, 8, 67], ⟨areaIndex (0, 5, 9), true, ((mkRat (158367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 1, 4, true⟩, [46, 26, 10, 6, 1, 16, 69], ⟨areaIndex (1, 4, 5), true, ((mkRat (59431) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 6, 8, true⟩, [46, 26, 10, 6, 14, 81, 33], ⟨areaIndex (5, 6, 8), true, ((mkRat (36517) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [48, 36, 83, 67, 85, 88], ⟨areaIndex (4, 8, 9), true, ((mkRat (135267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [49, 93, 14, 71, 10, 87, 89], ⟨areaIndex (3, 5, 6), true, ((mkRat (187523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [49, 93, 14, 71, 96, 91, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (131727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [54, 37, 100, 92, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (12299) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [54, 37, 100, 92, 9, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (248749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 99, 36, 31, 9, 84], ⟨areaIndex (0, 3, 9), true, ((mkRat (134071) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [55, 99, 36, 31, 10, 13, 95], ⟨areaIndex (0, 5, 9), true, ((mkRat (47427) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [55, 99, 36, 31, 87, 89], ⟨areaIndex (3, 5, 9), true, ((mkRat (7293) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 4, true⟩, [56, 41, 36, 106, 9, 13, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (267031) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [56, 41, 36, 106, 69, 97, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (54421) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [56, 41, 36, 106, 88, 90], ⟨areaIndex (4, 8, 9), true, ((mkRat (139737) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 104, 83], ⟨areaIndex (0, 3, 8), true, ((mkRat (596133) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [93, 103, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (261971) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [92, 100, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (418583) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 36, 109], ⟨areaIndex (3, 4, 8), true, ((mkRat (325737) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [36, 106, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (9459) 31250))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 93, 98], ⟨areaIndex (4, 5, 8), true, ((mkRat (228889) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [37, 94, 101], ⟨areaIndex (4, 5, 9), true, ((mkRat (88311) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [110, 13, 10, 111, 47], ⟨areaIndex (0, 5, 8), true, ((mkRat (158469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 14, 110, 103, 49], ⟨areaIndex (0, 3, 6), true, ((mkRat (308003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [69, 118, 20, 9, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (139683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [31, 110, 36, 9, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (4236) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [31, 114, 112, 36, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (129801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [113, 1, 23, 9, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (151991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [119, 13, 37, 9, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (6249) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [113, 41, 36, 115, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (31383) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [122, 14, 22, 110, 20, 111, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (2374) 15625))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [112, 14, 37, 110, 125, 117, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (188443) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [113, 102, 111, 20, 110, 22, 47], ⟨areaIndex (1, 6, 8), true, ((mkRat (189999) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [33, 13, 14, 112, 110, 37, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (20261) 62500))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 93, 25, 14, 5, 33, 47], ⟨areaIndex (2, 6, 8), true, ((mkRat (278917) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [9, 41, 13, 36, 10, 124, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (240213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [36, 120, 130], ⟨areaIndex (0, 3, 8), true, ((mkRat (604317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [93, 123, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (525153) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [125, 126, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (433379) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 36, 124], ⟨areaIndex (3, 4, 8), true, ((mkRat (68583) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [36, 121, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (315801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [44, 20, 128, 102, 132, 23, 134], ⟨areaIndex (4, 6, 8), true, ((mkRat (202487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [44, 20, 128, 102, 107, 108, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (28541) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 1, 4, true⟩, [46, 26, 10, 6, 1, 16, 122], ⟨areaIndex (1, 4, 5), true, ((mkRat (120309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 6, 8, true⟩, [46, 26, 10, 6, 14, 129, 33], ⟨areaIndex (5, 6, 8), true, ((mkRat (5833) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [49, 136, 14, 123, 10, 133, 135], ⟨areaIndex (3, 5, 6), true, ((mkRat (208489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [49, 136, 14, 123, 105, 116, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (37723) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [54, 37, 140, 125, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (251701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [54, 37, 140, 125, 9, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (259109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 124, 36, 31, 9, 131], ⟨areaIndex (0, 3, 9), true, ((mkRat (4259) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [55, 124, 36, 31, 10, 13, 117], ⟨areaIndex (0, 5, 9), true, ((mkRat (194657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [55, 124, 36, 31, 133, 135], ⟨areaIndex (3, 5, 9), true, ((mkRat (134823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [56, 41, 36, 146, 134, 115], ⟨areaIndex (4, 8, 9), true, ((mkRat (32071) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 6, 8, true⟩, [56, 41, 36, 146, 33, 139], ⟨areaIndex (6, 8, 9), true, ((mkRat (93257) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [127, 142, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (5347) 10000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 144, 130], ⟨areaIndex (0, 3, 8), true, ((mkRat (605789) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [136, 143, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (138649) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [125, 140, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (18137) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 36, 147], ⟨areaIndex (3, 4, 8), true, ((mkRat (69271) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [36, 146, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (320823) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [36, 34, 148], ⟨areaIndex (3, 6, 8), true, ((mkRat (279257) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 136, 139], ⟨areaIndex (4, 5, 8), true, ((mkRat (482143) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [37, 137, 141], ⟨areaIndex (4, 5, 9), true, ((mkRat (386597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [150, 13, 10, 151, 47], ⟨areaIndex (0, 5, 8), true, ((mkRat (324197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [31, 150, 36, 9, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (272841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [31, 154, 152, 36, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (69667) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [153, 1, 23, 9, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (77263) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [153, 41, 36, 156, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (41481) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [36, 139, 155, 41, 56], ⟨areaIndex (6, 8, 9), true, ((mkRat (93309) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [161, 14, 22, 150, 20, 151, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (157053) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [138, 14, 37, 149, 22, 158, 49], ⟨areaIndex (1, 5, 6), true, ((mkRat (120407) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [153, 142, 151, 20, 150, 22, 47], ⟨areaIndex (1, 6, 8), true, ((mkRat (12571) 62500))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [155, 13, 14, 152, 150, 37, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (330571) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 136, 25, 14, 5, 155, 47], ⟨areaIndex (2, 6, 8), true, ((mkRat (142469) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [152, 14, 13, 155, 10, 136, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (7513) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [9, 41, 13, 36, 10, 162, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (48331) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [36, 159, 170], ⟨areaIndex (0, 3, 8), true, ((mkRat (75937) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [164, 140, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (229271) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 36, 162], ⟨areaIndex (3, 4, 8), true, ((mkRat (87981) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [36, 160, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (162667) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [36, 34, 163], ⟨areaIndex (3, 6, 8), true, ((mkRat (279309) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [37, 136, 169], ⟨areaIndex (4, 5, 8), true, ((mkRat (30207) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [44, 20, 167, 142, 151, 23, 173], ⟨areaIndex (4, 6, 8), true, ((mkRat (209417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 1, 4, true⟩, [46, 26, 10, 6, 1, 16, 161], ⟨areaIndex (1, 4, 5), true, ((mkRat (120947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 6, 8, true⟩, [46, 26, 10, 6, 14, 168, 175], ⟨areaIndex (5, 6, 8), true, ((mkRat (753) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [48, 36, 170, 159, 1, 161, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (55243) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [49, 177, 14, 143, 10, 172, 174], ⟨areaIndex (3, 5, 6), true, ((mkRat (43509) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [49, 177, 14, 143, 145, 157, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (629) 4000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [52, 181, 165, 20, 23, 173, 176], ⟨areaIndex (4, 6, 8), true, ((mkRat (6581) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [52, 181, 165, 20, 180, 31, 157], ⟨areaIndex (4, 6, 9), true, ((mkRat (73607) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [54, 37, 181, 164, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (253811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [54, 37, 181, 164, 9, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (26293) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 162, 36, 31, 9, 171], ⟨areaIndex (0, 3, 9), true, ((mkRat (273149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [55, 162, 36, 31, 10, 13, 158], ⟨areaIndex (0, 5, 9), true, ((mkRat (48991) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [55, 162, 36, 31, 172, 174], ⟨areaIndex (3, 5, 9), true, ((mkRat (141067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [56, 41, 36, 189, 161, 178, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (55459) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [56, 41, 36, 189, 173, 176], ⟨areaIndex (4, 8, 9), true, ((mkRat (167273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 6, 8, true⟩, [56, 41, 36, 189, 175, 179], ⟨areaIndex (6, 8, 9), true, ((mkRat (46819) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [166, 185, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (547947) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 187, 170], ⟨areaIndex (0, 3, 8), true, ((mkRat (151951) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [183, 186, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (283261) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [164, 181, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (233799) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 36, 191], ⟨areaIndex (3, 4, 8), true, ((mkRat (353273) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [36, 189, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (327067) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [36, 34, 192], ⟨areaIndex (3, 6, 8), true, ((mkRat (139819) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 183, 179], ⟨areaIndex (4, 5, 8), true, ((mkRat (245921) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [37, 184, 182], ⟨areaIndex (4, 5, 9), true, ((mkRat (49683) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [194, 13, 10, 195, 47], ⟨areaIndex (0, 5, 8), true, ((mkRat (163121) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [31, 194, 36, 9, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (68301) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [31, 198, 196, 36, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (143009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [197, 1, 23, 9, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (155377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [197, 41, 36, 200, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (42313) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [36, 179, 199, 41, 56], ⟨areaIndex (6, 8, 9), true, ((mkRat (11713) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [205, 14, 22, 194, 20, 195, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (7941) 50000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [178, 14, 37, 193, 22, 202, 49], ⟨areaIndex (1, 5, 6), true, ((mkRat (61183) 500000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [200, 20, 198, 22, 197, 209, 54], ⟨areaIndex (1, 6, 8), true, ((mkRat (102709) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [199, 13, 14, 196, 194, 37, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (66617) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [196, 14, 13, 199, 10, 183, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (190131) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [9, 41, 13, 36, 10, 206, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (60547) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [36, 203, 213], ⟨areaIndex (0, 3, 8), true, ((mkRat (76049) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [208, 181, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (93873) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 36, 206], ⟨areaIndex (3, 4, 8), true, ((mkRat (88813) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [36, 204, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (329009) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [36, 34, 207], ⟨areaIndex (3, 6, 8), true, ((mkRat (34963) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [37, 183, 212], ⟨areaIndex (4, 5, 8), true, ((mkRat (493723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [44, 20, 211, 185, 195, 23, 216], ⟨areaIndex (4, 6, 8), true, ((mkRat (21211) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 1, 4, true⟩, [46, 26, 10, 6, 1, 16, 205], ⟨areaIndex (1, 4, 5), true, ((mkRat (60581) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [49, 220, 14, 186, 10, 215, 217], ⟨areaIndex (3, 5, 6), true, ((mkRat (221327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [49, 220, 14, 186, 188, 201, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (79657) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [52, 222, 209, 20, 23, 216, 219], ⟨areaIndex (4, 6, 8), true, ((mkRat (213873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [52, 222, 209, 20, 190, 31, 201], ⟨areaIndex (4, 6, 9), true, ((mkRat (149257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [54, 37, 222, 208, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (254539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [54, 37, 222, 208, 9, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (264249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 206, 36, 31, 9, 214], ⟨areaIndex (0, 3, 9), true, ((mkRat (27331) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [55, 206, 36, 31, 10, 13, 202], ⟨areaIndex (0, 5, 9), true, ((mkRat (49083) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [55, 206, 36, 31, 215, 217], ⟨areaIndex (3, 5, 9), true, ((mkRat (35919) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [56, 41, 36, 230, 205, 221, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (27783) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [56, 41, 36, 230, 216, 219], ⟨areaIndex (4, 8, 9), true, ((mkRat (6801) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 6, 8, true⟩, [56, 41, 36, 230, 218, 212], ⟨areaIndex (6, 8, 9), true, ((mkRat (47047) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [210, 226, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (552957) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 228, 213], ⟨areaIndex (0, 3, 8), true, ((mkRat (304249) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [224, 227, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (285561) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [208, 222, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (473147) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 36, 232], ⟨areaIndex (3, 4, 8), true, ((mkRat (14241) 40000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [36, 230, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (82419) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [36, 34, 233], ⟨areaIndex (3, 6, 8), true, ((mkRat (140047) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 224, 212], ⟨areaIndex (4, 5, 8), true, ((mkRat (124251) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [37, 225, 223], ⟨areaIndex (4, 5, 9), true, ((mkRat (401571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [235, 13, 10, 236, 47], ⟨areaIndex (0, 5, 8), true, ((mkRat (326993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [31, 235, 36, 9, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (273329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [31, 239, 237, 36, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (144477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [238, 1, 23, 9, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (38929) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [238, 41, 36, 241, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (170837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [36, 212, 240, 41, 56], ⟨areaIndex (6, 8, 9), true, ((mkRat (23543) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [246, 14, 22, 235, 20, 236, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (159493) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [221, 14, 37, 234, 22, 243, 49], ⟨areaIndex (1, 5, 6), true, ((mkRat (123101) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [241, 20, 239, 22, 238, 250, 54], ⟨areaIndex (1, 6, 8), true, ((mkRat (207691) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [237, 14, 13, 240, 10, 224, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (95591) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [9, 41, 13, 36, 10, 247, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (242441) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [36, 244, 253], ⟨areaIndex (0, 3, 8), true, ((mkRat (60877) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [249, 222, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (23691) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 36, 247], ⟨areaIndex (3, 4, 8), true, ((mkRat (356837) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [36, 245, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (330477) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [36, 34, 248], ⟨areaIndex (3, 6, 8), true, ((mkRat (70043) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [37, 224, 252], ⟨areaIndex (4, 5, 8), true, ((mkRat (99611) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 1, 4, true⟩, [46, 26, 10, 6, 1, 16, 246], ⟨areaIndex (1, 4, 5), true, ((mkRat (121247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [49, 224, 14, 227, 10, 255, 257], ⟨areaIndex (3, 5, 6), true, ((mkRat (222799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [49, 224, 14, 227, 229, 242, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (160163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [52, 261, 250, 20, 23, 256, 259], ⟨areaIndex (4, 6, 8), true, ((mkRat (215251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [52, 261, 250, 20, 231, 31, 242], ⟨areaIndex (4, 6, 9), true, ((mkRat (37513) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [54, 37, 261, 249, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (254817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [54, 37, 261, 249, 9, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (16547) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 247, 36, 31, 9, 254], ⟨areaIndex (0, 3, 9), true, ((mkRat (136689) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [55, 247, 36, 31, 10, 13, 243], ⟨areaIndex (0, 5, 9), true, ((mkRat (196467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [55, 247, 36, 31, 255, 257], ⟨areaIndex (3, 5, 9), true, ((mkRat (72371) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [56, 41, 36, 269, 246, 260, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (111217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [56, 41, 36, 269, 256, 259], ⟨areaIndex (4, 8, 9), true, ((mkRat (17121) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 6, 8, true⟩, [56, 41, 36, 269, 258, 252], ⟨areaIndex (6, 8, 9), true, ((mkRat (47199) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [251, 265, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (138877) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 267, 253], ⟨areaIndex (0, 3, 8), true, ((mkRat (608819) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [263, 266, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (573003) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [249, 261, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (118823) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 36, 271], ⟨areaIndex (3, 4, 8), true, ((mkRat (35721) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [36, 269, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (165371) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [36, 34, 272], ⟨areaIndex (3, 6, 8), true, ((mkRat (140199) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 263, 252], ⟨areaIndex (4, 5, 8), true, ((mkRat (499433) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [37, 264, 262], ⟨areaIndex (4, 5, 9), true, ((mkRat (80643) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [274, 13, 10, 275, 47], ⟨areaIndex (0, 5, 8), true, ((mkRat (327317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [31, 274, 36, 9, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (273387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [31, 278, 276, 36, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (29011) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [277, 1, 23, 9, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (155861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [277, 41, 36, 280, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (171561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [36, 252, 279, 41, 56], ⟨areaIndex (6, 8, 9), true, ((mkRat (23611) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [285, 14, 22, 274, 20, 275, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (159773) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [260, 14, 37, 273, 22, 282, 49], ⟨areaIndex (1, 5, 6), true, ((mkRat (24693) 200000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [280, 20, 278, 22, 277, 289, 54], ⟨areaIndex (1, 6, 8), true, ((mkRat (8349) 40000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [276, 14, 13, 279, 10, 263, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (23957) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [9, 41, 13, 36, 10, 286, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (242557) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [36, 283, 292], ⟨areaIndex (0, 3, 8), true, ((mkRat (38059) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [288, 261, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (118893) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 36, 286], ⟨areaIndex (3, 4, 8), true, ((mkRat (357561) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [36, 284, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (66211) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [36, 34, 287], ⟨areaIndex (3, 6, 8), true, ((mkRat (70111) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [37, 263, 291], ⟨areaIndex (4, 5, 8), true, ((mkRat (499907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 1, 4, true⟩, [46, 26, 10, 6, 1, 16, 285], ⟨areaIndex (1, 4, 5), true, ((mkRat (121283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [49, 263, 14, 266, 10, 294, 296], ⟨areaIndex (3, 5, 6), true, ((mkRat (1787) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [49, 263, 14, 266, 268, 281, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (10037) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [52, 300, 289, 20, 23, 295, 298], ⟨areaIndex (4, 6, 8), true, ((mkRat (107937) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [52, 300, 289, 20, 270, 31, 281], ⟨areaIndex (4, 6, 9), true, ((mkRat (150369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [54, 37, 300, 288, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (63733) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [54, 37, 300, 288, 9, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (264961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 286, 36, 31, 9, 293], ⟨areaIndex (0, 3, 9), true, ((mkRat (273409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [55, 286, 36, 31, 10, 13, 282], ⟨areaIndex (0, 5, 9), true, ((mkRat (7861) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [55, 286, 36, 31, 294, 296], ⟨areaIndex (3, 5, 9), true, ((mkRat (145161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [56, 41, 36, 308, 285, 299, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (111253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [56, 41, 36, 308, 295, 298], ⟨areaIndex (4, 8, 9), true, ((mkRat (85863) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 6, 8, true⟩, [56, 41, 36, 308, 297, 291], ⟨areaIndex (6, 8, 9), true, ((mkRat (23637) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [290, 304, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (556657) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 306, 292], ⟨areaIndex (0, 3, 8), true, ((mkRat (304483) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [302, 305, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (114767) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [288, 300, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (119037) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 36, 310], ⟨areaIndex (3, 4, 8), true, ((mkRat (178863) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [36, 308, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (331161) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [36, 34, 311], ⟨areaIndex (3, 6, 8), true, ((mkRat (70137) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 302, 291], ⟨areaIndex (4, 5, 8), true, ((mkRat (50053) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [37, 303, 301], ⟨areaIndex (4, 5, 9), true, ((mkRat (403961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [313, 13, 10, 314, 47], ⟨areaIndex (0, 5, 8), true, ((mkRat (327463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [31, 313, 36, 9, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (273413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [31, 317, 315, 36, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (36321) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [316, 1, 23, 9, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (6237) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [316, 41, 36, 319, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (42971) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [36, 291, 318, 41, 56], ⟨areaIndex (6, 8, 9), true, ((mkRat (11821) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [324, 14, 22, 313, 20, 314, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (159897) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [299, 14, 37, 312, 22, 321, 49], ⟨areaIndex (1, 5, 6), true, ((mkRat (123629) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [319, 20, 317, 22, 316, 328, 54], ⟨areaIndex (1, 6, 8), true, ((mkRat (104589) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [315, 14, 13, 318, 10, 302, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (38373) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [9, 41, 13, 36, 10, 325, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (242609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [36, 322, 331], ⟨areaIndex (0, 3, 8), true, ((mkRat (304511) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [327, 300, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (29767) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 36, 325], ⟨areaIndex (3, 4, 8), true, ((mkRat (89471) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [36, 323, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (82821) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [36, 34, 326], ⟨areaIndex (3, 6, 8), true, ((mkRat (35071) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [37, 302, 330], ⟨areaIndex (4, 5, 8), true, ((mkRat (500739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 1, 4, true⟩, [46, 26, 10, 6, 1, 16, 324], ⟨areaIndex (1, 4, 5), true, ((mkRat (1213) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [49, 302, 14, 305, 10, 333, 335], ⟨areaIndex (3, 5, 6), true, ((mkRat (223607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [49, 302, 14, 305, 307, 320, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (80393) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [52, 339, 328, 20, 23, 334, 337], ⟨areaIndex (4, 6, 8), true, ((mkRat (108077) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [52, 339, 328, 20, 309, 31, 320], ⟨areaIndex (4, 6, 9), true, ((mkRat (9407) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [54, 37, 339, 327, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (31873) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [54, 37, 339, 327, 9, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (265053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 325, 36, 31, 9, 332], ⟨areaIndex (0, 3, 9), true, ((mkRat (273423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [55, 325, 36, 31, 10, 13, 321], ⟨areaIndex (0, 5, 9), true, ((mkRat (196551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [55, 325, 36, 31, 333, 335], ⟨areaIndex (3, 5, 9), true, ((mkRat (145329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [56, 41, 36, 347, 324, 338, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (111269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [56, 41, 36, 347, 334, 337], ⟨areaIndex (4, 8, 9), true, ((mkRat (171957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 6, 8, true⟩, [56, 41, 36, 347, 336, 330], ⟨areaIndex (6, 8, 9), true, ((mkRat (47307) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [329, 343, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (278581) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 345, 331], ⟨areaIndex (0, 3, 8), true, ((mkRat (76129) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [341, 344, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (574207) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [327, 339, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (59563) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 36, 349], ⟨areaIndex (3, 4, 8), true, ((mkRat (357957) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [36, 347, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (331329) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [36, 34, 350], ⟨areaIndex (3, 6, 8), true, ((mkRat (140307) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 341, 330], ⟨areaIndex (4, 5, 8), true, ((mkRat (501019) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [37, 342, 340], ⟨areaIndex (4, 5, 9), true, ((mkRat (202149) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [31, 352, 36, 9, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (10937) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [31, 356, 354, 36, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (72689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [355, 1, 23, 9, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (155953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [356, 13, 358, 10, 54], ⟨areaIndex (0, 5, 8), true, ((mkRat (163779) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [355, 41, 36, 358, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (43007) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [36, 330, 357, 41, 56], ⟨areaIndex (6, 8, 9), true, ((mkRat (2957) 31250))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [362, 14, 22, 352, 20, 353, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (159953) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [338, 14, 37, 351, 22, 363, 49], ⟨areaIndex (1, 5, 6), true, ((mkRat (24741) 200000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [358, 20, 356, 22, 355, 367, 54], ⟨areaIndex (1, 6, 8), true, ((mkRat (209379) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [354, 14, 13, 357, 10, 341, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (38391) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [9, 41, 13, 36, 10, 364, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (30329) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [36, 360, 370], ⟨areaIndex (0, 3, 8), true, ((mkRat (609057) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [366, 339, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (5957) 12500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 36, 364], ⟨areaIndex (3, 4, 8), true, ((mkRat (89507) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [36, 361, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (165689) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [36, 34, 365], ⟨areaIndex (3, 6, 8), true, ((mkRat (17539) 62500))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [37, 341, 369], ⟨areaIndex (4, 5, 8), true, ((mkRat (501109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 1, 4, true⟩, [46, 26, 10, 6, 1, 16, 362], ⟨areaIndex (1, 4, 5), true, ((mkRat (121307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [49, 341, 14, 344, 10, 372, 374], ⟨areaIndex (3, 5, 6), true, ((mkRat (27963) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [49, 341, 14, 344, 346, 359, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (160873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [52, 378, 367, 20, 23, 373, 376], ⟨areaIndex (4, 6, 8), true, ((mkRat (5407) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [52, 378, 367, 20, 348, 31, 359], ⟨areaIndex (4, 6, 9), true, ((mkRat (9411) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [54, 37, 378, 366, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (255007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [54, 37, 378, 366, 9, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (53019) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 364, 36, 31, 9, 371], ⟨areaIndex (0, 3, 9), true, ((mkRat (27343) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [55, 364, 36, 31, 10, 13, 363], ⟨areaIndex (0, 5, 9), true, ((mkRat (24571) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [55, 364, 36, 31, 372, 374], ⟨areaIndex (3, 5, 9), true, ((mkRat (145397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [56, 41, 36, 386, 362, 377, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (27819) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [56, 41, 36, 386, 373, 376], ⟨areaIndex (4, 8, 9), true, ((mkRat (8603) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 6, 8, true⟩, [56, 41, 36, 386, 375, 369], ⟨areaIndex (6, 8, 9), true, ((mkRat (23661) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [368, 382, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (278693) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 384, 370], ⟨areaIndex (0, 3, 8), true, ((mkRat (304531) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [380, 383, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (919) 1600))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [366, 378, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (476657) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 36, 388], ⟨areaIndex (3, 4, 8), true, ((mkRat (17903) 50000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [36, 386, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (331397) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [36, 34, 389], ⟨areaIndex (3, 6, 8), true, ((mkRat (70161) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 380, 369], ⟨areaIndex (4, 5, 8), true, ((mkRat (100247) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [37, 381, 379], ⟨areaIndex (4, 5, 9), true, ((mkRat (404449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [31, 395, 393, 36, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (72709) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [394, 1, 23, 9, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (77983) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [395, 13, 397, 10, 54], ⟨areaIndex (0, 5, 8), true, ((mkRat (327643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [394, 41, 36, 397, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (43023) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [36, 369, 396, 41, 56], ⟨areaIndex (6, 8, 9), true, ((mkRat (11831) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [400, 14, 22, 391, 20, 392, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (79989) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [377, 14, 37, 390, 22, 401, 49], ⟨areaIndex (1, 5, 6), true, ((mkRat (123743) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [397, 20, 395, 22, 394, 405, 54], ⟨areaIndex (1, 6, 8), true, ((mkRat (20947) 100000))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [396, 13, 14, 393, 391, 37, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (167593) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [393, 14, 13, 396, 10, 380, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (38399) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 5), [9, 41, 13, 36, 10, 402, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (121321) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [36, 384, 409], ⟨areaIndex (0, 3, 8), true, ((mkRat (38067) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [404, 378, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (238341) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 36, 402], ⟨areaIndex (3, 4, 8), true, ((mkRat (89523) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [36, 399, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (165709) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [36, 34, 403], ⟨areaIndex (3, 6, 8), true, ((mkRat (35081) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [37, 380, 408], ⟨areaIndex (4, 5, 8), true, ((mkRat (20051) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 1, 4, true⟩, [46, 26, 10, 6, 1, 16, 400], ⟨areaIndex (1, 4, 5), true, ((mkRat (12131) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [49, 380, 14, 383, 10, 411, 413], ⟨areaIndex (3, 5, 6), true, ((mkRat (223747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [49, 380, 14, 383, 385, 398, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (80457) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [52, 417, 405, 20, 23, 412, 415], ⟨areaIndex (4, 6, 8), true, ((mkRat (216339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [52, 417, 405, 20, 387, 31, 398], ⟨areaIndex (4, 6, 9), true, ((mkRat (37651) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [54, 37, 417, 404, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (255017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [54, 37, 417, 404, 9, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (132557) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 5, false⟩, [54, 37, 417, 404, 10, 13], ⟨areaIndex (0, 5, 6), true, ((mkRat (90971) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 402, 36, 31, 9, 410], ⟨areaIndex (0, 3, 9), true, ((mkRat (34179) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [55, 402, 36, 31, 10, 13, 401], ⟨areaIndex (0, 5, 9), true, ((mkRat (24573) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [55, 402, 36, 31, 20, 22, 406], ⟨areaIndex (1, 6, 9), true, ((mkRat (2849) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [55, 402, 36, 31, 411, 413], ⟨areaIndex (3, 5, 9), true, ((mkRat (145427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [56, 41, 36, 427, 407, 423, 14], ⟨areaIndex (0, 6, 9), true, ((mkRat (31863) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [56, 41, 36, 427, 412, 415], ⟨areaIndex (4, 8, 9), true, ((mkRat (86053) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 6, 8, true⟩, [56, 41, 36, 427, 414, 408], ⟨areaIndex (6, 8, 9), true, ((mkRat (1479) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [406, 421, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (557487) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [426, 421, 428], ⟨areaIndex (0, 1, 9), true, ((mkRat (132073) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [28, 6, 423], ⟨areaIndex (0, 2, 6), true, ((mkRat (183971) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 424, 409], ⟨areaIndex (0, 3, 8), true, ((mkRat (304537) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [419, 422, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (574453) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [420, 422, 428], ⟨areaIndex (0, 4, 9), true, ((mkRat (575033) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [404, 417, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (19069) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 36, 429], ⟨areaIndex (3, 4, 8), true, ((mkRat (179053) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [36, 427, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (331427) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [36, 34, 430], ⟨areaIndex (3, 6, 8), true, ((mkRat (17541) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 419, 408], ⟨areaIndex (4, 5, 8), true, ((mkRat (250667) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [37, 420, 418], ⟨areaIndex (4, 5, 9), true, ((mkRat (202259) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [31, 439, 437, 36, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (36359) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [438, 1, 23, 9, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (155971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [439, 13, 441, 10, 54], ⟨areaIndex (0, 5, 8), true, ((mkRat (163841) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 9⟩), [438, 41, 36, 441, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (172121) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [444, 14, 22, 434, 20, 435, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (15999) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 5 6), [416, 14, 37, 431, 22, 445, 49], ⟨areaIndex (1, 5, 6), true, ((mkRat (123761) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [441, 20, 439, 22, 438, 448, 54], ⟨areaIndex (1, 6, 8), true, ((mkRat (209511) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [440, 13, 14, 437, 434, 37, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (67041) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [437, 14, 13, 440, 10, 419, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (192013) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [449, 45, 14], ⟨areaIndex (0, 1, 6), false, ((mkRat (11903) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [437, 47, 59], ⟨areaIndex (0, 4, 5), false, ((mkRat (676543) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [447, 417, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (476737) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 36, 446], ⟨areaIndex (3, 4, 8), true, ((mkRat (358121) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [36, 443, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (82859) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [37, 419, 451], ⟨areaIndex (4, 5, 8), true, ((mkRat (62669) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 5, true⟩, [49, 419, 14, 422, 10, 454, 456], ⟨areaIndex (3, 5, 6), true, ((mkRat (111883) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [49, 419, 14, 422, 65, 29, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (10933) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [49, 419, 14, 422, 425, 442, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (32187) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [52, 458, 448, 20, 23, 455, 457], ⟨areaIndex (4, 6, 8), true, ((mkRat (108183) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [54, 37, 458, 447, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (127511) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [55, 446, 36, 31, 454, 456], ⟨areaIndex (3, 5, 9), true, ((mkRat (909) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 8, true⟩, [56, 41, 36, 463, 455, 457], ⟨areaIndex (4, 8, 9), true, ((mkRat (172127) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-279) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 435 (0, 4, 8) false, [((mkRat (-574453) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 35 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 29 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 455 (3, 4, 8) false, [((mkRat (-1358121) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 40 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 23 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 6 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 457 (4, 5, 8) true, [((mkRat (-62669) 125000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 447 (3, 4, 6) true, [((mkRat (84001) 100000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 433 (0, 2, 6) true, [((mkRat (-183971) 500000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 459 (3, 6, 7) false, [((mkRat (-10933) 62500), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 461 (4, 6, 8) true, [((mkRat (-108183) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 462 (0, 1, 6) false, [((mkRat (-127511) 500000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 452 (0, 1, 6) false, [((mkRat (11903) 25000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 464 (4, 8, 9) false, [((mkRat (-172127) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 31 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 432 (0, 1, 9) false, [((mkRat (-132073) 250000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 36 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 458 (3, 5, 6) false, [((mkRat (-111883) 500000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 37 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 451 (5, 6, 8) false, [((mkRat (-192013) 1000000), []), (-1, [4, 7]), (1, [4, 11]), (1, [5, 6]), (-1, [5, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 460 (5, 6, 9) false, [((mkRat (-32187) 200000), []), (-1, [4, 7]), (1, [4, 13]), (1, [5, 6]), (-1, [5, 12]), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 10 (0, 3, 5) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 14 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 450 (0, 3, 6) true, [((mkRat (-67041) 200000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 453 (0, 4, 5) false, [((mkRat (676543) 1000000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 436 (0, 4, 9) false, [((mkRat (-575033) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 454 (3, 4, 5) true, [((mkRat (523263) 1000000), []), (-1, [2, 3]), (1, [2, 4]), (1, [3, 5]), (-1, [4]), (-1, [5])]⟩,
    ⟨.endpoint 456 (3, 5, 8) false, [((mkRat (-82859) 250000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 442 (4, 5, 9) true, [((mkRat (-202259) 500000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 20 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 41 (5, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [4, 13]), (1, [5, 10]), (-1, [5, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.endpoint 43 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (350743) 500000))⟩,
    ⟨0, 2, true, ((mkRat (75117) 250000))⟩,
    ⟨1, 10, true, ((mkRat (656683) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (25039) 250000))⟩,
    ⟨3, 8, true, ((mkRat (800627) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (418933) 500000))⟩,
    ⟨4, 9, true, ((mkRat (610521) 1000000))⟩,
    ⟨5, 11, true, ((mkRat (82449) 100000))⟩,
    ⟨6, 9, false, ((mkRat (174787) 200000))⟩,
    ⟨7, 0, false, ((mkRat (456379) 500000))⟩,
    ⟨8, 4, false, ((mkRat (36243) 50000))⟩,
    ⟨9, 5, true, ((mkRat (25039) 250000))⟩,
    ⟨10, 10, true, ((mkRat (65731) 100000))⟩,
    ⟨11, 7, false, ((mkRat (30419) 40000))⟩,
    ⟨12, 7, true, ((mkRat (198127) 500000))⟩,
    ⟨13, 6, false, ((mkRat (138993) 200000))⟩,
    ⟨14, 7, false, ((mkRat (353353) 500000))⟩,
    ⟨15, 6, true, ((mkRat (279397) 1000000))⟩,
    ⟨16, 6, false, ((mkRat (343371) 500000))⟩,
    ⟨17, 13, false, ((mkRat (383337) 500000))⟩,
    ⟨18, 12, true, ((mkRat (533241) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (55087) 100000))⟩,
    ⟨19, 12, true, ((mkRat (289393) 500000))⟩,
    ⟨20, 12, false, ((mkRat (404509) 500000))⟩,
    ⟨21, 7, true, ((mkRat (415671) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (163619) 500000))⟩,
    ⟨23, 6, false, ((mkRat (587649) 1000000))⟩,
    ⟨24, 6, false, ((mkRat (56579) 100000))⟩,
    ⟨25, 4, true, ((mkRat (485649) 1000000))⟩,
    ⟨25, 5, false, ((mkRat (195297) 1000000))⟩,
    ⟨26, 7, true, ((mkRat (43301) 100000))⟩,
    ⟨27, 7, true, ((mkRat (433529) 1000000))⟩,
    ⟨28, 4, false, ((mkRat (360289) 500000))⟩,
    ⟨29, 12, true, ((mkRat (126041) 200000))⟩,
    ⟨30, 4, false, ((mkRat (81629) 125000))⟩,
    ⟨31, 4, false, ((mkRat (312167) 500000))⟩,
    ⟨32, 12, true, ((mkRat (129931) 200000))⟩,
    ⟨33, 7, false, ((mkRat (651221) 1000000))⟩,
    ⟨34, 12, true, ((mkRat (674981) 1000000))⟩,
    ⟨35, 0, true, ((mkRat (350743) 500000))⟩,
    ⟨35, 1, false, ((mkRat (456379) 500000))⟩,
    ⟨36, 2, false, ((mkRat (397669) 1000000))⟩,
    ⟨36, 3, false, ((mkRat (225191) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (175397) 250000))⟩,
    ⟨0, 2, true, ((mkRat (305667) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (101889) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (401951) 500000))⟩,
    ⟨3, 10, false, ((mkRat (167269) 200000))⟩,
    ⟨4, 9, true, ((mkRat (616319) 1000000))⟩,
    ⟨5, 11, true, ((mkRat (415469) 500000))⟩,
    ⟨6, 9, false, ((mkRat (27293) 31250))⟩,
    ⟨7, 0, false, ((mkRat (910123) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (101889) 1000000))⟩,
    ⟨10, 10, true, ((mkRat (330059) 500000))⟩,
    ⟨37, 8, true, ((mkRat (6971) 8000))⟩,
    ⟨17, 13, false, ((mkRat (765641) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (278433) 500000))⟩,
    ⟨20, 12, false, ((mkRat (806851) 1000000))⟩,
    ⟨21, 7, true, ((mkRat (445839) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (354471) 1000000))⟩,
    ⟨23, 6, false, ((mkRat (108043) 200000))⟩,
    ⟨24, 6, false, ((mkRat (266463) 500000))⟩,
    ⟨25, 2, true, ((mkRat (62431) 200000))⟩,
    ⟨25, 4, true, ((mkRat (245039) 500000))⟩,
    ⟨25, 5, false, ((mkRat (155279) 1000000))⟩,
    ⟨26, 7, true, ((mkRat (463377) 1000000))⟩,
    ⟨31, 4, false, ((mkRat (622051) 1000000))⟩,
    ⟨33, 7, false, ((mkRat (635473) 1000000))⟩,
    ⟨34, 12, true, ((mkRat (679769) 1000000))⟩,
    ⟨35, 0, true, ((mkRat (175397) 250000))⟩,
    ⟨35, 1, false, ((mkRat (910123) 1000000))⟩,
    ⟨36, 2, false, ((mkRat (396507) 1000000))⟩,
    ⟨36, 3, false, ((mkRat (106013) 500000))⟩,
    ⟨38, 11, true, ((mkRat (417583) 500000))⟩,
    ⟨0, 1, true, ((mkRat (175911) 250000))⟩,
    ⟨2, 3, true, ((mkRat (102183) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (83429) 100000))⟩,
    ⟨4, 9, true, ((mkRat (155727) 250000))⟩,
    ⟨5, 11, true, ((mkRat (83799) 100000))⟩,
    ⟨6, 9, false, ((mkRat (87297) 100000))⟩,
    ⟨7, 0, false, ((mkRat (226437) 250000))⟩,
    ⟨9, 5, true, ((mkRat (102183) 1000000))⟩,
    ⟨10, 10, true, ((mkRat (132119) 200000))⟩,
    ⟨37, 8, true, ((mkRat (21899) 25000))⟩,
    ⟨17, 13, false, ((mkRat (764889) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (140929) 250000))⟩,
    ⟨20, 12, false, ((mkRat (25131) 31250))⟩,
    ⟨22, 6, true, ((mkRat (181629) 500000))⟩,
    ⟨24, 6, false, ((mkRat (262889) 500000))⟩,
    ⟨25, 2, true, ((mkRat (313773) 1000000))⟩,
    ⟨25, 4, true, ((mkRat (15383) 31250))⟩,
    ⟨25, 5, false, ((mkRat (9603) 62500))⟩,
    ⟨26, 6, false, ((mkRat (65211) 125000))⟩,
    ⟨26, 7, true, ((mkRat (476341) 1000000))⟩,
    ⟨31, 4, false, ((mkRat (621669) 1000000))⟩,
    ⟨33, 7, false, ((mkRat (627763) 1000000))⟩,
    ⟨34, 12, true, ((mkRat (682377) 1000000))⟩,
    ⟨35, 0, true, ((mkRat (175911) 250000))⟩,
    ⟨35, 1, false, ((mkRat (226437) 250000))⟩,
    ⟨36, 2, false, ((mkRat (39631) 100000))⟩,
    ⟨36, 3, false, ((mkRat (210169) 1000000))⟩],
    [((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (313773) 1000000), (mkRat (39631) 100000)), ((mkRat (102183) 1000000), (mkRat (210169) 1000000)), ((mkRat (15383) 31250), (mkRat (621669) 1000000)), ((mkRat (102183) 1000000), (mkRat (9603) 62500)), ((mkRat (181629) 500000), (mkRat (65211) 125000)), ((mkRat (476341) 1000000), (mkRat (627763) 1000000)), ((mkRat (21899) 25000), 1), ((mkRat (155727) 250000), (mkRat (87297) 100000)), ((mkRat (132119) 200000), (mkRat (83429) 100000)), ((mkRat (83799) 100000), 1), ((mkRat (682377) 1000000), (mkRat (25131) 31250)), ((mkRat (140929) 250000), (mkRat (764889) 1000000))]⟩⟩

def bittt_node_rpmpmmmmmStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]

def bittt_node_rpmpmmmmmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpmmmmmStage0SignData1 : List SignStep := (bittt_node_rpmpmmmmmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmmmmStage0Facts1 : List SFact := bittt_node_rpmpmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmStage0Facts0
theorem bittt_node_rpmpmmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts0 bittt_node_rpmpmmmmmStage0SignData1 = some bittt_node_rpmpmmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage0SignData2 : List SignStep := (bittt_node_rpmpmmmmmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmmmmStage0Facts2 : List SFact := bittt_node_rpmpmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmStage0Facts1
theorem bittt_node_rpmpmmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts1 bittt_node_rpmpmmmmmStage0SignData2 = some bittt_node_rpmpmmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage0SignData3 : List SignStep := (bittt_node_rpmpmmmmmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmmmmStage0Facts3 : List SFact := bittt_node_rpmpmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmStage0Facts2
theorem bittt_node_rpmpmmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts2 bittt_node_rpmpmmmmmStage0SignData3 = some bittt_node_rpmpmmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage0SignData4 : List SignStep := (bittt_node_rpmpmmmmmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmmmmStage0Facts4 : List SFact := bittt_node_rpmpmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmStage0Facts3
theorem bittt_node_rpmpmmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts3 bittt_node_rpmpmmmmmStage0SignData4 = some bittt_node_rpmpmmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage0SignData5 : List SignStep := (bittt_node_rpmpmmmmmStage0.signs.drop 32).take 2
def bittt_node_rpmpmmmmmStage0Facts5 : List SFact := bittt_node_rpmpmmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmStage0Facts4
theorem bittt_node_rpmpmmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts4 bittt_node_rpmpmmmmmStage0SignData5 = some bittt_node_rpmpmmmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts0 bittt_node_rpmpmmmmmStage0.signs = some bittt_node_rpmpmmmmmStage0Facts5 := by
  let chunks := bittt_node_rpmpmmmmmStage0SignData1 ++ (bittt_node_rpmpmmmmmStage0SignData2 ++ (bittt_node_rpmpmmmmmStage0SignData3 ++ (bittt_node_rpmpmmmmmStage0SignData4 ++ (bittt_node_rpmpmmmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts0 steps = some bittt_node_rpmpmmmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmmmmStage0Signs4_checked (bittt_node_rpmpmmmmmStage0Signs5_checked)))))

theorem bittt_node_rpmpmmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmmmmStage0.area.seeds (40,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Seeds_checked : bittt_node_rpmpmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmmStage0Seeds0_checked, bittt_node_rpmpmmmmmStage0Seeds1_checked, bittt_node_rpmpmmmmmStage0Seeds2_checked, bittt_node_rpmpmmmmmStage0Seeds3_checked, bittt_node_rpmpmmmmmStage0Seeds4_checked, bittt_node_rpmpmmmmmStage0Seeds5_checked]

def bittt_node_rpmpmmmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (307607) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (279) 1000))⟩,
    ⟨24, true, ((mkRat (307607) 1000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨28, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (7039044363) 28343750000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨258, true, ((mkRat (93) 1000))⟩,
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
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨234, false, ((mkRat (176582786893) 226750000000))⟩,
    ⟨345, false, ((mkRat (183395967079) 226750000000))⟩,
    ⟨25, false, ((mkRat (108211) 500000))⟩,
    ⟨15, true, ((mkRat (27113) 200000))⟩,
    ⟨45, true, ((mkRat (66191) 250000))⟩,
    ⟨58, true, ((mkRat (12187) 100000))⟩,
    ⟨234, true, ((mkRat (23573) 125000))⟩,
    ⟨37, true, ((mkRat (200037) 1000000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨46, true, ((mkRat (126807) 1000000))⟩,
    ⟨245, true, ((mkRat (24571) 250000))⟩,
    ⟨368, true, ((mkRat (127229) 1000000))⟩,
    ⟨12, true, ((mkRat (64313) 200000))⟩,
    ⟨24, true, ((mkRat (28503) 62500))⟩,
    ⟨28, true, ((mkRat (30787) 100000))⟩,
    ⟨38, true, ((mkRat (145507) 500000))⟩,
    ⟨36, true, ((mkRat (5289) 31250))⟩,
    ⟨13, true, ((mkRat (28503) 62500))⟩,
    ⟨15, true, ((mkRat (179707) 1000000))⟩,
    ⟨45, true, ((mkRat (299069) 1000000))⟩,
    ⟨56, true, ((mkRat (10359) 100000))⟩,
    ⟨58, true, ((mkRat (69201) 500000))⟩,
    ⟨345, false, ((mkRat (356559) 500000))⟩,
    ⟨358, true, ((mkRat (129759) 1000000))⟩,
    ⟨356, true, ((mkRat (119583) 1000000))⟩,
    ⟨367, true, ((mkRat (125991) 1000000))⟩,
    ⟨12, true, ((mkRat (365707) 1000000))⟩,
    ⟨24, true, ((mkRat (490353) 1000000))⟩,
    ⟨26, true, ((mkRat (28959) 100000))⟩,
    ⟨28, true, ((mkRat (162201) 500000))⟩,
    ⟨345, true, ((mkRat (305583) 1000000))⟩,
    ⟨15, true, ((mkRat (47477) 250000))⟩,
    ⟨45, true, ((mkRat (306997) 1000000))⟩,
    ⟨56, true, ((mkRat (106037) 1000000))⟩,
    ⟨58, true, ((mkRat (142223) 1000000))⟩,
    ⟨46, true, ((mkRat (14933) 100000))⟩,
    ⟨12, true, ((mkRat (93977) 250000))⟩,
    ⟨24, true, ((mkRat (498281) 1000000))⟩,
    ⟨26, true, ((mkRat (292037) 1000000))⟩,
    ⟨28, true, ((mkRat (328223) 1000000))⟩,
    ⟨36, true, ((mkRat (177157) 1000000))⟩,
    ⟨13, true, ((mkRat (498281) 1000000))⟩,
    ⟨15, true, ((mkRat (101013) 500000))⟩,
    ⟨45, true, ((mkRat (308829) 1000000))⟩,
    ⟨56, true, ((mkRat (108431) 1000000))⟩,
    ⟨58, true, ((mkRat (71553) 500000))⟩,
    ⟨356, true, ((mkRat (61789) 500000))⟩,
    ⟨12, true, ((mkRat (194013) 500000))⟩,
    ⟨24, true, ((mkRat (500113) 1000000))⟩,
    ⟨26, true, ((mkRat (294431) 1000000))⟩,
    ⟨28, true, ((mkRat (164553) 500000))⟩,
    ⟨345, true, ((mkRat (154789) 500000))⟩,
    ⟨15, true, ((mkRat (102413) 500000))⟩,
    ⟨45, true, ((mkRat (77313) 250000))⟩,
    ⟨56, true, ((mkRat (13623) 125000))⟩,
    ⟨58, true, ((mkRat (14331) 100000))⟩,
    ⟨46, true, ((mkRat (18703) 125000))⟩,
    ⟨12, true, ((mkRat (195413) 500000))⟩,
    ⟨24, true, ((mkRat (62567) 125000))⟩,
    ⟨26, true, ((mkRat (36873) 125000))⟩,
    ⟨28, true, ((mkRat (32931) 100000))⟩,
    ⟨36, true, ((mkRat (35789) 200000))⟩,
    ⟨13, true, ((mkRat (62567) 125000))⟩,
    ⟨15, true, ((mkRat (102997) 500000))⟩,
    ⟨45, true, ((mkRat (6187) 20000))⟩,
    ⟨56, true, ((mkRat (4381) 40000))⟩,
    ⟨58, true, ((mkRat (143357) 1000000))⟩,
    ⟨356, true, ((mkRat (124041) 1000000))⟩,
    ⟨12, true, ((mkRat (195997) 500000))⟩,
    ⟨24, true, ((mkRat (250317) 500000))⟩,
    ⟨26, true, ((mkRat (11821) 40000))⟩,
    ⟨28, true, ((mkRat (329357) 1000000))⟩,
    ⟨345, true, ((mkRat (310041) 1000000))⟩,
    ⟨15, true, ((mkRat (25783) 125000))⟩,
    ⟨45, true, ((mkRat (309373) 1000000))⟩,
    ⟨56, true, ((mkRat (2193) 20000))⟩,
    ⟨58, true, ((mkRat (17921) 125000))⟩,
    ⟨46, true, ((mkRat (3741) 25000))⟩,
    ⟨12, true, ((mkRat (49033) 125000))⟩,
    ⟨24, true, ((mkRat (500657) 1000000))⟩,
    ⟨26, true, ((mkRat (5913) 20000))⟩,
    ⟨28, true, ((mkRat (41171) 125000))⟩,
    ⟨36, true, ((mkRat (179349) 1000000))⟩,
    ⟨13, true, ((mkRat (500657) 1000000))⟩,
    ⟨15, true, ((mkRat (41271) 200000))⟩,
    ⟨45, true, ((mkRat (154689) 500000))⟩,
    ⟨56, true, ((mkRat (27443) 250000))⟩,
    ⟨58, true, ((mkRat (143371) 1000000))⟩,
    ⟨356, true, ((mkRat (62047) 500000))⟩,
    ⟨12, true, ((mkRat (78471) 200000))⟩,
    ⟨24, true, ((mkRat (250331) 500000))⟩,
    ⟨26, true, ((mkRat (73943) 250000))⟩,
    ⟨28, true, ((mkRat (329371) 1000000))⟩,
    ⟨345, true, ((mkRat (155047) 500000))⟩,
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
    ⟨356, true, ((mkRat (1241) 10000))⟩,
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
    ⟨268, true, ((mkRat (131849) 1000000))⟩,
    ⟨26, true, ((mkRat (147921) 500000))⟩,
    ⟨36, true, ((mkRat (35893) 200000))⟩,
    ⟨56, true, ((mkRat (27461) 250000))⟩,
    ⟨568, true, ((mkRat (1717) 15625))⟩,
    ⟨26, true, ((mkRat (73961) 250000))⟩]
theorem bittt_node_rpmpmmmmmStage0Records_eq : bittt_node_rpmpmmmmmStage0Records = bittt_node_rpmpmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmmmmStage0Area0_checked :
    bittt_node_rpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 bittt_node_rpmpmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Area1_checked :
    bittt_node_rpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 bittt_node_rpmpmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Area2_checked :
    bittt_node_rpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 bittt_node_rpmpmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Area3_checked :
    bittt_node_rpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 bittt_node_rpmpmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Area4_checked :
    bittt_node_rpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 bittt_node_rpmpmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Area5_checked :
    bittt_node_rpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 bittt_node_rpmpmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Area6_checked :
    bittt_node_rpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 bittt_node_rpmpmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Area7_checked :
    bittt_node_rpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 bittt_node_rpmpmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Area8_checked :
    bittt_node_rpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 bittt_node_rpmpmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Area9_checked :
    bittt_node_rpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 bittt_node_rpmpmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Area_checked :
    bittt_node_rpmpmmmmmStage0.area.check .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12)] bittt_node_rpmpmmmmmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmmStage0Area0_checked, bittt_node_rpmpmmmmmStage0Area1_checked, bittt_node_rpmpmmmmmStage0Area2_checked, bittt_node_rpmpmmmmmStage0Area3_checked, bittt_node_rpmpmmmmmStage0Area4_checked, bittt_node_rpmpmmmmmStage0Area5_checked, bittt_node_rpmpmmmmmStage0Area6_checked, bittt_node_rpmpmmmmmStage0Area7_checked, bittt_node_rpmpmmmmmStage0Area8_checked, bittt_node_rpmpmmmmmStage0Area9_checked]

theorem bittt_node_rpmpmmmmmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 bittt_node_rpmpmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 bittt_node_rpmpmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 bittt_node_rpmpmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmmmmStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 bittt_node_rpmpmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Factors_checked : bittt_node_rpmpmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 bittt_node_rpmpmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmmStage0Factors0_checked, bittt_node_rpmpmmmmmStage0Factors1_checked, bittt_node_rpmpmmmmmStage0Factors2_checked, bittt_node_rpmpmmmmmStage0Factors3_checked]

def bittt_node_rpmpmmmmmStage0CutData1 : List Cut := (bittt_node_rpmpmmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmmmmStage0CutBox1 : Box := [((mkRat (500663) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (108539) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0CutData1 = some bittt_node_rpmpmmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage0CutData2 : List Cut := (bittt_node_rpmpmmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmmmmStage0CutBox2 : Box := [((mkRat (500663) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (11027) 12500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (28367) 40000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage0CutBox1 bittt_node_rpmpmmmmmStage0CutData2 = some bittt_node_rpmpmmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage0CutData3 : List Cut := (bittt_node_rpmpmmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmmmmStage0CutBox3 : Box := [((mkRat (500663) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (206383) 1000000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (73961) 250000), (mkRat (907) 1000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (28367) 40000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage0CutBox2 bittt_node_rpmpmmmmmStage0CutData3 = some bittt_node_rpmpmmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage0CutData4 : List Cut := (bittt_node_rpmpmmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmmmmStage0CutBox4 : Box := [((mkRat (500663) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (206383) 1000000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (160951) 1000000), (mkRat (817811) 1000000)), ((mkRat (73961) 250000), (mkRat (907) 1000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (28367) 40000), 1), ((mkRat (404259) 1000000), (mkRat (873651) 1000000)), ((mkRat (240987) 500000), (mkRat (85507) 100000))]
theorem bittt_node_rpmpmmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage0CutBox3 bittt_node_rpmpmmmmmStage0CutData4 = some bittt_node_rpmpmmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage0CutData5 : List Cut := (bittt_node_rpmpmmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmmmmStage0CutBox5 : Box := [((mkRat (500663) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (207161) 1000000), (mkRat (817811) 1000000)), ((mkRat (73961) 250000), (mkRat (907) 1000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (28367) 40000), 1), ((mkRat (229801) 500000), (mkRat (827607) 1000000)), ((mkRat (240987) 500000), (mkRat (85507) 100000))]
theorem bittt_node_rpmpmmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage0CutBox4 bittt_node_rpmpmmmmmStage0CutData5 = some bittt_node_rpmpmmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage0CutData6 : List Cut := (bittt_node_rpmpmmmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmmmmStage0CutBox6 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (207161) 1000000), (mkRat (817811) 1000000)), ((mkRat (73961) 250000), (mkRat (907) 1000)), ((mkRat (185541) 250000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (795039) 1000000), 1), ((mkRat (229801) 500000), (mkRat (827607) 1000000)), ((mkRat (240987) 500000), (mkRat (85507) 100000))]
theorem bittt_node_rpmpmmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage0CutBox5 bittt_node_rpmpmmmmmStage0CutData6 = some bittt_node_rpmpmmmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage0CutData7 : List Cut := (bittt_node_rpmpmmmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmmmmStage0CutBox7 : Box := [((mkRat (693303) 1000000), (mkRat (185869) 200000)), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (207161) 1000000), (mkRat (792083) 1000000)), ((mkRat (73961) 250000), (mkRat (438111) 500000)), ((mkRat (185541) 250000), 1), ((mkRat (586607) 1000000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (795039) 1000000), 1), ((mkRat (229801) 500000), (mkRat (827607) 1000000)), ((mkRat (20743) 40000), (mkRat (85507) 100000))]
theorem bittt_node_rpmpmmmmmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage0CutBox6 bittt_node_rpmpmmmmmStage0CutData7 = some bittt_node_rpmpmmmmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage0CutData8 : List Cut := (bittt_node_rpmpmmmmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmmmmStage0CutBox8 : Box := [((mkRat (693303) 1000000), (mkRat (185869) 200000)), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (1537) 6250), (mkRat (732007) 1000000)), ((mkRat (42713) 125000), (mkRat (438111) 500000)), ((mkRat (185541) 250000), 1), ((mkRat (586607) 1000000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (795039) 1000000), 1), ((mkRat (229801) 500000), (mkRat (819291) 1000000)), ((mkRat (20743) 40000), (mkRat (169487) 200000))]
theorem bittt_node_rpmpmmmmmStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage0CutBox7 bittt_node_rpmpmmmmmStage0CutData8 = some bittt_node_rpmpmmmmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage0CutData9 : List Cut := (bittt_node_rpmpmmmmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmmmmStage0CutBox9 : Box := [((mkRat (693303) 1000000), (mkRat (185869) 200000)), ((mkRat (693303) 1000000), (mkRat (185869) 200000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (1537) 6250), (mkRat (732007) 1000000)), ((mkRat (42713) 125000), (mkRat (83983) 100000)), ((mkRat (185617) 250000), 1), ((mkRat (586607) 1000000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (795281) 1000000), 1), ((mkRat (46271) 100000), (mkRat (819291) 1000000)), ((mkRat (20743) 40000), (mkRat (169487) 200000))]
theorem bittt_node_rpmpmmmmmStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage0CutBox8 bittt_node_rpmpmmmmmStage0CutData9 = some bittt_node_rpmpmmmmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage0CutData10 : List Cut := (bittt_node_rpmpmmmmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmmmmStage0CutBox10 : Box := [((mkRat (693303) 1000000), (mkRat (185869) 200000)), ((mkRat (693303) 1000000), (mkRat (185869) 200000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (10007) 100000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (1537) 6250), (mkRat (732007) 1000000)), ((mkRat (42713) 125000), (mkRat (83983) 100000)), ((mkRat (185617) 250000), 1), ((mkRat (122047) 200000), (mkRat (438111) 500000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (795281) 1000000), 1), ((mkRat (46271) 100000), (mkRat (819291) 1000000)), ((mkRat (20743) 40000), (mkRat (169487) 200000))]
theorem bittt_node_rpmpmmmmmStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage0CutBox9 bittt_node_rpmpmmmmmStage0CutData10 = some bittt_node_rpmpmmmmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage0CutData11 : List Cut := (bittt_node_rpmpmmmmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmmmmStage0CutBox11 : Box := [((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (693303) 1000000), (mkRat (185869) 200000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (10007) 100000), (mkRat (248261) 1000000)), ((mkRat (231101) 500000), (mkRat (73611) 100000)), ((mkRat (10007) 100000), (mkRat (108211) 500000)), ((mkRat (1537) 6250), (mkRat (732007) 1000000)), ((mkRat (42713) 125000), (mkRat (83983) 100000)), ((mkRat (185617) 250000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (795281) 1000000), 1), ((mkRat (46271) 100000), (mkRat (819291) 1000000)), ((mkRat (68009) 125000), (mkRat (169487) 200000))]
theorem bittt_node_rpmpmmmmmStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage0CutBox10 bittt_node_rpmpmmmmmStage0CutData11 = some bittt_node_rpmpmmmmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage0CutData12 : List Cut := (bittt_node_rpmpmmmmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmmmmStage0CutBox12 : Box := [((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (693303) 1000000), (mkRat (185869) 200000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (10007) 100000), (mkRat (248261) 1000000)), ((mkRat (47977) 100000), (mkRat (73611) 100000)), ((mkRat (10007) 100000), (mkRat (108211) 500000)), ((mkRat (267863) 1000000), (mkRat (704597) 1000000)), ((mkRat (42713) 125000), (mkRat (83983) 100000)), ((mkRat (185617) 250000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (795281) 1000000), 1), ((mkRat (46271) 100000), (mkRat (20271) 25000)), ((mkRat (68009) 125000), (mkRat (105739) 125000))]
theorem bittt_node_rpmpmmmmmStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage0CutBox11 bittt_node_rpmpmmmmmStage0CutData12 = some bittt_node_rpmpmmmmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage0CutData13 : List Cut := (bittt_node_rpmpmmmmmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmmmmStage0CutBox13 : Box := [((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (10007) 100000), (mkRat (248261) 1000000)), ((mkRat (47977) 100000), (mkRat (73611) 100000)), ((mkRat (10007) 100000), (mkRat (203227) 1000000)), ((mkRat (267863) 1000000), (mkRat (704597) 1000000)), ((mkRat (364949) 1000000), (mkRat (832781) 1000000)), ((mkRat (185617) 250000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (795281) 1000000), 1), ((mkRat (475107) 1000000), (mkRat (20271) 25000)), ((mkRat (68009) 125000), (mkRat (105739) 125000))]
theorem bittt_node_rpmpmmmmmStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage0CutBox12 bittt_node_rpmpmmmmmStage0CutData13 = some bittt_node_rpmpmmmmmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage0CutData14 : List Cut := (bittt_node_rpmpmmmmmStage0.coordinate.updates.drop 65).take 4
def bittt_node_rpmpmmmmmStage0CutBox14 : Box := [((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (300211) 1000000), (mkRat (397727) 1000000)), ((mkRat (10007) 100000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (73611) 100000)), ((mkRat (10007) 100000), (mkRat (203227) 1000000)), ((mkRat (267863) 1000000), (mkRat (704597) 1000000)), ((mkRat (364949) 1000000), (mkRat (832781) 1000000)), ((mkRat (770747) 1000000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (205433) 250000), 1), ((mkRat (475107) 1000000), (mkRat (20271) 25000)), ((mkRat (68009) 125000), (mkRat (105739) 125000))]
theorem bittt_node_rpmpmmmmmStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage0CutBox13 bittt_node_rpmpmmmmmStage0CutData14 = some bittt_node_rpmpmmmmmStage0CutBox14 := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0.coordinate.updates = some bittt_node_rpmpmmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmmmmStage0CutData1 ++ (bittt_node_rpmpmmmmmStage0CutData2 ++ (bittt_node_rpmpmmmmmStage0CutData3 ++ (bittt_node_rpmpmmmmmStage0CutData4 ++ (bittt_node_rpmpmmmmmStage0CutData5 ++ (bittt_node_rpmpmmmmmStage0CutData6 ++ (bittt_node_rpmpmmmmmStage0CutData7 ++ (bittt_node_rpmpmmmmmStage0CutData8 ++ (bittt_node_rpmpmmmmmStage0CutData9 ++ (bittt_node_rpmpmmmmmStage0CutData10 ++ (bittt_node_rpmpmmmmmStage0CutData11 ++ (bittt_node_rpmpmmmmmStage0CutData12 ++ (bittt_node_rpmpmmmmmStage0CutData13 ++ (bittt_node_rpmpmmmmmStage0CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmmmmStage0CutBox14 = bittt_node_rpmpmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage0Input updates = some bittt_node_rpmpmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage0Cut13_checked (bittt_node_rpmpmmmmmStage0Cut14_checked)))))))))))))))

theorem bittt_node_rpmpmmmmmStage0Coordinate_checked :
    bittt_node_rpmpmmmmmStage0.coordinate.check .bittt bittt_node_rpmpmmmmmStage0Input bittt_node_rpmpmmmmmStage0Facts5 bittt_node_rpmpmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmmmmStage0Factors_checked bittt_node_rpmpmmmmmStage0Cuts_checked

theorem bittt_node_rpmpmmmmmStage0_checked : bittt_node_rpmpmmmmmStage0.check .bittt bittt_node_rpmpmmmmmStage0Input (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmmmmStage0Signs_checked bittt_node_rpmpmmmmmStage0Area_checked (bittt_node_rpmpmmmmmStage0Records_eq ▸ bittt_node_rpmpmmmmmStage0Coordinate_checked)

def bittt_node_rpmpmmmmmStage1Input : Box := [((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (300211) 1000000), (mkRat (397727) 1000000)), ((mkRat (10007) 100000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (73611) 100000)), ((mkRat (10007) 100000), (mkRat (203227) 1000000)), ((mkRat (267863) 1000000), (mkRat (704597) 1000000)), ((mkRat (364949) 1000000), (mkRat (832781) 1000000)), ((mkRat (770747) 1000000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (205433) 250000), 1), ((mkRat (475107) 1000000), (mkRat (20271) 25000)), ((mkRat (68009) 125000), (mkRat (105739) 125000))]

def bittt_node_rpmpmmmmmStage1Facts0 : List SFact := (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpmmmmmStage1SignData1 : List SignStep := (bittt_node_rpmpmmmmmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmmmmStage1Facts1 : List SFact := bittt_node_rpmpmmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmStage1Facts0
theorem bittt_node_rpmpmmmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts0 bittt_node_rpmpmmmmmStage1SignData1 = some bittt_node_rpmpmmmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1SignData2 : List SignStep := (bittt_node_rpmpmmmmmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmmmmStage1Facts2 : List SFact := bittt_node_rpmpmmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmStage1Facts1
theorem bittt_node_rpmpmmmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts1 bittt_node_rpmpmmmmmStage1SignData2 = some bittt_node_rpmpmmmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1SignData3 : List SignStep := (bittt_node_rpmpmmmmmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmmmmStage1Facts3 : List SFact := bittt_node_rpmpmmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmStage1Facts2
theorem bittt_node_rpmpmmmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts2 bittt_node_rpmpmmmmmStage1SignData3 = some bittt_node_rpmpmmmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1SignData4 : List SignStep := (bittt_node_rpmpmmmmmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmmmmStage1Facts4 : List SFact := bittt_node_rpmpmmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmStage1Facts3
theorem bittt_node_rpmpmmmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts3 bittt_node_rpmpmmmmmStage1SignData4 = some bittt_node_rpmpmmmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1SignData5 : List SignStep := (bittt_node_rpmpmmmmmStage1.signs.drop 32).take 8
def bittt_node_rpmpmmmmmStage1Facts5 : List SFact := bittt_node_rpmpmmmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmStage1Facts4
theorem bittt_node_rpmpmmmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts4 bittt_node_rpmpmmmmmStage1SignData5 = some bittt_node_rpmpmmmmmStage1Facts5 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1SignData6 : List SignStep := (bittt_node_rpmpmmmmmStage1.signs.drop 40).take 4
def bittt_node_rpmpmmmmmStage1Facts6 : List SFact := bittt_node_rpmpmmmmmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmStage1Facts5
theorem bittt_node_rpmpmmmmmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts5 bittt_node_rpmpmmmmmStage1SignData6 = some bittt_node_rpmpmmmmmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts0 bittt_node_rpmpmmmmmStage1.signs = some bittt_node_rpmpmmmmmStage1Facts6 := by
  let chunks := bittt_node_rpmpmmmmmStage1SignData1 ++ (bittt_node_rpmpmmmmmStage1SignData2 ++ (bittt_node_rpmpmmmmmStage1SignData3 ++ (bittt_node_rpmpmmmmmStage1SignData4 ++ (bittt_node_rpmpmmmmmStage1SignData5 ++ (bittt_node_rpmpmmmmmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts0 steps = some bittt_node_rpmpmmmmmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmmmmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmmmmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmmmmStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmmmmStage1Signs4_checked (replaySigns_compose bittt_node_rpmpmmmmmStage1Signs5_checked (bittt_node_rpmpmmmmmStage1Signs6_checked))))))

theorem bittt_node_rpmpmmmmmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmmmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmmmmStage1.area.seeds (56,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Seeds_checked : bittt_node_rpmpmmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmmStage1Seeds0_checked, bittt_node_rpmpmmmmmStage1Seeds1_checked, bittt_node_rpmpmmmmmStage1Seeds2_checked, bittt_node_rpmpmmmmmStage1Seeds3_checked, bittt_node_rpmpmmmmmStage1Seeds4_checked, bittt_node_rpmpmmmmmStage1Seeds5_checked, bittt_node_rpmpmmmmmStage1Seeds6_checked, bittt_node_rpmpmmmmmStage1Seeds7_checked]

def bittt_node_rpmpmmmmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (693303) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (33262598031) 100000000000))⟩,
    ⟨16, true, ((mkRat (185710221489) 1000000000000))⟩,
    ⟨23, true, ((mkRat (279) 1000))⟩,
    ⟨24, true, ((mkRat (693303) 1000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (142427315199) 250000000000))⟩,
    ⟨29, true, ((mkRat (47150843727) 125000000000))⟩,
    ⟨34, true, ((mkRat (227580526737) 250000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (97644002557) 200000000000))⟩,
    ⟨39, true, ((mkRat (5539475983) 25000000000))⟩,
    ⟨45, true, ((mkRat (108486797237) 250000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (1641487117) 5000000000))⟩,
    ⟨124, true, ((mkRat (2849129957) 20000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (12456945761) 100000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (10686263911) 100000000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (141260274307) 500000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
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
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (18571) 20000))⟩,
    ⟨18, false, ((mkRat (3114523839) 4000000000))⟩,
    ⟨23, false, ((mkRat (7386188117) 20000000000))⟩,
    ⟨34, false, ((mkRat (96995788523) 100000000000))⟩,
    ⟨38, false, ((mkRat (850266461429) 1000000000000))⟩,
    ⟨48, false, ((mkRat (18907856969) 25000000000))⟩,
    ⟨128, false, ((mkRat (173229852697) 200000000000))⟩,
    ⟨134, false, ((mkRat (24708113237) 62500000000))⟩,
    ⟨135, false, ((mkRat (57380704929) 100000000000))⟩,
    ⟨234, false, ((mkRat (542641781391) 1000000000000))⟩,
    ⟨345, false, ((mkRat (1452977367) 2500000000))⟩,
    ⟨348, false, ((mkRat (20671067271) 40000000000))⟩,
    ⟨358, false, ((mkRat (464369706169) 1000000000000))⟩,
    ⟨458, false, ((mkRat (2658303227) 4000000000))⟩,
    ⟨12, true, ((mkRat (4149) 8000))⟩,
    ⟨35, false, ((mkRat (18331) 100000))⟩,
    ⟨359, false, ((mkRat (27837) 100000))⟩,
    ⟨36, true, ((mkRat (199253) 1000000))⟩,
    ⟨58, true, ((mkRat (266409) 1000000))⟩,
    ⟨59, true, ((mkRat (150787) 1000000))⟩,
    ⟨346, true, ((mkRat (23581) 200000))⟩,
    ⟨37, true, ((mkRat (149731) 500000))⟩,
    ⟨345, true, ((mkRat (164611) 500000))⟩,
    ⟨39, true, ((mkRat (251683) 1000000))⟩,
    ⟨359, true, ((mkRat (6841) 62500))⟩,
    ⟨134, true, ((mkRat (36561) 250000))⟩,
    ⟨48, true, ((mkRat (279783) 1000000))⟩,
    ⟨46, true, ((mkRat (2337) 10000))⟩,
    ⟨89, true, ((mkRat (15113) 100000))⟩,
    ⟨489, true, ((mkRat (3107) 25000))⟩,
    ⟨356, true, ((mkRat (4439) 31250))⟩,
    ⟨36, true, ((mkRat (31841) 125000))⟩,
    ⟨16, true, ((mkRat (113607) 500000))⟩,
    ⟨36, true, ((mkRat (29657) 100000))⟩,
    ⟨69, true, ((mkRat (60459) 500000))⟩,
    ⟨468, true, ((mkRat (25199) 200000))⟩,
    ⟨569, true, ((mkRat (1467) 15625))⟩,
    ⟨268, true, ((mkRat (8211) 31250))⟩,
    ⟨568, true, ((mkRat (168467) 1000000))⟩,
    ⟨89, true, ((mkRat (234991) 1000000))⟩,
    ⟨38, true, ((mkRat (289837) 500000))⟩,
    ⟨48, true, ((mkRat (90539) 200000))⟩,
    ⟨49, true, ((mkRat (223809) 500000))⟩,
    ⟨345, true, ((mkRat (352953) 1000000))⟩,
    ⟨348, true, ((mkRat (7757) 25000))⟩,
    ⟨358, true, ((mkRat (9233) 31250))⟩,
    ⟨458, true, ((mkRat (193731) 500000))⟩,
    ⟨459, true, ((mkRat (17493) 62500))⟩,
    ⟨346, true, ((mkRat (6903) 50000))⟩,
    ⟨468, true, ((mkRat (182193) 1000000))⟩,
    ⟨469, true, ((mkRat (128517) 1000000))⟩,
    ⟨58, true, ((mkRat (289439) 1000000))⟩,
    ⟨59, true, ((mkRat (158367) 1000000))⟩,
    ⟨145, true, ((mkRat (59431) 500000))⟩,
    ⟨568, true, ((mkRat (36517) 200000))⟩,
    ⟨489, true, ((mkRat (135267) 1000000))⟩,
    ⟨356, true, ((mkRat (187523) 1000000))⟩,
    ⟨569, true, ((mkRat (131727) 1000000))⟩,
    ⟨16, true, ((mkRat (12299) 50000))⟩,
    ⟨46, true, ((mkRat (248749) 1000000))⟩,
    ⟨39, true, ((mkRat (134071) 500000))⟩,
    ⟨59, true, ((mkRat (47427) 250000))⟩,
    ⟨359, true, ((mkRat (7293) 62500))⟩,
    ⟨49, true, ((mkRat (267031) 500000))⟩,
    ⟨149, true, ((mkRat (54421) 500000))⟩,
    ⟨489, true, ((mkRat (139737) 1000000))⟩,
    ⟨38, true, ((mkRat (596133) 1000000))⟩,
    ⟨48, true, ((mkRat (261971) 500000))⟩,
    ⟨345, true, ((mkRat (418583) 1000000))⟩,
    ⟨348, true, ((mkRat (325737) 1000000))⟩,
    ⟨358, true, ((mkRat (9459) 31250))⟩,
    ⟨458, true, ((mkRat (228889) 500000))⟩,
    ⟨459, true, ((mkRat (88311) 250000))⟩,
    ⟨58, true, ((mkRat (158469) 500000))⟩,
    ⟨36, true, ((mkRat (308003) 1000000))⟩,
    ⟨346, true, ((mkRat (139683) 1000000))⟩,
    ⟨39, true, ((mkRat (4236) 15625))⟩,
    ⟨359, true, ((mkRat (129801) 1000000))⟩,
    ⟨134, true, ((mkRat (151991) 1000000))⟩,
    ⟨46, true, ((mkRat (6249) 25000))⟩,
    ⟨489, true, ((mkRat (31383) 200000))⟩,
    ⟨346, true, ((mkRat (2374) 15625))⟩,
    ⟨356, true, ((mkRat (188443) 1000000))⟩,
    ⟨168, true, ((mkRat (189999) 1000000))⟩,
    ⟨36, true, ((mkRat (20261) 62500))⟩,
    ⟨268, true, ((mkRat (278917) 1000000))⟩,
    ⟨89, true, ((mkRat (240213) 1000000))⟩,
    ⟨38, true, ((mkRat (604317) 1000000))⟩,
    ⟨48, true, ((mkRat (525153) 1000000))⟩,
    ⟨345, true, ((mkRat (433379) 1000000))⟩,
    ⟨348, true, ((mkRat (68583) 200000))⟩,
    ⟨358, true, ((mkRat (315801) 1000000))⟩,
    ⟨468, true, ((mkRat (202487) 1000000))⟩,
    ⟨469, true, ((mkRat (28541) 200000))⟩,
    ⟨145, true, ((mkRat (120309) 1000000))⟩,
    ⟨568, true, ((mkRat (5833) 31250))⟩,
    ⟨356, true, ((mkRat (208489) 1000000))⟩,
    ⟨569, true, ((mkRat (37723) 250000))⟩,
    ⟨16, true, ((mkRat (251701) 1000000))⟩,
    ⟨46, true, ((mkRat (259109) 1000000))⟩,
    ⟨39, true, ((mkRat (4259) 15625))⟩,
    ⟨59, true, ((mkRat (194657) 1000000))⟩,
    ⟨359, true, ((mkRat (134823) 1000000))⟩,
    ⟨489, true, ((mkRat (32071) 200000))⟩,
    ⟨689, true, ((mkRat (93257) 1000000))⟩,
    ⟨18, true, ((mkRat (5347) 10000))⟩,
    ⟨38, true, ((mkRat (605789) 1000000))⟩,
    ⟨48, true, ((mkRat (138649) 250000))⟩,
    ⟨345, true, ((mkRat (18137) 40000))⟩,
    ⟨348, true, ((mkRat (69271) 200000))⟩,
    ⟨358, true, ((mkRat (320823) 1000000))⟩,
    ⟨368, true, ((mkRat (279257) 1000000))⟩,
    ⟨458, true, ((mkRat (482143) 1000000))⟩,
    ⟨459, true, ((mkRat (386597) 1000000))⟩,
    ⟨58, true, ((mkRat (324197) 1000000))⟩,
    ⟨39, true, ((mkRat (272841) 1000000))⟩,
    ⟨359, true, ((mkRat (69667) 500000))⟩,
    ⟨134, true, ((mkRat (77263) 500000))⟩,
    ⟨489, true, ((mkRat (41481) 250000))⟩,
    ⟨689, true, ((mkRat (93309) 1000000))⟩,
    ⟨346, true, ((mkRat (157053) 1000000))⟩,
    ⟨156, true, ((mkRat (120407) 1000000))⟩,
    ⟨168, true, ((mkRat (12571) 62500))⟩,
    ⟨36, true, ((mkRat (330571) 1000000))⟩,
    ⟨268, true, ((mkRat (142469) 500000))⟩,
    ⟨568, true, ((mkRat (7513) 40000))⟩,
    ⟨89, true, ((mkRat (48331) 200000))⟩,
    ⟨38, true, ((mkRat (75937) 125000))⟩,
    ⟨345, true, ((mkRat (229271) 500000))⟩,
    ⟨348, true, ((mkRat (87981) 250000))⟩,
    ⟨358, true, ((mkRat (162667) 500000))⟩,
    ⟨368, true, ((mkRat (279309) 1000000))⟩,
    ⟨458, true, ((mkRat (30207) 62500))⟩,
    ⟨468, true, ((mkRat (209417) 1000000))⟩,
    ⟨145, true, ((mkRat (120947) 1000000))⟩,
    ⟨568, true, ((mkRat (753) 4000))⟩,
    ⟨149, true, ((mkRat (55243) 500000))⟩,
    ⟨356, true, ((mkRat (43509) 200000))⟩,
    ⟨569, true, ((mkRat (629) 4000))⟩,
    ⟨468, true, ((mkRat (6581) 31250))⟩,
    ⟨469, true, ((mkRat (73607) 500000))⟩,
    ⟨16, true, ((mkRat (253811) 1000000))⟩,
    ⟨46, true, ((mkRat (26293) 100000))⟩,
    ⟨39, true, ((mkRat (273149) 1000000))⟩,
    ⟨59, true, ((mkRat (48991) 250000))⟩,
    ⟨359, true, ((mkRat (141067) 1000000))⟩,
    ⟨149, true, ((mkRat (55459) 500000))⟩,
    ⟨489, true, ((mkRat (167273) 1000000))⟩,
    ⟨689, true, ((mkRat (46819) 500000))⟩,
    ⟨18, true, ((mkRat (547947) 1000000))⟩,
    ⟨38, true, ((mkRat (151951) 250000))⟩,
    ⟨48, true, ((mkRat (283261) 500000))⟩,
    ⟨345, true, ((mkRat (233799) 500000))⟩,
    ⟨348, true, ((mkRat (353273) 1000000))⟩,
    ⟨358, true, ((mkRat (327067) 1000000))⟩,
    ⟨368, true, ((mkRat (139819) 500000))⟩,
    ⟨458, true, ((mkRat (245921) 500000))⟩,
    ⟨459, true, ((mkRat (49683) 125000))⟩,
    ⟨58, true, ((mkRat (163121) 500000))⟩,
    ⟨39, true, ((mkRat (68301) 250000))⟩,
    ⟨359, true, ((mkRat (143009) 1000000))⟩,
    ⟨134, true, ((mkRat (155377) 1000000))⟩,
    ⟨489, true, ((mkRat (42313) 250000))⟩,
    ⟨689, true, ((mkRat (11713) 125000))⟩,
    ⟨346, true, ((mkRat (7941) 50000))⟩,
    ⟨156, true, ((mkRat (61183) 500000))⟩,
    ⟨168, true, ((mkRat (102709) 500000))⟩,
    ⟨36, true, ((mkRat (66617) 200000))⟩,
    ⟨568, true, ((mkRat (190131) 1000000))⟩,
    ⟨89, true, ((mkRat (60547) 250000))⟩,
    ⟨38, true, ((mkRat (76049) 125000))⟩,
    ⟨345, true, ((mkRat (93873) 200000))⟩,
    ⟨348, true, ((mkRat (88813) 250000))⟩,
    ⟨358, true, ((mkRat (329009) 1000000))⟩,
    ⟨368, true, ((mkRat (34963) 125000))⟩,
    ⟨458, true, ((mkRat (493723) 1000000))⟩,
    ⟨468, true, ((mkRat (21211) 100000))⟩,
    ⟨145, true, ((mkRat (60581) 500000))⟩,
    ⟨356, true, ((mkRat (221327) 1000000))⟩,
    ⟨569, true, ((mkRat (79657) 500000))⟩,
    ⟨468, true, ((mkRat (213873) 1000000))⟩,
    ⟨469, true, ((mkRat (149257) 1000000))⟩,
    ⟨16, true, ((mkRat (254539) 1000000))⟩,
    ⟨46, true, ((mkRat (264249) 1000000))⟩,
    ⟨39, true, ((mkRat (27331) 100000))⟩,
    ⟨59, true, ((mkRat (49083) 250000))⟩,
    ⟨359, true, ((mkRat (35919) 250000))⟩,
    ⟨149, true, ((mkRat (27783) 250000))⟩,
    ⟨489, true, ((mkRat (6801) 40000))⟩,
    ⟨689, true, ((mkRat (47047) 500000))⟩,
    ⟨18, true, ((mkRat (552957) 1000000))⟩,
    ⟨38, true, ((mkRat (304249) 500000))⟩,
    ⟨48, true, ((mkRat (285561) 500000))⟩,
    ⟨345, true, ((mkRat (473147) 1000000))⟩,
    ⟨348, true, ((mkRat (14241) 40000))⟩,
    ⟨358, true, ((mkRat (82419) 250000))⟩,
    ⟨368, true, ((mkRat (140047) 500000))⟩,
    ⟨458, true, ((mkRat (124251) 250000))⟩,
    ⟨459, true, ((mkRat (401571) 1000000))⟩,
    ⟨58, true, ((mkRat (326993) 1000000))⟩,
    ⟨39, true, ((mkRat (273329) 1000000))⟩,
    ⟨359, true, ((mkRat (144477) 1000000))⟩,
    ⟨134, true, ((mkRat (38929) 250000))⟩,
    ⟨489, true, ((mkRat (170837) 1000000))⟩,
    ⟨689, true, ((mkRat (23543) 250000))⟩,
    ⟨346, true, ((mkRat (159493) 1000000))⟩,
    ⟨156, true, ((mkRat (123101) 1000000))⟩,
    ⟨168, true, ((mkRat (207691) 1000000))⟩,
    ⟨568, true, ((mkRat (95591) 500000))⟩,
    ⟨89, true, ((mkRat (242441) 1000000))⟩,
    ⟨38, true, ((mkRat (60877) 100000))⟩,
    ⟨345, true, ((mkRat (23691) 50000))⟩,
    ⟨348, true, ((mkRat (356837) 1000000))⟩,
    ⟨358, true, ((mkRat (330477) 1000000))⟩,
    ⟨368, true, ((mkRat (70043) 250000))⟩,
    ⟨458, true, ((mkRat (99611) 200000))⟩,
    ⟨145, true, ((mkRat (121247) 1000000))⟩,
    ⟨356, true, ((mkRat (222799) 1000000))⟩,
    ⟨569, true, ((mkRat (160163) 1000000))⟩,
    ⟨468, true, ((mkRat (215251) 1000000))⟩,
    ⟨469, true, ((mkRat (37513) 250000))⟩,
    ⟨16, true, ((mkRat (254817) 1000000))⟩,
    ⟨46, true, ((mkRat (16547) 62500))⟩,
    ⟨39, true, ((mkRat (136689) 500000))⟩,
    ⟨59, true, ((mkRat (196467) 1000000))⟩,
    ⟨359, true, ((mkRat (72371) 500000))⟩,
    ⟨149, true, ((mkRat (111217) 1000000))⟩,
    ⟨489, true, ((mkRat (17121) 100000))⟩,
    ⟨689, true, ((mkRat (47199) 500000))⟩,
    ⟨18, true, ((mkRat (138877) 250000))⟩,
    ⟨38, true, ((mkRat (608819) 1000000))⟩,
    ⟨48, true, ((mkRat (573003) 1000000))⟩,
    ⟨345, true, ((mkRat (118823) 250000))⟩,
    ⟨348, true, ((mkRat (35721) 100000))⟩,
    ⟨358, true, ((mkRat (165371) 500000))⟩,
    ⟨368, true, ((mkRat (140199) 500000))⟩,
    ⟨458, true, ((mkRat (499433) 1000000))⟩,
    ⟨459, true, ((mkRat (80643) 200000))⟩,
    ⟨58, true, ((mkRat (327317) 1000000))⟩,
    ⟨39, true, ((mkRat (273387) 1000000))⟩,
    ⟨359, true, ((mkRat (29011) 200000))⟩,
    ⟨134, true, ((mkRat (155861) 1000000))⟩,
    ⟨489, true, ((mkRat (171561) 1000000))⟩,
    ⟨689, true, ((mkRat (23611) 250000))⟩,
    ⟨346, true, ((mkRat (159773) 1000000))⟩,
    ⟨156, true, ((mkRat (24693) 200000))⟩,
    ⟨168, true, ((mkRat (8349) 40000))⟩,
    ⟨568, true, ((mkRat (23957) 125000))⟩,
    ⟨89, true, ((mkRat (242557) 1000000))⟩,
    ⟨38, true, ((mkRat (38059) 62500))⟩,
    ⟨345, true, ((mkRat (118893) 250000))⟩,
    ⟨348, true, ((mkRat (357561) 1000000))⟩,
    ⟨358, true, ((mkRat (66211) 200000))⟩,
    ⟨368, true, ((mkRat (70111) 250000))⟩,
    ⟨458, true, ((mkRat (499907) 1000000))⟩,
    ⟨145, true, ((mkRat (121283) 1000000))⟩,
    ⟨356, true, ((mkRat (1787) 8000))⟩,
    ⟨569, true, ((mkRat (10037) 62500))⟩,
    ⟨468, true, ((mkRat (107937) 500000))⟩,
    ⟨469, true, ((mkRat (150369) 1000000))⟩,
    ⟨16, true, ((mkRat (63733) 250000))⟩,
    ⟨46, true, ((mkRat (264961) 1000000))⟩,
    ⟨39, true, ((mkRat (273409) 1000000))⟩,
    ⟨59, true, ((mkRat (7861) 40000))⟩,
    ⟨359, true, ((mkRat (145161) 1000000))⟩,
    ⟨149, true, ((mkRat (111253) 1000000))⟩,
    ⟨489, true, ((mkRat (85863) 500000))⟩,
    ⟨689, true, ((mkRat (23637) 250000))⟩,
    ⟨18, true, ((mkRat (556657) 1000000))⟩,
    ⟨38, true, ((mkRat (304483) 500000))⟩,
    ⟨48, true, ((mkRat (114767) 200000))⟩,
    ⟨345, true, ((mkRat (119037) 250000))⟩,
    ⟨348, true, ((mkRat (178863) 500000))⟩,
    ⟨358, true, ((mkRat (331161) 1000000))⟩,
    ⟨368, true, ((mkRat (70137) 250000))⟩,
    ⟨458, true, ((mkRat (50053) 100000))⟩,
    ⟨459, true, ((mkRat (403961) 1000000))⟩,
    ⟨58, true, ((mkRat (327463) 1000000))⟩,
    ⟨39, true, ((mkRat (273413) 1000000))⟩,
    ⟨359, true, ((mkRat (36321) 250000))⟩,
    ⟨134, true, ((mkRat (6237) 40000))⟩,
    ⟨489, true, ((mkRat (42971) 250000))⟩,
    ⟨689, true, ((mkRat (11821) 125000))⟩,
    ⟨346, true, ((mkRat (159897) 1000000))⟩,
    ⟨156, true, ((mkRat (123629) 1000000))⟩,
    ⟨168, true, ((mkRat (104589) 500000))⟩,
    ⟨568, true, ((mkRat (38373) 200000))⟩,
    ⟨89, true, ((mkRat (242609) 1000000))⟩,
    ⟨38, true, ((mkRat (304511) 500000))⟩,
    ⟨345, true, ((mkRat (29767) 62500))⟩,
    ⟨348, true, ((mkRat (89471) 250000))⟩,
    ⟨358, true, ((mkRat (82821) 250000))⟩,
    ⟨368, true, ((mkRat (35071) 125000))⟩,
    ⟨458, true, ((mkRat (500739) 1000000))⟩,
    ⟨145, true, ((mkRat (1213) 10000))⟩,
    ⟨356, true, ((mkRat (223607) 1000000))⟩,
    ⟨569, true, ((mkRat (80393) 500000))⟩,
    ⟨468, true, ((mkRat (108077) 500000))⟩,
    ⟨469, true, ((mkRat (9407) 62500))⟩,
    ⟨16, true, ((mkRat (31873) 125000))⟩,
    ⟨46, true, ((mkRat (265053) 1000000))⟩,
    ⟨39, true, ((mkRat (273423) 1000000))⟩,
    ⟨59, true, ((mkRat (196551) 1000000))⟩,
    ⟨359, true, ((mkRat (145329) 1000000))⟩,
    ⟨149, true, ((mkRat (111269) 1000000))⟩,
    ⟨489, true, ((mkRat (171957) 1000000))⟩,
    ⟨689, true, ((mkRat (47307) 500000))⟩,
    ⟨18, true, ((mkRat (278581) 500000))⟩,
    ⟨38, true, ((mkRat (76129) 125000))⟩,
    ⟨48, true, ((mkRat (574207) 1000000))⟩,
    ⟨345, true, ((mkRat (59563) 125000))⟩,
    ⟨348, true, ((mkRat (357957) 1000000))⟩,
    ⟨358, true, ((mkRat (331329) 1000000))⟩,
    ⟨368, true, ((mkRat (140307) 500000))⟩,
    ⟨458, true, ((mkRat (501019) 1000000))⟩,
    ⟨459, true, ((mkRat (202149) 500000))⟩,
    ⟨39, true, ((mkRat (10937) 40000))⟩,
    ⟨359, true, ((mkRat (72689) 500000))⟩,
    ⟨134, true, ((mkRat (155953) 1000000))⟩,
    ⟨58, true, ((mkRat (163779) 500000))⟩,
    ⟨489, true, ((mkRat (43007) 250000))⟩,
    ⟨689, true, ((mkRat (2957) 31250))⟩,
    ⟨346, true, ((mkRat (159953) 1000000))⟩,
    ⟨156, true, ((mkRat (24741) 200000))⟩,
    ⟨168, true, ((mkRat (209379) 1000000))⟩,
    ⟨568, true, ((mkRat (38391) 200000))⟩,
    ⟨89, true, ((mkRat (30329) 125000))⟩,
    ⟨38, true, ((mkRat (609057) 1000000))⟩,
    ⟨345, true, ((mkRat (5957) 12500))⟩,
    ⟨348, true, ((mkRat (89507) 250000))⟩,
    ⟨358, true, ((mkRat (165689) 500000))⟩,
    ⟨368, true, ((mkRat (17539) 62500))⟩,
    ⟨458, true, ((mkRat (501109) 1000000))⟩,
    ⟨145, true, ((mkRat (121307) 1000000))⟩,
    ⟨356, true, ((mkRat (27963) 125000))⟩,
    ⟨569, true, ((mkRat (160873) 1000000))⟩,
    ⟨468, true, ((mkRat (5407) 25000))⟩,
    ⟨469, true, ((mkRat (9411) 62500))⟩,
    ⟨16, true, ((mkRat (255007) 1000000))⟩,
    ⟨46, true, ((mkRat (53019) 200000))⟩,
    ⟨39, true, ((mkRat (27343) 100000))⟩,
    ⟨59, true, ((mkRat (24571) 125000))⟩,
    ⟨359, true, ((mkRat (145397) 1000000))⟩,
    ⟨149, true, ((mkRat (27819) 250000))⟩,
    ⟨489, true, ((mkRat (8603) 50000))⟩,
    ⟨689, true, ((mkRat (23661) 250000))⟩,
    ⟨18, true, ((mkRat (278693) 500000))⟩,
    ⟨38, true, ((mkRat (304531) 500000))⟩,
    ⟨48, true, ((mkRat (919) 1600))⟩,
    ⟨345, true, ((mkRat (476657) 1000000))⟩,
    ⟨348, true, ((mkRat (17903) 50000))⟩,
    ⟨358, true, ((mkRat (331397) 1000000))⟩,
    ⟨368, true, ((mkRat (70161) 250000))⟩,
    ⟨458, true, ((mkRat (100247) 200000))⟩,
    ⟨459, true, ((mkRat (404449) 1000000))⟩,
    ⟨359, true, ((mkRat (72709) 500000))⟩,
    ⟨134, true, ((mkRat (77983) 500000))⟩,
    ⟨58, true, ((mkRat (327643) 1000000))⟩,
    ⟨489, true, ((mkRat (43023) 250000))⟩,
    ⟨689, true, ((mkRat (11831) 125000))⟩,
    ⟨346, true, ((mkRat (79989) 500000))⟩,
    ⟨156, true, ((mkRat (123743) 1000000))⟩,
    ⟨168, true, ((mkRat (20947) 100000))⟩,
    ⟨36, true, ((mkRat (167593) 500000))⟩,
    ⟨568, true, ((mkRat (38399) 200000))⟩,
    ⟨89, true, ((mkRat (121321) 500000))⟩,
    ⟨38, true, ((mkRat (38067) 62500))⟩,
    ⟨345, true, ((mkRat (238341) 500000))⟩,
    ⟨348, true, ((mkRat (89523) 250000))⟩,
    ⟨358, true, ((mkRat (165709) 500000))⟩,
    ⟨368, true, ((mkRat (35081) 125000))⟩,
    ⟨458, true, ((mkRat (20051) 40000))⟩,
    ⟨145, true, ((mkRat (12131) 100000))⟩,
    ⟨356, true, ((mkRat (223747) 1000000))⟩,
    ⟨569, true, ((mkRat (80457) 500000))⟩,
    ⟨468, true, ((mkRat (216339) 1000000))⟩,
    ⟨469, true, ((mkRat (37651) 250000))⟩,
    ⟨16, true, ((mkRat (255017) 1000000))⟩,
    ⟨46, true, ((mkRat (132557) 500000))⟩,
    ⟨56, true, ((mkRat (90971) 500000))⟩,
    ⟨39, true, ((mkRat (34179) 125000))⟩,
    ⟨59, true, ((mkRat (24573) 125000))⟩,
    ⟨169, true, ((mkRat (2849) 25000))⟩,
    ⟨359, true, ((mkRat (145427) 1000000))⟩,
    ⟨69, true, ((mkRat (31863) 200000))⟩,
    ⟨489, true, ((mkRat (86053) 500000))⟩,
    ⟨689, true, ((mkRat (1479) 15625))⟩,
    ⟨18, true, ((mkRat (557487) 1000000))⟩,
    ⟨19, true, ((mkRat (132073) 250000))⟩,
    ⟨26, true, ((mkRat (183971) 500000))⟩,
    ⟨38, true, ((mkRat (304537) 500000))⟩,
    ⟨48, true, ((mkRat (574453) 1000000))⟩,
    ⟨49, true, ((mkRat (575033) 1000000))⟩,
    ⟨345, true, ((mkRat (19069) 40000))⟩,
    ⟨348, true, ((mkRat (179053) 500000))⟩,
    ⟨358, true, ((mkRat (331427) 1000000))⟩,
    ⟨368, true, ((mkRat (17541) 62500))⟩,
    ⟨458, true, ((mkRat (250667) 500000))⟩,
    ⟨459, true, ((mkRat (202259) 500000))⟩,
    ⟨359, true, ((mkRat (36359) 250000))⟩,
    ⟨134, true, ((mkRat (155971) 1000000))⟩,
    ⟨58, true, ((mkRat (163841) 500000))⟩,
    ⟨489, true, ((mkRat (172121) 1000000))⟩,
    ⟨346, true, ((mkRat (15999) 100000))⟩,
    ⟨156, true, ((mkRat (123761) 1000000))⟩,
    ⟨168, true, ((mkRat (209511) 1000000))⟩,
    ⟨36, true, ((mkRat (67041) 200000))⟩,
    ⟨568, true, ((mkRat (192013) 1000000))⟩,
    ⟨16, false, ((mkRat (11903) 25000))⟩,
    ⟨45, false, ((mkRat (676543) 1000000))⟩,
    ⟨345, true, ((mkRat (476737) 1000000))⟩,
    ⟨348, true, ((mkRat (358121) 1000000))⟩,
    ⟨358, true, ((mkRat (82859) 250000))⟩,
    ⟨458, true, ((mkRat (62669) 125000))⟩,
    ⟨356, true, ((mkRat (111883) 500000))⟩,
    ⟨367, true, ((mkRat (10933) 62500))⟩,
    ⟨569, true, ((mkRat (32187) 200000))⟩,
    ⟨468, true, ((mkRat (108183) 500000))⟩,
    ⟨16, true, ((mkRat (127511) 500000))⟩,
    ⟨359, true, ((mkRat (909) 6250))⟩,
    ⟨489, true, ((mkRat (172127) 1000000))⟩]
theorem bittt_node_rpmpmmmmmStage1Records_eq : bittt_node_rpmpmmmmmStage1Records = bittt_node_rpmpmmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmmmmStage1Area0_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area1_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area2_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area3_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area4_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area5_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area6_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area7_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area8_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area9_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area10_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area11_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area12_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area13_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area14_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area15_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area16_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area17_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area18_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area19_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area20_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area21_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area22_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area23_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area24_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area25_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area26_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area27_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area28_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area29_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area30_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area31_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area32_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area33_checked :
    bittt_node_rpmpmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records (396,11) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Area_checked :
    bittt_node_rpmpmmmmmStage1.area.check .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 11)] bittt_node_rpmpmmmmmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmmStage1Area0_checked, bittt_node_rpmpmmmmmStage1Area1_checked, bittt_node_rpmpmmmmmStage1Area2_checked, bittt_node_rpmpmmmmmStage1Area3_checked, bittt_node_rpmpmmmmmStage1Area4_checked, bittt_node_rpmpmmmmmStage1Area5_checked, bittt_node_rpmpmmmmmStage1Area6_checked, bittt_node_rpmpmmmmmStage1Area7_checked, bittt_node_rpmpmmmmmStage1Area8_checked, bittt_node_rpmpmmmmmStage1Area9_checked, bittt_node_rpmpmmmmmStage1Area10_checked, bittt_node_rpmpmmmmmStage1Area11_checked, bittt_node_rpmpmmmmmStage1Area12_checked, bittt_node_rpmpmmmmmStage1Area13_checked, bittt_node_rpmpmmmmmStage1Area14_checked, bittt_node_rpmpmmmmmStage1Area15_checked, bittt_node_rpmpmmmmmStage1Area16_checked, bittt_node_rpmpmmmmmStage1Area17_checked, bittt_node_rpmpmmmmmStage1Area18_checked, bittt_node_rpmpmmmmmStage1Area19_checked, bittt_node_rpmpmmmmmStage1Area20_checked, bittt_node_rpmpmmmmmStage1Area21_checked, bittt_node_rpmpmmmmmStage1Area22_checked, bittt_node_rpmpmmmmmStage1Area23_checked, bittt_node_rpmpmmmmmStage1Area24_checked, bittt_node_rpmpmmmmmStage1Area25_checked, bittt_node_rpmpmmmmmStage1Area26_checked, bittt_node_rpmpmmmmmStage1Area27_checked, bittt_node_rpmpmmmmmStage1Area28_checked, bittt_node_rpmpmmmmmStage1Area29_checked, bittt_node_rpmpmmmmmStage1Area30_checked, bittt_node_rpmpmmmmmStage1Area31_checked, bittt_node_rpmpmmmmmStage1Area32_checked, bittt_node_rpmpmmmmmStage1Area33_checked]

theorem bittt_node_rpmpmmmmmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmmmmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Factors3_checked :
    (listSlice bittt_node_rpmpmmmmmStage1.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Factors4_checked :
    (listSlice bittt_node_rpmpmmmmmStage1.coordinate.factors (32,7)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Factors_checked : bittt_node_rpmpmmmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmmStage1Factors0_checked, bittt_node_rpmpmmmmmStage1Factors1_checked, bittt_node_rpmpmmmmmStage1Factors2_checked, bittt_node_rpmpmmmmmStage1Factors3_checked, bittt_node_rpmpmmmmmStage1Factors4_checked]

def bittt_node_rpmpmmmmmStage1CutData1 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmmmmStage1CutBox1 : Box := [((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (350743) 500000), (mkRat (18571) 20000)), ((mkRat (75117) 250000), (mkRat (397727) 1000000)), ((mkRat (25039) 250000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (73611) 100000)), ((mkRat (10007) 100000), (mkRat (203227) 1000000)), ((mkRat (267863) 1000000), (mkRat (704597) 1000000)), ((mkRat (364949) 1000000), (mkRat (832781) 1000000)), ((mkRat (800627) 1000000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (656683) 1000000), (mkRat (167709) 200000)), ((mkRat (205433) 250000), 1), ((mkRat (475107) 1000000), (mkRat (20271) 25000)), ((mkRat (68009) 125000), (mkRat (105739) 125000))]
theorem bittt_node_rpmpmmmmmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1CutData1 = some bittt_node_rpmpmmmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData2 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmmmmStage1CutBox2 : Box := [((mkRat (693303) 1000000), (mkRat (456379) 500000)), ((mkRat (350743) 500000), (mkRat (18571) 20000)), ((mkRat (75117) 250000), (mkRat (397727) 1000000)), ((mkRat (25039) 250000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (73611) 100000)), ((mkRat (10007) 100000), (mkRat (203227) 1000000)), ((mkRat (267863) 1000000), (mkRat (704597) 1000000)), ((mkRat (364949) 1000000), (mkRat (832781) 1000000)), ((mkRat (800627) 1000000), 1), ((mkRat (610521) 1000000), (mkRat (174787) 200000)), ((mkRat (656683) 1000000), (mkRat (418933) 500000)), ((mkRat (82449) 100000), 1), ((mkRat (475107) 1000000), (mkRat (20271) 25000)), ((mkRat (68009) 125000), (mkRat (105739) 125000))]
theorem bittt_node_rpmpmmmmmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox1 bittt_node_rpmpmmmmmStage1CutData2 = some bittt_node_rpmpmmmmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData3 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmmmmStage1CutBox3 : Box := [((mkRat (693303) 1000000), (mkRat (456379) 500000)), ((mkRat (350743) 500000), (mkRat (18571) 20000)), ((mkRat (75117) 250000), (mkRat (397727) 1000000)), ((mkRat (25039) 250000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (36243) 50000)), ((mkRat (25039) 250000), (mkRat (203227) 1000000)), ((mkRat (267863) 1000000), (mkRat (704597) 1000000)), ((mkRat (198127) 500000), (mkRat (30419) 40000)), ((mkRat (800627) 1000000), 1), ((mkRat (610521) 1000000), (mkRat (174787) 200000)), ((mkRat (65731) 100000), (mkRat (418933) 500000)), ((mkRat (82449) 100000), 1), ((mkRat (475107) 1000000), (mkRat (20271) 25000)), ((mkRat (68009) 125000), (mkRat (105739) 125000))]
theorem bittt_node_rpmpmmmmmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox2 bittt_node_rpmpmmmmmStage1CutData3 = some bittt_node_rpmpmmmmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData4 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmmmmStage1CutBox4 : Box := [((mkRat (693303) 1000000), (mkRat (456379) 500000)), ((mkRat (350743) 500000), (mkRat (18571) 20000)), ((mkRat (75117) 250000), (mkRat (397727) 1000000)), ((mkRat (25039) 250000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (36243) 50000)), ((mkRat (25039) 250000), (mkRat (203227) 1000000)), ((mkRat (279397) 1000000), (mkRat (343371) 500000)), ((mkRat (198127) 500000), (mkRat (353353) 500000)), ((mkRat (800627) 1000000), 1), ((mkRat (610521) 1000000), (mkRat (174787) 200000)), ((mkRat (65731) 100000), (mkRat (418933) 500000)), ((mkRat (82449) 100000), 1), ((mkRat (475107) 1000000), (mkRat (20271) 25000)), ((mkRat (68009) 125000), (mkRat (383337) 500000))]
theorem bittt_node_rpmpmmmmmStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox3 bittt_node_rpmpmmmmmStage1CutData4 = some bittt_node_rpmpmmmmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData5 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmmmmStage1CutBox5 : Box := [((mkRat (693303) 1000000), (mkRat (456379) 500000)), ((mkRat (350743) 500000), (mkRat (18571) 20000)), ((mkRat (75117) 250000), (mkRat (397727) 1000000)), ((mkRat (25039) 250000), (mkRat (56369) 250000)), ((mkRat (47977) 100000), (mkRat (36243) 50000)), ((mkRat (25039) 250000), (mkRat (203227) 1000000)), ((mkRat (279397) 1000000), (mkRat (343371) 500000)), ((mkRat (415671) 1000000), (mkRat (353353) 500000)), ((mkRat (800627) 1000000), 1), ((mkRat (610521) 1000000), (mkRat (174787) 200000)), ((mkRat (65731) 100000), (mkRat (418933) 500000)), ((mkRat (82449) 100000), 1), ((mkRat (289393) 500000), (mkRat (404509) 500000)), ((mkRat (55087) 100000), (mkRat (383337) 500000))]
theorem bittt_node_rpmpmmmmmStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox4 bittt_node_rpmpmmmmmStage1CutData5 = some bittt_node_rpmpmmmmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData6 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmmmmStage1CutBox6 : Box := [((mkRat (693303) 1000000), (mkRat (456379) 500000)), ((mkRat (350743) 500000), (mkRat (18571) 20000)), ((mkRat (75117) 250000), (mkRat (397727) 1000000)), ((mkRat (25039) 250000), (mkRat (56369) 250000)), ((mkRat (485649) 1000000), (mkRat (36243) 50000)), ((mkRat (25039) 250000), (mkRat (195297) 1000000)), ((mkRat (163619) 500000), (mkRat (56579) 100000)), ((mkRat (415671) 1000000), (mkRat (353353) 500000)), ((mkRat (800627) 1000000), 1), ((mkRat (610521) 1000000), (mkRat (174787) 200000)), ((mkRat (65731) 100000), (mkRat (418933) 500000)), ((mkRat (82449) 100000), 1), ((mkRat (289393) 500000), (mkRat (404509) 500000)), ((mkRat (55087) 100000), (mkRat (383337) 500000))]
theorem bittt_node_rpmpmmmmmStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox5 bittt_node_rpmpmmmmmStage1CutData6 = some bittt_node_rpmpmmmmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData7 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmmmmStage1CutBox7 : Box := [((mkRat (693303) 1000000), (mkRat (456379) 500000)), ((mkRat (350743) 500000), (mkRat (18571) 20000)), ((mkRat (75117) 250000), (mkRat (397727) 1000000)), ((mkRat (25039) 250000), (mkRat (56369) 250000)), ((mkRat (485649) 1000000), (mkRat (81629) 125000)), ((mkRat (25039) 250000), (mkRat (195297) 1000000)), ((mkRat (163619) 500000), (mkRat (56579) 100000)), ((mkRat (433529) 1000000), (mkRat (353353) 500000)), ((mkRat (800627) 1000000), 1), ((mkRat (610521) 1000000), (mkRat (174787) 200000)), ((mkRat (65731) 100000), (mkRat (418933) 500000)), ((mkRat (82449) 100000), 1), ((mkRat (126041) 200000), (mkRat (404509) 500000)), ((mkRat (55087) 100000), (mkRat (383337) 500000))]
theorem bittt_node_rpmpmmmmmStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox6 bittt_node_rpmpmmmmmStage1CutData7 = some bittt_node_rpmpmmmmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData8 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmmmmStage1CutBox8 : Box := [((mkRat (350743) 500000), (mkRat (456379) 500000)), ((mkRat (350743) 500000), (mkRat (18571) 20000)), ((mkRat (75117) 250000), (mkRat (397727) 1000000)), ((mkRat (25039) 250000), (mkRat (56369) 250000)), ((mkRat (485649) 1000000), (mkRat (312167) 500000)), ((mkRat (25039) 250000), (mkRat (195297) 1000000)), ((mkRat (163619) 500000), (mkRat (56579) 100000)), ((mkRat (433529) 1000000), (mkRat (651221) 1000000)), ((mkRat (800627) 1000000), 1), ((mkRat (610521) 1000000), (mkRat (174787) 200000)), ((mkRat (65731) 100000), (mkRat (418933) 500000)), ((mkRat (82449) 100000), 1), ((mkRat (674981) 1000000), (mkRat (404509) 500000)), ((mkRat (55087) 100000), (mkRat (383337) 500000))]
theorem bittt_node_rpmpmmmmmStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox7 bittt_node_rpmpmmmmmStage1CutData8 = some bittt_node_rpmpmmmmmStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData9 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmmmmStage1CutBox9 : Box := [((mkRat (350743) 500000), (mkRat (456379) 500000)), ((mkRat (175397) 250000), (mkRat (456379) 500000)), ((mkRat (305667) 1000000), (mkRat (397669) 1000000)), ((mkRat (25039) 250000), (mkRat (225191) 1000000)), ((mkRat (485649) 1000000), (mkRat (312167) 500000)), ((mkRat (25039) 250000), (mkRat (195297) 1000000)), ((mkRat (163619) 500000), (mkRat (56579) 100000)), ((mkRat (433529) 1000000), (mkRat (651221) 1000000)), ((mkRat (800627) 1000000), 1), ((mkRat (610521) 1000000), (mkRat (174787) 200000)), ((mkRat (65731) 100000), (mkRat (418933) 500000)), ((mkRat (82449) 100000), 1), ((mkRat (674981) 1000000), (mkRat (404509) 500000)), ((mkRat (55087) 100000), (mkRat (383337) 500000))]
theorem bittt_node_rpmpmmmmmStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox8 bittt_node_rpmpmmmmmStage1CutData9 = some bittt_node_rpmpmmmmmStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData10 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmmmmStage1CutBox10 : Box := [((mkRat (350743) 500000), (mkRat (456379) 500000)), ((mkRat (175397) 250000), (mkRat (456379) 500000)), ((mkRat (305667) 1000000), (mkRat (397669) 1000000)), ((mkRat (101889) 1000000), (mkRat (225191) 1000000)), ((mkRat (485649) 1000000), (mkRat (312167) 500000)), ((mkRat (25039) 250000), (mkRat (195297) 1000000)), ((mkRat (163619) 500000), (mkRat (56579) 100000)), ((mkRat (433529) 1000000), (mkRat (651221) 1000000)), ((mkRat (401951) 500000), 1), ((mkRat (616319) 1000000), (mkRat (174787) 200000)), ((mkRat (65731) 100000), (mkRat (167269) 200000)), ((mkRat (415469) 500000), 1), ((mkRat (674981) 1000000), (mkRat (404509) 500000)), ((mkRat (55087) 100000), (mkRat (383337) 500000))]
theorem bittt_node_rpmpmmmmmStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox9 bittt_node_rpmpmmmmmStage1CutData10 = some bittt_node_rpmpmmmmmStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData11 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmmmmStage1CutBox11 : Box := [((mkRat (350743) 500000), (mkRat (910123) 1000000)), ((mkRat (175397) 250000), (mkRat (456379) 500000)), ((mkRat (305667) 1000000), (mkRat (397669) 1000000)), ((mkRat (101889) 1000000), (mkRat (225191) 1000000)), ((mkRat (485649) 1000000), (mkRat (312167) 500000)), ((mkRat (101889) 1000000), (mkRat (195297) 1000000)), ((mkRat (163619) 500000), (mkRat (56579) 100000)), ((mkRat (433529) 1000000), (mkRat (651221) 1000000)), ((mkRat (6971) 8000), 1), ((mkRat (616319) 1000000), (mkRat (27293) 31250)), ((mkRat (330059) 500000), (mkRat (167269) 200000)), ((mkRat (415469) 500000), 1), ((mkRat (674981) 1000000), (mkRat (404509) 500000)), ((mkRat (55087) 100000), (mkRat (383337) 500000))]
theorem bittt_node_rpmpmmmmmStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox10 bittt_node_rpmpmmmmmStage1CutData11 = some bittt_node_rpmpmmmmmStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData12 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmmmmStage1CutBox12 : Box := [((mkRat (350743) 500000), (mkRat (910123) 1000000)), ((mkRat (175397) 250000), (mkRat (456379) 500000)), ((mkRat (305667) 1000000), (mkRat (397669) 1000000)), ((mkRat (101889) 1000000), (mkRat (225191) 1000000)), ((mkRat (485649) 1000000), (mkRat (312167) 500000)), ((mkRat (101889) 1000000), (mkRat (195297) 1000000)), ((mkRat (354471) 1000000), (mkRat (56579) 100000)), ((mkRat (445839) 1000000), (mkRat (651221) 1000000)), ((mkRat (6971) 8000), 1), ((mkRat (616319) 1000000), (mkRat (27293) 31250)), ((mkRat (330059) 500000), (mkRat (167269) 200000)), ((mkRat (415469) 500000), 1), ((mkRat (674981) 1000000), (mkRat (806851) 1000000)), ((mkRat (278433) 500000), (mkRat (765641) 1000000))]
theorem bittt_node_rpmpmmmmmStage1Cut12_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox11 bittt_node_rpmpmmmmmStage1CutData12 = some bittt_node_rpmpmmmmmStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData13 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmmmmStage1CutBox13 : Box := [((mkRat (350743) 500000), (mkRat (910123) 1000000)), ((mkRat (175397) 250000), (mkRat (456379) 500000)), ((mkRat (62431) 200000), (mkRat (397669) 1000000)), ((mkRat (101889) 1000000), (mkRat (225191) 1000000)), ((mkRat (245039) 500000), (mkRat (312167) 500000)), ((mkRat (101889) 1000000), (mkRat (155279) 1000000)), ((mkRat (354471) 1000000), (mkRat (266463) 500000)), ((mkRat (445839) 1000000), (mkRat (651221) 1000000)), ((mkRat (6971) 8000), 1), ((mkRat (616319) 1000000), (mkRat (27293) 31250)), ((mkRat (330059) 500000), (mkRat (167269) 200000)), ((mkRat (415469) 500000), 1), ((mkRat (674981) 1000000), (mkRat (806851) 1000000)), ((mkRat (278433) 500000), (mkRat (765641) 1000000))]
theorem bittt_node_rpmpmmmmmStage1Cut13_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox12 bittt_node_rpmpmmmmmStage1CutData13 = some bittt_node_rpmpmmmmmStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData14 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmmmmStage1CutBox14 : Box := [((mkRat (175397) 250000), (mkRat (910123) 1000000)), ((mkRat (175397) 250000), (mkRat (456379) 500000)), ((mkRat (62431) 200000), (mkRat (397669) 1000000)), ((mkRat (101889) 1000000), (mkRat (225191) 1000000)), ((mkRat (245039) 500000), (mkRat (622051) 1000000)), ((mkRat (101889) 1000000), (mkRat (155279) 1000000)), ((mkRat (354471) 1000000), (mkRat (266463) 500000)), ((mkRat (463377) 1000000), (mkRat (635473) 1000000)), ((mkRat (6971) 8000), 1), ((mkRat (616319) 1000000), (mkRat (27293) 31250)), ((mkRat (330059) 500000), (mkRat (167269) 200000)), ((mkRat (415469) 500000), 1), ((mkRat (679769) 1000000), (mkRat (806851) 1000000)), ((mkRat (278433) 500000), (mkRat (765641) 1000000))]
theorem bittt_node_rpmpmmmmmStage1Cut14_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox13 bittt_node_rpmpmmmmmStage1CutData14 = some bittt_node_rpmpmmmmmStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData15 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmmmmStage1CutBox15 : Box := [((mkRat (175397) 250000), (mkRat (910123) 1000000)), ((mkRat (175911) 250000), (mkRat (910123) 1000000)), ((mkRat (62431) 200000), (mkRat (396507) 1000000)), ((mkRat (101889) 1000000), (mkRat (106013) 500000)), ((mkRat (245039) 500000), (mkRat (622051) 1000000)), ((mkRat (101889) 1000000), (mkRat (155279) 1000000)), ((mkRat (354471) 1000000), (mkRat (266463) 500000)), ((mkRat (463377) 1000000), (mkRat (635473) 1000000)), ((mkRat (6971) 8000), 1), ((mkRat (616319) 1000000), (mkRat (27293) 31250)), ((mkRat (330059) 500000), (mkRat (167269) 200000)), ((mkRat (417583) 500000), 1), ((mkRat (679769) 1000000), (mkRat (806851) 1000000)), ((mkRat (278433) 500000), (mkRat (765641) 1000000))]
theorem bittt_node_rpmpmmmmmStage1Cut15_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox14 bittt_node_rpmpmmmmmStage1CutData15 = some bittt_node_rpmpmmmmmStage1CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData16 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmmmmStage1CutBox16 : Box := [((mkRat (175397) 250000), (mkRat (910123) 1000000)), ((mkRat (175911) 250000), (mkRat (910123) 1000000)), ((mkRat (62431) 200000), (mkRat (396507) 1000000)), ((mkRat (102183) 1000000), (mkRat (106013) 500000)), ((mkRat (245039) 500000), (mkRat (622051) 1000000)), ((mkRat (101889) 1000000), (mkRat (155279) 1000000)), ((mkRat (354471) 1000000), (mkRat (266463) 500000)), ((mkRat (463377) 1000000), (mkRat (635473) 1000000)), ((mkRat (6971) 8000), 1), ((mkRat (155727) 250000), (mkRat (87297) 100000)), ((mkRat (330059) 500000), (mkRat (83429) 100000)), ((mkRat (83799) 100000), 1), ((mkRat (679769) 1000000), (mkRat (806851) 1000000)), ((mkRat (278433) 500000), (mkRat (765641) 1000000))]
theorem bittt_node_rpmpmmmmmStage1Cut16_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox15 bittt_node_rpmpmmmmmStage1CutData16 = some bittt_node_rpmpmmmmmStage1CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData17 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 80).take 5
def bittt_node_rpmpmmmmmStage1CutBox17 : Box := [((mkRat (175397) 250000), (mkRat (226437) 250000)), ((mkRat (175911) 250000), (mkRat (910123) 1000000)), ((mkRat (62431) 200000), (mkRat (396507) 1000000)), ((mkRat (102183) 1000000), (mkRat (106013) 500000)), ((mkRat (245039) 500000), (mkRat (622051) 1000000)), ((mkRat (102183) 1000000), (mkRat (155279) 1000000)), ((mkRat (354471) 1000000), (mkRat (266463) 500000)), ((mkRat (463377) 1000000), (mkRat (635473) 1000000)), ((mkRat (21899) 25000), 1), ((mkRat (155727) 250000), (mkRat (87297) 100000)), ((mkRat (132119) 200000), (mkRat (83429) 100000)), ((mkRat (83799) 100000), 1), ((mkRat (679769) 1000000), (mkRat (806851) 1000000)), ((mkRat (278433) 500000), (mkRat (764889) 1000000))]
theorem bittt_node_rpmpmmmmmStage1Cut17_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox16 bittt_node_rpmpmmmmmStage1CutData17 = some bittt_node_rpmpmmmmmStage1CutBox17 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData18 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 85).take 5
def bittt_node_rpmpmmmmmStage1CutBox18 : Box := [((mkRat (175397) 250000), (mkRat (226437) 250000)), ((mkRat (175911) 250000), (mkRat (910123) 1000000)), ((mkRat (313773) 1000000), (mkRat (396507) 1000000)), ((mkRat (102183) 1000000), (mkRat (106013) 500000)), ((mkRat (245039) 500000), (mkRat (622051) 1000000)), ((mkRat (102183) 1000000), (mkRat (155279) 1000000)), ((mkRat (181629) 500000), (mkRat (262889) 500000)), ((mkRat (463377) 1000000), (mkRat (635473) 1000000)), ((mkRat (21899) 25000), 1), ((mkRat (155727) 250000), (mkRat (87297) 100000)), ((mkRat (132119) 200000), (mkRat (83429) 100000)), ((mkRat (83799) 100000), 1), ((mkRat (679769) 1000000), (mkRat (25131) 31250)), ((mkRat (140929) 250000), (mkRat (764889) 1000000))]
theorem bittt_node_rpmpmmmmmStage1Cut18_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox17 bittt_node_rpmpmmmmmStage1CutData18 = some bittt_node_rpmpmmmmmStage1CutBox18 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData19 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 90).take 5
def bittt_node_rpmpmmmmmStage1CutBox19 : Box := [((mkRat (175397) 250000), (mkRat (226437) 250000)), ((mkRat (175911) 250000), (mkRat (910123) 1000000)), ((mkRat (313773) 1000000), (mkRat (396507) 1000000)), ((mkRat (102183) 1000000), (mkRat (106013) 500000)), ((mkRat (15383) 31250), (mkRat (621669) 1000000)), ((mkRat (102183) 1000000), (mkRat (9603) 62500)), ((mkRat (181629) 500000), (mkRat (65211) 125000)), ((mkRat (476341) 1000000), (mkRat (635473) 1000000)), ((mkRat (21899) 25000), 1), ((mkRat (155727) 250000), (mkRat (87297) 100000)), ((mkRat (132119) 200000), (mkRat (83429) 100000)), ((mkRat (83799) 100000), 1), ((mkRat (679769) 1000000), (mkRat (25131) 31250)), ((mkRat (140929) 250000), (mkRat (764889) 1000000))]
theorem bittt_node_rpmpmmmmmStage1Cut19_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox18 bittt_node_rpmpmmmmmStage1CutData19 = some bittt_node_rpmpmmmmmStage1CutBox19 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData20 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 95).take 5
def bittt_node_rpmpmmmmmStage1CutBox20 : Box := [((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (313773) 1000000), (mkRat (39631) 100000)), ((mkRat (102183) 1000000), (mkRat (106013) 500000)), ((mkRat (15383) 31250), (mkRat (621669) 1000000)), ((mkRat (102183) 1000000), (mkRat (9603) 62500)), ((mkRat (181629) 500000), (mkRat (65211) 125000)), ((mkRat (476341) 1000000), (mkRat (627763) 1000000)), ((mkRat (21899) 25000), 1), ((mkRat (155727) 250000), (mkRat (87297) 100000)), ((mkRat (132119) 200000), (mkRat (83429) 100000)), ((mkRat (83799) 100000), 1), ((mkRat (682377) 1000000), (mkRat (25131) 31250)), ((mkRat (140929) 250000), (mkRat (764889) 1000000))]
theorem bittt_node_rpmpmmmmmStage1Cut20_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox19 bittt_node_rpmpmmmmmStage1CutData20 = some bittt_node_rpmpmmmmmStage1CutBox20 := by
  decide +kernel

def bittt_node_rpmpmmmmmStage1CutData21 : List Cut := (bittt_node_rpmpmmmmmStage1.coordinate.updates.drop 100).take 1
def bittt_node_rpmpmmmmmStage1CutBox21 : Box := [((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (313773) 1000000), (mkRat (39631) 100000)), ((mkRat (102183) 1000000), (mkRat (210169) 1000000)), ((mkRat (15383) 31250), (mkRat (621669) 1000000)), ((mkRat (102183) 1000000), (mkRat (9603) 62500)), ((mkRat (181629) 500000), (mkRat (65211) 125000)), ((mkRat (476341) 1000000), (mkRat (627763) 1000000)), ((mkRat (21899) 25000), 1), ((mkRat (155727) 250000), (mkRat (87297) 100000)), ((mkRat (132119) 200000), (mkRat (83429) 100000)), ((mkRat (83799) 100000), 1), ((mkRat (682377) 1000000), (mkRat (25131) 31250)), ((mkRat (140929) 250000), (mkRat (764889) 1000000))]
theorem bittt_node_rpmpmmmmmStage1Cut21_checked : fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1CutBox20 bittt_node_rpmpmmmmmStage1CutData21 = some bittt_node_rpmpmmmmmStage1CutBox21 := by
  decide +kernel

theorem bittt_node_rpmpmmmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1.coordinate.updates = some bittt_node_rpmpmmmmmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmmmmStage1CutData1 ++ (bittt_node_rpmpmmmmmStage1CutData2 ++ (bittt_node_rpmpmmmmmStage1CutData3 ++ (bittt_node_rpmpmmmmmStage1CutData4 ++ (bittt_node_rpmpmmmmmStage1CutData5 ++ (bittt_node_rpmpmmmmmStage1CutData6 ++ (bittt_node_rpmpmmmmmStage1CutData7 ++ (bittt_node_rpmpmmmmmStage1CutData8 ++ (bittt_node_rpmpmmmmmStage1CutData9 ++ (bittt_node_rpmpmmmmmStage1CutData10 ++ (bittt_node_rpmpmmmmmStage1CutData11 ++ (bittt_node_rpmpmmmmmStage1CutData12 ++ (bittt_node_rpmpmmmmmStage1CutData13 ++ (bittt_node_rpmpmmmmmStage1CutData14 ++ (bittt_node_rpmpmmmmmStage1CutData15 ++ (bittt_node_rpmpmmmmmStage1CutData16 ++ (bittt_node_rpmpmmmmmStage1CutData17 ++ (bittt_node_rpmpmmmmmStage1CutData18 ++ (bittt_node_rpmpmmmmmStage1CutData19 ++ (bittt_node_rpmpmmmmmStage1CutData20 ++ (bittt_node_rpmpmmmmmStage1CutData21))))))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmmmmStage1CutBox21 = bittt_node_rpmpmmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1Input updates = some bittt_node_rpmpmmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut16_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut17_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut18_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut19_checked (fastRefineBox_compose bittt_node_rpmpmmmmmStage1Cut20_checked (bittt_node_rpmpmmmmmStage1Cut21_checked))))))))))))))))))))))

theorem bittt_node_rpmpmmmmmStage1Coordinate_checked :
    bittt_node_rpmpmmmmmStage1.coordinate.check .bittt bittt_node_rpmpmmmmmStage1Input bittt_node_rpmpmmmmmStage1Facts6 bittt_node_rpmpmmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmmmmStage1Factors_checked bittt_node_rpmpmmmmmStage1Cuts_checked

theorem bittt_node_rpmpmmmmmStage1_checked : bittt_node_rpmpmmmmmStage1.check .bittt bittt_node_rpmpmmmmmStage1Input (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmmmmStage1Signs_checked bittt_node_rpmpmmmmmStage1Area_checked (bittt_node_rpmpmmmmmStage1Records_eq ▸ bittt_node_rpmpmmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
