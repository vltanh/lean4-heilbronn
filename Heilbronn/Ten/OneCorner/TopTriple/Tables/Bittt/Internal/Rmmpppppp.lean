module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmpppppp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppppStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (14435182251) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 4, ((2, 4, 5), true)⟩ 8 4 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 4, 5), [], 0, ((0, 3, 5), true)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 5, 7), [], 0, ((0, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 0, ((0, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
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
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (307607) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (5631180741) 22675000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (176582786893) 226750000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (709690549) 1000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (183395967079) 226750000000)))], #[⟨.relation (.fan (0, 1, 4) 5), [34, 13, 9], ⟨areaIndex (0, 1, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [7, 3, 9, 0, 34], ⟨areaIndex (0, 2, 5), true, ((mkRat (64477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 9, 1, 34], ⟨areaIndex (0, 3, 5), true, ((mkRat (66191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [10, 3, 9, 5, 34], ⟨areaIndex (0, 5, 7), true, ((mkRat (121869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 8, 19, 6, 37], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [18, 45, 22, 8, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (126807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [20, 2, 14, 8, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (94293) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [20, 2, 14, 8, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (200037) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 13, 47, 3, 8, 12, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [8, 32, 20, 11, 50, 24, 38], ⟨areaIndex (4, 6, 7), true, ((mkRat (127229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 44, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (157477) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [51, 45, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (28503) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [16, 3, 46], ⟨areaIndex (0, 1, 7), true, ((mkRat (307869) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [19, 8, 37], ⟨areaIndex (0, 4, 7), true, ((mkRat (4547) 15625))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [4, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (5289) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [34, 13, 9, 3, 53, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (137263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [34, 13, 9, 3, 54, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (299069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 13, 9, 3, 4, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (10359) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [34, 13, 9, 3, 55, 56], ⟨areaIndex (0, 5, 7), true, ((mkRat (138401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 8, true⟩, [37, 24, 11, 48, 50, 20, 29], ⟨areaIndex (4, 6, 8), true, ((mkRat (125991) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 4, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 4, 8) false .box), ((mkRat (394577) 500000))⟩, ⟨.seed (.cost (2, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (22557383) 28343750))⟩⟩) ⟨areaIndex (3, 4, 8), areaIndex (2, 3, 8), areaIndex (2, 4, 8), (mkRat (20164) 15625)⟩, [20, 41], ⟨areaIndex (2, 4, 8), true, ((mkRat (125567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 58, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (323263) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [51, 59, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (490353) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [15, 3, 60], ⟨areaIndex (0, 1, 6), true, ((mkRat (28959) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [16, 3, 61], ⟨areaIndex (0, 1, 7), true, ((mkRat (324401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 64, 33], ⟨areaIndex (0, 2, 4), true, ((mkRat (296859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [68, 3, 9, 64, 34], ⟨areaIndex (0, 2, 5), true, ((mkRat (14331) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 9, 65, 34], ⟨areaIndex (0, 3, 5), true, ((mkRat (306997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [9, 66, 57, 3, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (106037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [56, 3, 9, 67, 34], ⟨areaIndex (0, 5, 7), true, ((mkRat (142221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 69, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (32931) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [51, 70, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (498281) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [15, 3, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (292037) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [16, 3, 72], ⟨areaIndex (0, 1, 7), true, ((mkRat (328221) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [75, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (177157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [34, 13, 9, 3, 73, 68], ⟨areaIndex (0, 2, 5), true, ((mkRat (36177) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [34, 13, 9, 3, 74, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (308829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 13, 9, 3, 75, 77], ⟨areaIndex (0, 5, 6), true, ((mkRat (108431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [34, 13, 9, 3, 76, 56], ⟨areaIndex (0, 5, 7), true, ((mkRat (2236) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 78, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (82677) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [51, 79, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (500113) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [15, 3, 80], ⟨areaIndex (0, 1, 6), true, ((mkRat (294431) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [16, 3, 81], ⟨areaIndex (0, 1, 7), true, ((mkRat (20569) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 82, 33], ⟨areaIndex (0, 2, 4), true, ((mkRat (303099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [86, 3, 9, 82, 34], ⟨areaIndex (0, 2, 5), true, ((mkRat (146473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 9, 83, 34], ⟨areaIndex (0, 3, 5), true, ((mkRat (77313) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [9, 84, 77, 3, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (13623) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [56, 3, 9, 85, 34], ⟨areaIndex (0, 5, 7), true, ((mkRat (35827) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 87, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (332473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [51, 88, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (62567) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [15, 3, 89], ⟨areaIndex (0, 1, 6), true, ((mkRat (36873) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [16, 3, 90], ⟨areaIndex (0, 1, 7), true, ((mkRat (82327) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [93, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (35789) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [34, 13, 9, 3, 91, 86], ⟨areaIndex (0, 2, 5), true, ((mkRat (146881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [34, 13, 9, 3, 92, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (6187) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 13, 9, 3, 93, 95], ⟨areaIndex (0, 5, 6), true, ((mkRat (4381) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [34, 13, 9, 3, 94, 56], ⟨areaIndex (0, 5, 7), true, ((mkRat (28671) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 96, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (332881) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [51, 97, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (250317) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [15, 3, 98], ⟨areaIndex (0, 1, 6), true, ((mkRat (11821) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [16, 3, 99], ⟨areaIndex (0, 1, 7), true, ((mkRat (65871) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 100, 33], ⟨areaIndex (0, 2, 4), true, ((mkRat (7623) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [104, 3, 9, 100, 34], ⟨areaIndex (0, 2, 5), true, ((mkRat (36849) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 9, 101, 34], ⟨areaIndex (0, 3, 5), true, ((mkRat (309373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [9, 102, 95, 3, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (2193) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [56, 3, 9, 103, 34], ⟨areaIndex (0, 5, 7), true, ((mkRat (71683) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 105, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (83349) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [51, 106, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (500657) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [15, 3, 107], ⟨areaIndex (0, 1, 6), true, ((mkRat (5913) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [16, 3, 108], ⟨areaIndex (0, 1, 7), true, ((mkRat (164683) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [111, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (179349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [34, 13, 9, 3, 109, 104], ⟨areaIndex (0, 2, 5), true, ((mkRat (29503) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [34, 13, 9, 3, 110, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (154689) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 13, 9, 3, 111, 113], ⟨areaIndex (0, 5, 6), true, ((mkRat (27443) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [34, 13, 9, 3, 112, 56], ⟨areaIndex (0, 5, 7), true, ((mkRat (143369) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 114, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (66703) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [51, 115, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (250331) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [15, 3, 116], ⟨areaIndex (0, 1, 6), true, ((mkRat (73943) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [16, 3, 117], ⟨areaIndex (0, 1, 7), true, ((mkRat (329369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 118, 33], ⟨areaIndex (0, 2, 4), true, ((mkRat (305451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [122, 3, 9, 118, 34], ⟨areaIndex (0, 2, 5), true, ((mkRat (29533) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 9, 119, 34], ⟨areaIndex (0, 3, 5), true, ((mkRat (309379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [9, 120, 113, 3, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (109801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 123, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (66733) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [51, 124, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (500663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [15, 3, 125], ⟨areaIndex (0, 1, 6), true, ((mkRat (295801) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [128, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (2243) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [34, 13, 9, 3, 126, 122], ⟨areaIndex (0, 2, 5), true, ((mkRat (1477) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 13, 9, 3, 128, 129], ⟨areaIndex (0, 5, 6), true, ((mkRat (27457) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 130, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (3337) 10000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [15, 3, 131], ⟨areaIndex (0, 1, 6), true, ((mkRat (73957) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 132, 33], ⟨areaIndex (0, 2, 4), true, ((mkRat (152803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [134, 3, 9, 132, 34], ⟨areaIndex (0, 2, 5), true, ((mkRat (4617) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [9, 133, 129, 3, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (54917) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 135, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (20859) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [15, 3, 136], ⟨areaIndex (0, 1, 6), true, ((mkRat (147917) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [138, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (8973) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [34, 13, 9, 3, 137, 134], ⟨areaIndex (0, 2, 5), true, ((mkRat (73877) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 13, 9, 3, 138, 139], ⟨areaIndex (0, 5, 6), true, ((mkRat (1373) 12500))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 140, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (166877) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [15, 3, 141], ⟨areaIndex (0, 1, 6), true, ((mkRat (1849) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 142, 33], ⟨areaIndex (0, 2, 4), true, ((mkRat (305651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [144, 3, 9, 142, 34], ⟨areaIndex (0, 2, 5), true, ((mkRat (147767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [9, 143, 139, 3, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (54921) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [143, 19, 11, 49, 121, 18, 36], ⟨areaIndex (1, 6, 7), true, ((mkRat (131849) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 145, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (333767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [15, 3, 146], ⟨areaIndex (0, 1, 6), true, ((mkRat (147921) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [149, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (35893) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [34, 13, 9, 3, 148, 144], ⟨areaIndex (0, 2, 5), true, ((mkRat (14777) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 13, 9, 3, 149, 150], ⟨areaIndex (0, 5, 6), true, ((mkRat (27461) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [34, 13, 9, 3, 11, 147, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (1717) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 151, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (33377) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [15, 3, 152], ⟨areaIndex (0, 1, 6), true, ((mkRat (73961) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 154, 33], ⟨areaIndex (0, 2, 4), true, ((mkRat (61133) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [156, 3, 9, 154, 34], ⟨areaIndex (0, 2, 5), true, ((mkRat (73887) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [155, 19, 11, 49, 121, 18, 36], ⟨areaIndex (1, 6, 7), true, ((mkRat (2637) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 157, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (166887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [34, 13, 9, 3, 159, 156], ⟨areaIndex (0, 2, 5), true, ((mkRat (5911) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [12, 160, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (13351) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 161, 33], ⟨areaIndex (0, 2, 4), true, ((mkRat (305669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [162, 3, 9, 161, 34], ⟨areaIndex (0, 2, 5), true, ((mkRat (2309) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 163, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (20861) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 2, 8, 164, 33], ⟨areaIndex (0, 2, 4), true, ((mkRat (30567) 100000))⟩⟩]⟩,
   ⟨[⟨.endpoint 165 (0, 2, 4) true, [((mkRat (-30567) 100000), []), (1, [1])]⟩,
    ⟨.endpoint 164 (0, 1, 2) false, [((mkRat (-20861) 62500), []), (1, [0, 1])]⟩,
    ⟨.endpoint 127 (0, 1, 3) false, [((mkRat (-500663) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 63 (2, 4, 8) false, [((mkRat (-125567) 1000000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 19 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 20 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 29 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 43 (0, 1, 5) false, [((mkRat (108211) 500000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 163 (0, 2, 5) true, [((mkRat (-2309) 15625), []), (1, [1, 5])]⟩,
    ⟨.endpoint 13 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 62 (4, 6, 8) true, [((mkRat (-125991) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 155 (0, 1, 6) false, [((mkRat (-73961) 250000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 27 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 31 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 21 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 30 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 28 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 22 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 9 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 158 (1, 6, 7) true, [((mkRat (-2637) 20000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 23 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 17 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 26 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 24 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 153 (5, 6, 7) true, [((mkRat (-1717) 15625), []), (1, [4, 7]), (-1, [4, 9]), (-1, [5, 6]), (1, [5, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 11 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 25 (3, 6, 9) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 12]), (-1, [6, 13]), (-1, [7]), (1, [7, 12]), (1, [13])]⟩],
    [⟨0, 1, true, ((mkRat (30567) 100000))⟩,
    ⟨1, 0, true, ((mkRat (20861) 62500))⟩,
    ⟨1, 1, true, ((mkRat (20861) 62500))⟩,
    ⟨2, 0, true, ((mkRat (500663) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (693303) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (279) 1000))⟩,
    ⟨4, 10, true, ((mkRat (404567) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (680281) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (239981) 500000))⟩,
    ⟨6, 10, true, ((mkRat (586607) 1000000))⟩,
    ⟨6, 11, true, ((mkRat (628209) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (845811) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (312161) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (2309) 15625))⟩,
    ⟨10, 5, false, ((mkRat (768899) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (13016) 15625))⟩,
    ⟨12, 6, true, ((mkRat (73961) 250000))⟩,
    ⟨13, 12, false, ((mkRat (54779) 62500))⟩,
    ⟨14, 13, false, ((mkRat (218787) 250000))⟩,
    ⟨15, 12, true, ((mkRat (30049) 62500))⟩,
    ⟨15, 13, true, ((mkRat (23587) 62500))⟩,
    ⟨16, 13, false, ((mkRat (827861) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (861687) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (3143) 15625))⟩,
    ⟨19, 4, false, ((mkRat (108211) 500000))⟩,
    ⟨19, 5, true, ((mkRat (231101) 500000))⟩,
    ⟨20, 7, false, ((mkRat (164507) 200000))⟩,
    ⟨21, 13, true, ((mkRat (114227) 250000))⟩,
    ⟨22, 2, false, ((mkRat (248261) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (99259) 125000))⟩,
    ⟨23, 11, true, ((mkRat (185237) 250000))⟩,
    ⟨24, 1, true, ((mkRat (74921) 200000))⟩,
    ⟨25, 1, false, ((mkRat (929921) 1000000))⟩,
    ⟨26, 10, false, ((mkRat (54779) 62500))⟩,
    ⟨7, 9, false, ((mkRat (844343) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (438111) 500000))⟩,
    ⟨11, 7, false, ((mkRat (396231) 500000))⟩,
    ⟨15, 12, true, ((mkRat (259187) 500000))⟩,
    ⟨16, 13, false, ((mkRat (409667) 500000))⟩,
    ⟨17, 12, false, ((mkRat (847899) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (1537) 6250))⟩,
    ⟨28, 7, false, ((mkRat (732379) 1000000))⟩,
    ⟨29, 6, true, ((mkRat (341423) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (462521) 1000000))⟩,
    ⟨30, 6, false, ((mkRat (839937) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (795239) 1000000))⟩,
    ⟨23, 11, true, ((mkRat (46401) 62500))⟩,
    ⟨24, 2, true, ((mkRat (12501) 125000))⟩,
    ⟨25, 1, false, ((mkRat (464631) 500000))⟩,
    ⟨26, 10, false, ((mkRat (875057) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (48697) 100000))⟩,
    ⟨6, 10, true, ((mkRat (294501) 500000))⟩,
    ⟨7, 9, false, ((mkRat (33759) 40000))⟩,
    ⟨15, 12, true, ((mkRat (527069) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (817331) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (42317) 50000))⟩,
    ⟨18, 7, true, ((mkRat (133231) 500000))⟩,
    ⟨28, 7, false, ((mkRat (711793) 1000000))⟩,
    ⟨29, 6, true, ((mkRat (361267) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (29311) 62500))⟩,
    ⟨30, 6, false, ((mkRat (166939) 200000))⟩,
    ⟨22, 3, false, ((mkRat (49721) 125000))⟩,
    ⟨23, 8, true, ((mkRat (799553) 1000000))⟩,
    ⟨23, 11, true, ((mkRat (749791) 1000000))⟩],
    [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (361267) 1000000), (mkRat (166939) 200000)), ((mkRat (133231) 500000), (mkRat (711793) 1000000)), ((mkRat (799553) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (42317) 50000)), ((mkRat (29311) 62500), (mkRat (817331) 1000000))]⟩⟩

def bittt_node_rmmppppppStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-204236428929) 500000000000)),
    .box (0, 3, 6) true ((mkRat (-11847956921) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-12943139263) 50000000000)),
    .box (0, 4, 6) false ((mkRat (-9767315247) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-25245110349) 125000000000)),
    .box (0, 5, 7) false ((mkRat (-11681264891) 62500000000)),
    .box (0, 5, 8) false ((mkRat (-13953975601) 250000000000)),
    .box (0, 5, 9) false ((mkRat (-32580047) 488281250)),
    .box (1, 2, 9) true ((mkRat (-1050267991) 31250000000)),
    .box (1, 5, 8) true ((mkRat (15224356243) 250000000000)),
    .box (1, 6, 8) true ((mkRat (39093701841) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-16934482221) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-247398574409) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-217698911947) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-25059056333) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-106833072071) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-11187918601) 62500000000)),
    .box (3, 5, 9) false ((mkRat (18319607927) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-24229484987) 200000000000)),
    .box (4, 5, 9) true ((mkRat (-504063063) 8000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (252617204729) 1000000000000)),
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (674778069) 1000000000)),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 3, 5, 9⟩ ((0, 7, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true),
    .support ⟨(6, 7, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (693303) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (112656214819) 125000000000))),
    (.floor (0, 3, 5) true, ((mkRat (204236428929) 500000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (2319233761) 5000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (49721) 125000))),
    (.cap (0, 2, 4) true .box, ((mkRat (464631) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (121512221) 125000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (95501662947) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (86413537) 100000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (665865311) 1000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (37385495437) 62500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (536400207) 1000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (674778069) 1000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (241587969) 500000000)))], #[⟨.relation (.fan (4, 5, 7) 9), [39, 26, 27], ⟨areaIndex (4, 5, 9), false, ((mkRat (37147) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [13, 4, 15, 3, 33], ⟨areaIndex (2, 3, 4), true, ((mkRat (71833) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [14, 5, 18, 4, 36], ⟨areaIndex (0, 3, 6), true, ((mkRat (50907) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [16, 1, 11, 4, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (242777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [15, 6, 23, 4, 34], ⟨areaIndex (3, 4, 5), true, ((mkRat (321009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [17, 7, 26, 4, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (236677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [17, 23, 44, 26, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (26007) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 7⟩), [17, 27, 19, 26, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (23283) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 10, 41, 2, 4, 9, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (113881) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [24, 5, 8, 44, 7, 18, 38], ⟨areaIndex (0, 4, 6), true, ((mkRat (138531) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 24, 43, 8, 1, 20, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (248901) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 5), [44, 8, 6, 20, 5, 24, 32], ⟨areaIndex (5, 6, 7), true, ((mkRat (156843) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 27, 6, 47, 5, 26, 36], ⟨areaIndex (0, 7, 9), true, ((mkRat (6929) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [20, 42, 8], ⟨areaIndex (0, 3, 7), true, ((mkRat (97407) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [26, 45, 52], ⟨areaIndex (0, 4, 7), true, ((mkRat (110281) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [17, 47, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (60483) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [18, 20, 51], ⟨areaIndex (3, 5, 7), true, ((mkRat (342843) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [26, 46, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (72507) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [29, 48, 5, 2, 45, 12, 17], ⟨areaIndex (4, 5, 9), true, ((mkRat (54681) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [30, 10, 6, 2, 8, 50, 24], ⟨areaIndex (5, 6, 7), true, ((mkRat (86469) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [32, 14, 49, 42, 53, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (100623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [33, 60, 8, 42, 6, 44, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (173267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [34, 26, 52, 45, 53, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (119529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [37, 26, 62, 17, 4, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (125929) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [39, 27, 26, 58, 55, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (31049) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [26, 63, 52], ⟨areaIndex (0, 4, 7), true, ((mkRat (283293) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [14, 18, 61], ⟨areaIndex (3, 4, 5), true, ((mkRat (359267) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [17, 64, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (77549) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [18, 60, 59], ⟨areaIndex (3, 5, 7), true, ((mkRat (366561) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [26, 58, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (147681) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [67, 18, 14, 68, 36], ⟨areaIndex (3, 6, 7), true, ((mkRat (52609) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [17, 65, 26, 4, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (25449) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [17, 69, 66, 26, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (56749) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [67, 27, 68, 26, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (130259) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 24, 43, 8, 1, 70, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (31551) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 27, 6, 73, 5, 26, 36], ⟨areaIndex (0, 7, 9), true, ((mkRat (5597) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [26, 71, 75], ⟨areaIndex (0, 4, 7), true, ((mkRat (57137) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [17, 73, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (316259) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [18, 70, 59], ⟨areaIndex (3, 5, 7), true, ((mkRat (92789) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [26, 72, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (149749) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [30, 10, 6, 2, 8, 74, 24], ⟨areaIndex (5, 6, 7), true, ((mkRat (173757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [33, 70, 8, 42, 6, 66, 79], ⟨areaIndex (4, 5, 6), true, ((mkRat (5639) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [36, 81, 18, 14, 77, 78], ⟨areaIndex (3, 6, 7), true, ((mkRat (171) 1600))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [37, 26, 73, 17, 4, 76], ⟨areaIndex (0, 4, 9), true, ((mkRat (255319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [37, 26, 73, 17, 66, 79], ⟨areaIndex (4, 5, 9), true, ((mkRat (22843) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [39, 27, 26, 84, 77, 78], ⟨areaIndex (3, 7, 9), true, ((mkRat (132311) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [26, 83, 75], ⟨areaIndex (0, 4, 7), true, ((mkRat (572199) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [14, 18, 81], ⟨areaIndex (3, 4, 5), true, ((mkRat (22903) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [17, 85, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (318311) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [18, 82, 80], ⟨areaIndex (3, 5, 7), true, ((mkRat (5838) 15625))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [26, 84, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (60043) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [88, 18, 14, 89, 36], ⟨areaIndex (3, 6, 7), true, ((mkRat (107579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [17, 86, 26, 4, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (255463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [17, 90, 87, 26, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (1806) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [88, 27, 89, 26, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (66591) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 24, 43, 8, 1, 91, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (126543) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 27, 6, 94, 5, 26, 36], ⟨areaIndex (0, 7, 9), true, ((mkRat (44867) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [26, 92, 96], ⟨areaIndex (0, 4, 7), true, ((mkRat (286399) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [17, 94, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (159591) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [18, 91, 80], ⟨areaIndex (3, 5, 7), true, ((mkRat (5849) 15625))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [26, 93, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (18849) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [30, 10, 6, 2, 8, 95, 24], ⟨areaIndex (5, 6, 7), true, ((mkRat (43479) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [33, 91, 8, 42, 6, 87, 100], ⟨areaIndex (4, 5, 6), true, ((mkRat (90939) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [36, 102, 18, 14, 98, 99], ⟨areaIndex (3, 6, 7), true, ((mkRat (6739) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [37, 26, 94, 17, 4, 97], ⟨areaIndex (0, 4, 9), true, ((mkRat (255567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [37, 26, 94, 17, 87, 100], ⟨areaIndex (4, 5, 9), true, ((mkRat (57911) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [39, 27, 26, 105, 98, 99], ⟨areaIndex (3, 7, 9), true, ((mkRat (26697) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [26, 104, 96], ⟨areaIndex (0, 4, 7), true, ((mkRat (286451) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [14, 18, 102], ⟨areaIndex (3, 4, 5), true, ((mkRat (183939) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [17, 106, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (63897) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [18, 103, 101], ⟨areaIndex (3, 5, 7), true, ((mkRat (18737) 50000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [26, 105, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (150911) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [109, 18, 14, 110, 36], ⟨areaIndex (3, 6, 7), true, ((mkRat (53967) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [17, 107, 26, 4, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (51117) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [17, 111, 108, 26, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (116111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [109, 27, 110, 26, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (133621) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 24, 43, 8, 1, 112, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (253187) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 27, 6, 115, 5, 26, 36], ⟨areaIndex (0, 7, 9), true, ((mkRat (224403) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [26, 113, 117], ⟨areaIndex (0, 4, 7), true, ((mkRat (143247) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [17, 115, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (319621) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [18, 112, 101], ⟨areaIndex (3, 5, 7), true, ((mkRat (7497) 20000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [26, 114, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (302111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [30, 10, 6, 2, 8, 116, 24], ⟨areaIndex (5, 6, 7), true, ((mkRat (8697) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [33, 112, 8, 42, 6, 108, 121], ⟨areaIndex (4, 5, 6), true, ((mkRat (11387) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [36, 123, 18, 14, 119, 120], ⟨areaIndex (3, 6, 7), true, ((mkRat (26993) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [37, 26, 115, 17, 4, 118], ⟨areaIndex (0, 4, 9), true, ((mkRat (639) 2500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [37, 26, 115, 17, 108, 121], ⟨areaIndex (4, 5, 9), true, ((mkRat (116161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [39, 27, 26, 126, 119, 120], ⟨areaIndex (3, 7, 9), true, ((mkRat (133669) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [26, 125, 117], ⟨areaIndex (0, 4, 7), true, ((mkRat (573003) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [14, 18, 123], ⟨areaIndex (3, 4, 5), true, ((mkRat (5753) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [17, 127, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (319669) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [18, 124, 122], ⟨areaIndex (3, 5, 7), true, ((mkRat (5858) 15625))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [26, 126, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (302161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [130, 18, 14, 131, 36], ⟨areaIndex (3, 6, 7), true, ((mkRat (107989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [17, 128, 26, 4, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (255603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [17, 132, 129, 26, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (1816) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [130, 27, 131, 26, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (13369) 100000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 24, 43, 8, 1, 133, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (253203) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 27, 6, 136, 5, 26, 36], ⟨areaIndex (0, 7, 9), true, ((mkRat (112207) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [26, 134, 138], ⟨areaIndex (0, 4, 7), true, ((mkRat (573017) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [17, 136, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (31969) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [18, 133, 122], ⟨areaIndex (3, 5, 7), true, ((mkRat (374929) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [26, 135, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (18889) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [30, 10, 6, 2, 8, 137, 24], ⟨areaIndex (5, 6, 7), true, ((mkRat (173943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [33, 133, 8, 42, 6, 129, 142], ⟨areaIndex (4, 5, 6), true, ((mkRat (182261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [36, 144, 18, 14, 140, 141], ⟨areaIndex (3, 6, 7), true, ((mkRat (21599) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [37, 26, 136, 17, 4, 139], ⟨areaIndex (0, 4, 9), true, ((mkRat (51121) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [37, 26, 136, 17, 129, 142], ⟨areaIndex (4, 5, 9), true, ((mkRat (23247) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [39, 27, 26, 147, 140, 141], ⟨areaIndex (3, 7, 9), true, ((mkRat (133697) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [14, 18, 144], ⟨areaIndex (3, 4, 5), true, ((mkRat (368261) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [17, 148, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (319697) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [18, 145, 143], ⟨areaIndex (3, 5, 7), true, ((mkRat (187469) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [26, 147, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (60447) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [150, 18, 14, 151, 36], ⟨areaIndex (3, 6, 7), true, ((mkRat (53999) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [17, 152, 149, 26, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (116249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [150, 27, 151, 26, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (1337) 10000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 24, 43, 8, 1, 153, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (126603) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [17, 155, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (3197) 10000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [18, 153, 143], ⟨areaIndex (3, 5, 7), true, ((mkRat (374941) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [26, 154, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (302249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [30, 10, 6, 2, 8, 156, 24], ⟨areaIndex (5, 6, 7), true, ((mkRat (21743) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [33, 153, 8, 42, 6, 149, 159], ⟨areaIndex (4, 5, 6), true, ((mkRat (45569) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [36, 161, 18, 14, 157, 158], ⟨areaIndex (3, 6, 7), true, ((mkRat (107999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [37, 26, 155, 17, 149, 159], ⟨areaIndex (4, 5, 9), true, ((mkRat (116251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [39, 27, 26, 163, 157, 158], ⟨areaIndex (3, 7, 9), true, ((mkRat (66851) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [162, 42, 8], ⟨areaIndex (0, 3, 7), true, ((mkRat (404627) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [14, 18, 161], ⟨areaIndex (3, 4, 5), true, ((mkRat (92069) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [17, 164, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (159851) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [26, 163, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (302251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [17, 168, 166, 26, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (58127) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 27, 6, 164, 5, 26, 36], ⟨areaIndex (0, 7, 9), true, ((mkRat (7013) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [26, 146, 170], ⟨areaIndex (0, 4, 7), true, ((mkRat (573021) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [26, 169, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (151127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [33, 162, 8, 42, 6, 166, 172], ⟨areaIndex (4, 5, 6), true, ((mkRat (182279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [37, 26, 164, 17, 4, 171], ⟨areaIndex (0, 4, 9), true, ((mkRat (127803) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [37, 26, 164, 17, 166, 172], ⟨areaIndex (4, 5, 9), true, ((mkRat (23251) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 3, false⟩, [39, 27, 26, 175, 4, 5, 165], ⟨areaIndex (0, 3, 9), true, ((mkRat (100191) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [26, 174, 170], ⟨areaIndex (0, 4, 7), true, ((mkRat (286511) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [14, 18, 173], ⟨areaIndex (3, 4, 5), true, ((mkRat (368279) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [26, 175, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (60451) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [33, 162, 8, 42, 6, 178, 179], ⟨areaIndex (4, 5, 6), true, ((mkRat (4557) 25000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [14, 18, 180], ⟨areaIndex (3, 4, 5), true, ((mkRat (9207) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [17, 179, 181, 26, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (3633) 31250))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [24, 5, 8, 181, 177, 18, 38], ⟨areaIndex (0, 4, 6), true, ((mkRat (4666) 15625))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [26, 182, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (18891) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 13 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 22 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 167 (3, 4, 7) false, [((mkRat (-659851) 500000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 16 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 25 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 10 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 164 (3, 7, 9) true, [((mkRat (-66851) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 17 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 26 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 18 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 160 (5, 6, 7) true, [((mkRat (-21743) 125000), []), (1, [4, 7]), (-1, [4, 9]), (-1, [5, 6]), (1, [5, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 6 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 8 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 176 (0, 3, 9) true, [((mkRat (-100191) 200000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 183 (0, 4, 6) false, [((mkRat (-4666) 15625), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 184 (4, 5, 7) true, [((mkRat (-18891) 62500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 24 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 21 (3, 6, 9) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 12]), (-1, [6, 13]), (-1, [7]), (1, [7, 12]), (1, [13])]⟩,
    ⟨.endpoint 27 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 28 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩],
    [⟨0, 2, true, ((mkRat (100079) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (701413) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (927421) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (874983) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (543493) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (589027) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (210989) 250000))⟩,
    ⟨7, 5, false, ((mkRat (191549) 250000))⟩,
    ⟨8, 12, false, ((mkRat (102533) 125000))⟩,
    ⟨9, 12, true, ((mkRat (528693) 1000000))⟩,
    ⟨10, 13, false, ((mkRat (816973) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (268613) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (127601) 200000))⟩,
    ⟨13, 4, false, ((mkRat (211769) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (467609) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (14587) 40000))⟩,
    ⟨15, 13, true, ((mkRat (276933) 500000))⟩,
    ⟨16, 6, true, ((mkRat (373567) 1000000))⟩,
    ⟨17, 5, false, ((mkRat (729129) 1000000))⟩,
    ⟨18, 7, false, ((mkRat (592571) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (830041) 1000000))⟩,
    ⟨20, 13, true, ((mkRat (606597) 1000000))⟩,
    ⟨21, 3, false, ((mkRat (397721) 1000000))⟩,
    ⟨22, 5, false, ((mkRat (172527) 250000))⟩,
    ⟨23, 8, true, ((mkRat (79961) 100000))⟩,
    ⟨23, 11, true, ((mkRat (374941) 500000))⟩,
    ⟨0, 2, true, ((mkRat (50139) 500000))⟩,
    ⟨1, 0, true, ((mkRat (87687) 125000))⟩,
    ⟨2, 1, false, ((mkRat (185479) 200000))⟩,
    ⟨3, 10, false, ((mkRat (437473) 500000))⟩,
    ⟨4, 9, true, ((mkRat (135923) 250000))⟩,
    ⟨5, 10, true, ((mkRat (117819) 200000))⟩,
    ⟨6, 9, false, ((mkRat (421973) 500000))⟩,
    ⟨8, 12, false, ((mkRat (820213) 1000000))⟩,
    ⟨24, 11, true, ((mkRat (378853) 500000))⟩,
    ⟨9, 12, true, ((mkRat (105807) 200000))⟩,
    ⟨10, 13, false, ((mkRat (163379) 200000))⟩,
    ⟨11, 7, true, ((mkRat (135823) 500000))⟩,
    ⟨13, 4, false, ((mkRat (181471) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (29229) 62500))⟩,
    ⟨16, 6, true, ((mkRat (374413) 1000000))⟩,
    ⟨18, 7, false, ((mkRat (592387) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (829057) 1000000))⟩,
    ⟨20, 13, true, ((mkRat (606749) 1000000))⟩,
    ⟨21, 3, false, ((mkRat (99397) 250000))⟩,
    ⟨22, 5, false, ((mkRat (344993) 500000))⟩,
    ⟨23, 8, true, ((mkRat (799733) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (701731) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (463671) 500000))⟩,
    ⟨24, 11, true, ((mkRat (378951) 500000))⟩,
    ⟨9, 12, true, ((mkRat (264549) 500000))⟩,
    ⟨10, 13, false, ((mkRat (408441) 500000))⟩,
    ⟨11, 7, true, ((mkRat (54411) 200000))⟩,
    ⟨13, 4, false, ((mkRat (181331) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (23391) 50000))⟩,
    ⟨16, 6, true, ((mkRat (374527) 1000000))⟩,
    ⟨18, 7, false, ((mkRat (296181) 500000))⟩,
    ⟨19, 6, false, ((mkRat (207231) 250000))⟩,
    ⟨20, 13, true, ((mkRat (151709) 250000))⟩],
    [((mkRat (701731) 1000000), 1), ((mkRat (74921) 200000), (mkRat (463671) 500000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (93) 1000), (mkRat (181331) 1000000)), ((mkRat (23391) 50000), (mkRat (344993) 500000)), ((mkRat (374527) 1000000), (mkRat (207231) 250000)), ((mkRat (54411) 200000), (mkRat (296181) 500000)), ((mkRat (799733) 1000000), 1), ((mkRat (135923) 250000), (mkRat (421973) 500000)), ((mkRat (117819) 200000), (mkRat (437473) 500000)), ((mkRat (378951) 500000), 1), ((mkRat (264549) 500000), (mkRat (820213) 1000000)), ((mkRat (151709) 250000), (mkRat (408441) 500000))]⟩⟩

def bittt_node_rmmppppppStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppppStage0Facts0 : List SFact := (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmppppppStage0SignData1 : List SignStep := (bittt_node_rmmppppppStage0.signs.drop 0).take 8
def bittt_node_rmmppppppStage0Facts1 : List SFact := bittt_node_rmmppppppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppStage0Facts0
theorem bittt_node_rmmppppppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts0 bittt_node_rmmppppppStage0SignData1 = some bittt_node_rmmppppppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppppStage0SignData2 : List SignStep := (bittt_node_rmmppppppStage0.signs.drop 8).take 8
def bittt_node_rmmppppppStage0Facts2 : List SFact := bittt_node_rmmppppppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppStage0Facts1
theorem bittt_node_rmmppppppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts1 bittt_node_rmmppppppStage0SignData2 = some bittt_node_rmmppppppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppppStage0SignData3 : List SignStep := (bittt_node_rmmppppppStage0.signs.drop 16).take 8
def bittt_node_rmmppppppStage0Facts3 : List SFact := bittt_node_rmmppppppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppStage0Facts2
theorem bittt_node_rmmppppppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts2 bittt_node_rmmppppppStage0SignData3 = some bittt_node_rmmppppppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppppStage0SignData4 : List SignStep := (bittt_node_rmmppppppStage0.signs.drop 24).take 8
def bittt_node_rmmppppppStage0Facts4 : List SFact := bittt_node_rmmppppppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppStage0Facts3
theorem bittt_node_rmmppppppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts3 bittt_node_rmmppppppStage0SignData4 = some bittt_node_rmmppppppStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppppStage0SignData5 : List SignStep := (bittt_node_rmmppppppStage0.signs.drop 32).take 2
def bittt_node_rmmppppppStage0Facts5 : List SFact := bittt_node_rmmppppppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppStage0Facts4
theorem bittt_node_rmmppppppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts4 bittt_node_rmmppppppStage0SignData5 = some bittt_node_rmmppppppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts0 bittt_node_rmmppppppStage0.signs = some bittt_node_rmmppppppStage0Facts5 := by
  let chunks := bittt_node_rmmppppppStage0SignData1 ++ (bittt_node_rmmppppppStage0SignData2 ++ (bittt_node_rmmppppppStage0SignData3 ++ (bittt_node_rmmppppppStage0SignData4 ++ (bittt_node_rmmppppppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts0 steps = some bittt_node_rmmppppppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppppStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppppStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppppStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppppStage0Signs4_checked (bittt_node_rmmppppppStage0Signs5_checked)))))

theorem bittt_node_rmmppppppStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppppStage0.area.seeds (40,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Seeds_checked : bittt_node_rmmppppppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppppStage0Seeds0_checked, bittt_node_rmmppppppStage0Seeds1_checked, bittt_node_rmmppppppStage0Seeds2_checked, bittt_node_rmmppppppStage0Seeds3_checked, bittt_node_rmmppppppStage0Seeds4_checked, bittt_node_rmmppppppStage0Seeds5_checked]

def bittt_node_rmmppppppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (307607) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (5631180741) 22675000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨134, false, ((mkRat (176582786893) 226750000000))⟩,
    ⟨238, false, ((mkRat (709690549) 1000000000))⟩,
    ⟨345, false, ((mkRat (183395967079) 226750000000))⟩,
    ⟨15, false, ((mkRat (108211) 500000))⟩,
    ⟨25, true, ((mkRat (64477) 500000))⟩,
    ⟨35, true, ((mkRat (66191) 250000))⟩,
    ⟨57, true, ((mkRat (121869) 1000000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨36, true, ((mkRat (126807) 1000000))⟩,
    ⟨134, true, ((mkRat (94293) 500000))⟩,
    ⟨48, true, ((mkRat (200037) 1000000))⟩,
    ⟨135, true, ((mkRat (24571) 250000))⟩,
    ⟨467, true, ((mkRat (127229) 1000000))⟩,
    ⟨12, true, ((mkRat (157477) 500000))⟩,
    ⟨13, true, ((mkRat (28503) 62500))⟩,
    ⟨17, true, ((mkRat (307869) 1000000))⟩,
    ⟨47, true, ((mkRat (4547) 15625))⟩,
    ⟨46, true, ((mkRat (5289) 31250))⟩,
    ⟨25, true, ((mkRat (137263) 1000000))⟩,
    ⟨35, true, ((mkRat (299069) 1000000))⟩,
    ⟨56, true, ((mkRat (10359) 100000))⟩,
    ⟨57, true, ((mkRat (138401) 1000000))⟩,
    ⟨468, true, ((mkRat (125991) 1000000))⟩,
    ⟨248, true, ((mkRat (125567) 1000000))⟩,
    ⟨12, true, ((mkRat (323263) 1000000))⟩,
    ⟨13, true, ((mkRat (490353) 1000000))⟩,
    ⟨16, true, ((mkRat (28959) 100000))⟩,
    ⟨17, true, ((mkRat (324401) 1000000))⟩,
    ⟨24, true, ((mkRat (296859) 1000000))⟩,
    ⟨25, true, ((mkRat (14331) 100000))⟩,
    ⟨35, true, ((mkRat (306997) 1000000))⟩,
    ⟨56, true, ((mkRat (106037) 1000000))⟩,
    ⟨57, true, ((mkRat (142221) 1000000))⟩,
    ⟨12, true, ((mkRat (32931) 100000))⟩,
    ⟨13, true, ((mkRat (498281) 1000000))⟩,
    ⟨16, true, ((mkRat (292037) 1000000))⟩,
    ⟨17, true, ((mkRat (328221) 1000000))⟩,
    ⟨46, true, ((mkRat (177157) 1000000))⟩,
    ⟨25, true, ((mkRat (36177) 250000))⟩,
    ⟨35, true, ((mkRat (308829) 1000000))⟩,
    ⟨56, true, ((mkRat (108431) 1000000))⟩,
    ⟨57, true, ((mkRat (2236) 15625))⟩,
    ⟨12, true, ((mkRat (82677) 250000))⟩,
    ⟨13, true, ((mkRat (500113) 1000000))⟩,
    ⟨16, true, ((mkRat (294431) 1000000))⟩,
    ⟨17, true, ((mkRat (20569) 62500))⟩,
    ⟨24, true, ((mkRat (303099) 1000000))⟩,
    ⟨25, true, ((mkRat (146473) 1000000))⟩,
    ⟨35, true, ((mkRat (77313) 250000))⟩,
    ⟨56, true, ((mkRat (13623) 125000))⟩,
    ⟨57, true, ((mkRat (35827) 250000))⟩,
    ⟨12, true, ((mkRat (332473) 1000000))⟩,
    ⟨13, true, ((mkRat (62567) 125000))⟩,
    ⟨16, true, ((mkRat (36873) 125000))⟩,
    ⟨17, true, ((mkRat (82327) 250000))⟩,
    ⟨46, true, ((mkRat (35789) 200000))⟩,
    ⟨25, true, ((mkRat (146881) 1000000))⟩,
    ⟨35, true, ((mkRat (6187) 20000))⟩,
    ⟨56, true, ((mkRat (4381) 40000))⟩,
    ⟨57, true, ((mkRat (28671) 200000))⟩,
    ⟨12, true, ((mkRat (332881) 1000000))⟩,
    ⟨13, true, ((mkRat (250317) 500000))⟩,
    ⟨16, true, ((mkRat (11821) 40000))⟩,
    ⟨17, true, ((mkRat (65871) 200000))⟩,
    ⟨24, true, ((mkRat (7623) 25000))⟩,
    ⟨25, true, ((mkRat (36849) 250000))⟩,
    ⟨35, true, ((mkRat (309373) 1000000))⟩,
    ⟨56, true, ((mkRat (2193) 20000))⟩,
    ⟨57, true, ((mkRat (71683) 500000))⟩,
    ⟨12, true, ((mkRat (83349) 250000))⟩,
    ⟨13, true, ((mkRat (500657) 1000000))⟩,
    ⟨16, true, ((mkRat (5913) 20000))⟩,
    ⟨17, true, ((mkRat (164683) 500000))⟩,
    ⟨46, true, ((mkRat (179349) 1000000))⟩,
    ⟨25, true, ((mkRat (29503) 200000))⟩,
    ⟨35, true, ((mkRat (154689) 500000))⟩,
    ⟨56, true, ((mkRat (27443) 250000))⟩,
    ⟨57, true, ((mkRat (143369) 1000000))⟩,
    ⟨12, true, ((mkRat (66703) 200000))⟩,
    ⟨13, true, ((mkRat (250331) 500000))⟩,
    ⟨16, true, ((mkRat (73943) 250000))⟩,
    ⟨17, true, ((mkRat (329369) 1000000))⟩,
    ⟨24, true, ((mkRat (305451) 1000000))⟩,
    ⟨25, true, ((mkRat (29533) 200000))⟩,
    ⟨35, true, ((mkRat (309379) 1000000))⟩,
    ⟨56, true, ((mkRat (109801) 1000000))⟩,
    ⟨12, true, ((mkRat (66733) 200000))⟩,
    ⟨13, true, ((mkRat (500663) 1000000))⟩,
    ⟨16, true, ((mkRat (295801) 1000000))⟩,
    ⟨46, true, ((mkRat (2243) 12500))⟩,
    ⟨25, true, ((mkRat (1477) 10000))⟩,
    ⟨56, true, ((mkRat (27457) 250000))⟩,
    ⟨12, true, ((mkRat (3337) 10000))⟩,
    ⟨16, true, ((mkRat (73957) 250000))⟩,
    ⟨24, true, ((mkRat (152803) 500000))⟩,
    ⟨25, true, ((mkRat (4617) 31250))⟩,
    ⟨56, true, ((mkRat (54917) 500000))⟩,
    ⟨12, true, ((mkRat (20859) 62500))⟩,
    ⟨16, true, ((mkRat (147917) 500000))⟩,
    ⟨46, true, ((mkRat (8973) 50000))⟩,
    ⟨25, true, ((mkRat (73877) 500000))⟩,
    ⟨56, true, ((mkRat (1373) 12500))⟩,
    ⟨12, true, ((mkRat (166877) 500000))⟩,
    ⟨16, true, ((mkRat (1849) 6250))⟩,
    ⟨24, true, ((mkRat (305651) 1000000))⟩,
    ⟨25, true, ((mkRat (147767) 1000000))⟩,
    ⟨56, true, ((mkRat (54921) 500000))⟩,
    ⟨167, true, ((mkRat (131849) 1000000))⟩,
    ⟨12, true, ((mkRat (333767) 1000000))⟩,
    ⟨16, true, ((mkRat (147921) 500000))⟩,
    ⟨46, true, ((mkRat (35893) 200000))⟩,
    ⟨25, true, ((mkRat (14777) 100000))⟩,
    ⟨56, true, ((mkRat (27461) 250000))⟩,
    ⟨567, true, ((mkRat (1717) 15625))⟩,
    ⟨12, true, ((mkRat (33377) 100000))⟩,
    ⟨16, true, ((mkRat (73961) 250000))⟩,
    ⟨24, true, ((mkRat (61133) 200000))⟩,
    ⟨25, true, ((mkRat (73887) 500000))⟩,
    ⟨167, true, ((mkRat (2637) 20000))⟩,
    ⟨12, true, ((mkRat (166887) 500000))⟩,
    ⟨25, true, ((mkRat (5911) 40000))⟩,
    ⟨12, true, ((mkRat (13351) 40000))⟩,
    ⟨24, true, ((mkRat (305669) 1000000))⟩,
    ⟨25, true, ((mkRat (2309) 15625))⟩,
    ⟨12, true, ((mkRat (20861) 62500))⟩,
    ⟨24, true, ((mkRat (30567) 100000))⟩]
theorem bittt_node_rmmppppppStage0Records_eq : bittt_node_rmmppppppStage0Records = bittt_node_rmmppppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppppStage0Area0_checked :
    bittt_node_rmmppppppStage0.area.checkSlice .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 bittt_node_rmmppppppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Area1_checked :
    bittt_node_rmmppppppStage0.area.checkSlice .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 bittt_node_rmmppppppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Area2_checked :
    bittt_node_rmmppppppStage0.area.checkSlice .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 bittt_node_rmmppppppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Area3_checked :
    bittt_node_rmmppppppStage0.area.checkSlice .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 bittt_node_rmmppppppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Area4_checked :
    bittt_node_rmmppppppStage0.area.checkSlice .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 bittt_node_rmmppppppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Area5_checked :
    bittt_node_rmmppppppStage0.area.checkSlice .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 bittt_node_rmmppppppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Area6_checked :
    bittt_node_rmmppppppStage0.area.checkSlice .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 bittt_node_rmmppppppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Area7_checked :
    bittt_node_rmmppppppStage0.area.checkSlice .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 bittt_node_rmmppppppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Area8_checked :
    bittt_node_rmmppppppStage0.area.checkSlice .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 bittt_node_rmmppppppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Area9_checked :
    bittt_node_rmmppppppStage0.area.checkSlice .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 bittt_node_rmmppppppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Area10_checked :
    bittt_node_rmmppppppStage0.area.checkSlice .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 bittt_node_rmmppppppStage0Records (120,3) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Area_checked :
    bittt_node_rmmppppppStage0.area.check .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 3)] bittt_node_rmmppppppStage0Records_eq (by decide +kernel) bittt_node_rmmppppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppppStage0Area0_checked, bittt_node_rmmppppppStage0Area1_checked, bittt_node_rmmppppppStage0Area2_checked, bittt_node_rmmppppppStage0Area3_checked, bittt_node_rmmppppppStage0Area4_checked, bittt_node_rmmppppppStage0Area5_checked, bittt_node_rmmppppppStage0Area6_checked, bittt_node_rmmppppppStage0Area7_checked, bittt_node_rmmppppppStage0Area8_checked, bittt_node_rmmppppppStage0Area9_checked, bittt_node_rmmppppppStage0Area10_checked]

theorem bittt_node_rmmppppppStage0Factors0_checked :
    (listSlice bittt_node_rmmppppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 bittt_node_rmmppppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Factors1_checked :
    (listSlice bittt_node_rmmppppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 bittt_node_rmmppppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Factors2_checked :
    (listSlice bittt_node_rmmppppppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 bittt_node_rmmppppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Factors3_checked :
    (listSlice bittt_node_rmmppppppStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 bittt_node_rmmppppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Factors_checked : bittt_node_rmmppppppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 bittt_node_rmmppppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppppStage0Factors0_checked, bittt_node_rmmppppppStage0Factors1_checked, bittt_node_rmmppppppStage0Factors2_checked, bittt_node_rmmppppppStage0Factors3_checked]

def bittt_node_rmmppppppStage0CutData1 : List Cut := (bittt_node_rmmppppppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppppStage0CutBox1 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppppStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0CutData1 = some bittt_node_rmmppppppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppppStage0CutData2 : List Cut := (bittt_node_rmmppppppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppppStage0CutBox2 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (11027) 12500)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppppStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage0CutBox1 bittt_node_rmmppppppStage0CutData2 = some bittt_node_rmmppppppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppppStage0CutData3 : List Cut := (bittt_node_rmmppppppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppppStage0CutBox3 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (2309) 15625), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppppStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage0CutBox2 bittt_node_rmmppppppStage0CutData3 = some bittt_node_rmmppppppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppppStage0CutData4 : List Cut := (bittt_node_rmmppppppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppppStage0CutBox4 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (2309) 15625), (mkRat (768899) 1000000)), ((mkRat (73961) 250000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (13016) 15625)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (30049) 62500), (mkRat (54779) 62500)), ((mkRat (313381) 1000000), (mkRat (218787) 250000))]
theorem bittt_node_rmmppppppStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage0CutBox3 bittt_node_rmmppppppStage0CutData4 = some bittt_node_rmmppppppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppppStage0CutData5 : List Cut := (bittt_node_rmmppppppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppppStage0CutBox5 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (2309) 15625), (mkRat (768899) 1000000)), ((mkRat (73961) 250000), (mkRat (907) 1000)), ((mkRat (3143) 15625), (mkRat (13016) 15625)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (827861) 1000000))]
theorem bittt_node_rmmppppppStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage0CutBox4 bittt_node_rmmppppppStage0CutData5 = some bittt_node_rmmppppppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppppStage0CutData6 : List Cut := (bittt_node_rmmppppppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppppStage0CutBox6 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (73961) 250000), (mkRat (907) 1000)), ((mkRat (3143) 15625), (mkRat (164507) 200000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (114227) 250000), (mkRat (827861) 1000000))]
theorem bittt_node_rmmppppppStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage0CutBox5 bittt_node_rmmppppppStage0CutData6 = some bittt_node_rmmppppppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppppStage0CutData7 : List Cut := (bittt_node_rmmppppppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppppStage0CutBox7 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (929921) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (73961) 250000), (mkRat (907) 1000)), ((mkRat (3143) 15625), (mkRat (164507) 200000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (114227) 250000), (mkRat (827861) 1000000))]
theorem bittt_node_rmmppppppStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage0CutBox6 bittt_node_rmmppppppStage0CutData7 = some bittt_node_rmmppppppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppppStage0CutData8 : List Cut := (bittt_node_rmmppppppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppppStage0CutBox8 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (929921) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (73961) 250000), (mkRat (438111) 500000)), ((mkRat (3143) 15625), (mkRat (396231) 500000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (259187) 500000), (mkRat (847899) 1000000)), ((mkRat (114227) 250000), (mkRat (409667) 500000))]
theorem bittt_node_rmmppppppStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage0CutBox7 bittt_node_rmmppppppStage0CutData8 = some bittt_node_rmmppppppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppppStage0CutData9 : List Cut := (bittt_node_rmmppppppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppppStage0CutBox9 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (929921) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (341423) 1000000), (mkRat (839937) 1000000)), ((mkRat (1537) 6250), (mkRat (732379) 1000000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (259187) 500000), (mkRat (847899) 1000000)), ((mkRat (462521) 1000000), (mkRat (409667) 500000))]
theorem bittt_node_rmmppppppStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage0CutBox8 bittt_node_rmmppppppStage0CutData9 = some bittt_node_rmmppppppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppppStage0CutData10 : List Cut := (bittt_node_rmmppppppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppppStage0CutBox10 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (341423) 1000000), (mkRat (839937) 1000000)), ((mkRat (1537) 6250), (mkRat (732379) 1000000)), ((mkRat (795239) 1000000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (875057) 1000000)), ((mkRat (46401) 62500), 1), ((mkRat (259187) 500000), (mkRat (847899) 1000000)), ((mkRat (462521) 1000000), (mkRat (409667) 500000))]
theorem bittt_node_rmmppppppStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage0CutBox9 bittt_node_rmmppppppStage0CutData10 = some bittt_node_rmmppppppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppppStage0CutData11 : List Cut := (bittt_node_rmmppppppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppppStage0CutBox11 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (341423) 1000000), (mkRat (839937) 1000000)), ((mkRat (1537) 6250), (mkRat (732379) 1000000)), ((mkRat (795239) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (46401) 62500), 1), ((mkRat (527069) 1000000), (mkRat (847899) 1000000)), ((mkRat (462521) 1000000), (mkRat (817331) 1000000))]
theorem bittt_node_rmmppppppStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage0CutBox10 bittt_node_rmmppppppStage0CutData11 = some bittt_node_rmmppppppStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppppStage0CutData12 : List Cut := (bittt_node_rmmppppppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppppStage0CutBox12 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (361267) 1000000), (mkRat (839937) 1000000)), ((mkRat (133231) 500000), (mkRat (711793) 1000000)), ((mkRat (795239) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (46401) 62500), 1), ((mkRat (527069) 1000000), (mkRat (42317) 50000)), ((mkRat (29311) 62500), (mkRat (817331) 1000000))]
theorem bittt_node_rmmppppppStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage0CutBox11 bittt_node_rmmppppppStage0CutData12 = some bittt_node_rmmppppppStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppppppStage0CutData13 : List Cut := (bittt_node_rmmppppppStage0.coordinate.updates.drop 60).take 4
def bittt_node_rmmppppppStage0CutBox13 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (361267) 1000000), (mkRat (166939) 200000)), ((mkRat (133231) 500000), (mkRat (711793) 1000000)), ((mkRat (799553) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (42317) 50000)), ((mkRat (29311) 62500), (mkRat (817331) 1000000))]
theorem bittt_node_rmmppppppStage0Cut13_checked : fastRefineBox (bittt_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage0CutBox12 bittt_node_rmmppppppStage0CutData13 = some bittt_node_rmmppppppStage0CutBox13 := by
  decide +kernel

theorem bittt_node_rmmppppppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0.coordinate.updates = some bittt_node_rmmppppppStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppppStage0CutData1 ++ (bittt_node_rmmppppppStage0CutData2 ++ (bittt_node_rmmppppppStage0CutData3 ++ (bittt_node_rmmppppppStage0CutData4 ++ (bittt_node_rmmppppppStage0CutData5 ++ (bittt_node_rmmppppppStage0CutData6 ++ (bittt_node_rmmppppppStage0CutData7 ++ (bittt_node_rmmppppppStage0CutData8 ++ (bittt_node_rmmppppppStage0CutData9 ++ (bittt_node_rmmppppppStage0CutData10 ++ (bittt_node_rmmppppppStage0CutData11 ++ (bittt_node_rmmppppppStage0CutData12 ++ (bittt_node_rmmppppppStage0CutData13))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppppStage0CutBox13 = bittt_node_rmmppppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage0Input updates = some bittt_node_rmmppppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppppStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppppStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppppppStage0Cut12_checked (bittt_node_rmmppppppStage0Cut13_checked))))))))))))))

theorem bittt_node_rmmppppppStage0Coordinate_checked :
    bittt_node_rmmppppppStage0.coordinate.check .bittt bittt_node_rmmppppppStage0Input bittt_node_rmmppppppStage0Facts5 bittt_node_rmmppppppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppppStage0Factors_checked bittt_node_rmmppppppStage0Cuts_checked

theorem bittt_node_rmmppppppStage0_checked : bittt_node_rmmppppppStage0.check .bittt bittt_node_rmmppppppStage0Input (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppppStage0Signs_checked bittt_node_rmmppppppStage0Area_checked (bittt_node_rmmppppppStage0Records_eq ▸ bittt_node_rmmppppppStage0Coordinate_checked)

def bittt_node_rmmppppppStage1Input : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (361267) 1000000), (mkRat (166939) 200000)), ((mkRat (133231) 500000), (mkRat (711793) 1000000)), ((mkRat (799553) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (42317) 50000)), ((mkRat (29311) 62500), (mkRat (817331) 1000000))]

def bittt_node_rmmppppppStage1Facts0 : List SFact := (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmppppppStage1SignData1 : List SignStep := (bittt_node_rmmppppppStage1.signs.drop 0).take 8
def bittt_node_rmmppppppStage1Facts1 : List SFact := bittt_node_rmmppppppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppStage1Facts0
theorem bittt_node_rmmppppppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts0 bittt_node_rmmppppppStage1SignData1 = some bittt_node_rmmppppppStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppppStage1SignData2 : List SignStep := (bittt_node_rmmppppppStage1.signs.drop 8).take 8
def bittt_node_rmmppppppStage1Facts2 : List SFact := bittt_node_rmmppppppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppStage1Facts1
theorem bittt_node_rmmppppppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts1 bittt_node_rmmppppppStage1SignData2 = some bittt_node_rmmppppppStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppppStage1SignData3 : List SignStep := (bittt_node_rmmppppppStage1.signs.drop 16).take 8
def bittt_node_rmmppppppStage1Facts3 : List SFact := bittt_node_rmmppppppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppStage1Facts2
theorem bittt_node_rmmppppppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts2 bittt_node_rmmppppppStage1SignData3 = some bittt_node_rmmppppppStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppppStage1SignData4 : List SignStep := (bittt_node_rmmppppppStage1.signs.drop 24).take 8
def bittt_node_rmmppppppStage1Facts4 : List SFact := bittt_node_rmmppppppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppStage1Facts3
theorem bittt_node_rmmppppppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts3 bittt_node_rmmppppppStage1SignData4 = some bittt_node_rmmppppppStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppppStage1SignData5 : List SignStep := (bittt_node_rmmppppppStage1.signs.drop 32).take 8
def bittt_node_rmmppppppStage1Facts5 : List SFact := bittt_node_rmmppppppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppStage1Facts4
theorem bittt_node_rmmppppppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts4 bittt_node_rmmppppppStage1SignData5 = some bittt_node_rmmppppppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts0 bittt_node_rmmppppppStage1.signs = some bittt_node_rmmppppppStage1Facts5 := by
  let chunks := bittt_node_rmmppppppStage1SignData1 ++ (bittt_node_rmmppppppStage1SignData2 ++ (bittt_node_rmmppppppStage1SignData3 ++ (bittt_node_rmmppppppStage1SignData4 ++ (bittt_node_rmmppppppStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts0 steps = some bittt_node_rmmppppppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppppStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppppStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppppStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppppStage1Signs4_checked (bittt_node_rmmppppppStage1Signs5_checked)))))

theorem bittt_node_rmmppppppStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Seeds_checked : bittt_node_rmmppppppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppppStage1Seeds0_checked, bittt_node_rmmppppppStage1Seeds1_checked, bittt_node_rmmppppppStage1Seeds2_checked, bittt_node_rmmppppppStage1Seeds3_checked, bittt_node_rmmppppppStage1Seeds4_checked]

def bittt_node_rmmppppppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (693303) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (112656214819) 125000000000))⟩,
    ⟨35, true, ((mkRat (204236428929) 500000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (2319233761) 5000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (49721) 125000))⟩,
    ⟨24, false, ((mkRat (464631) 500000))⟩,
    ⟨34, false, ((mkRat (121512221) 125000000))⟩,
    ⟨37, false, ((mkRat (95501662947) 125000000000))⟩,
    ⟨47, false, ((mkRat (86413537) 100000000))⟩,
    ⟨48, false, ((mkRat (665865311) 1000000000))⟩,
    ⟨345, false, ((mkRat (37385495437) 62500000000))⟩,
    ⟨347, false, ((mkRat (536400207) 1000000000))⟩,
    ⟨357, false, ((mkRat (674778069) 1000000000))⟩,
    ⟨457, false, ((mkRat (241587969) 500000000))⟩,
    ⟨459, false, ((mkRat (37147) 125000))⟩,
    ⟨234, true, ((mkRat (71833) 500000))⟩,
    ⟨36, true, ((mkRat (50907) 250000))⟩,
    ⟨134, true, ((mkRat (242777) 1000000))⟩,
    ⟨345, true, ((mkRat (321009) 1000000))⟩,
    ⟨49, true, ((mkRat (236677) 1000000))⟩,
    ⟨459, true, ((mkRat (26007) 250000))⟩,
    ⟨379, true, ((mkRat (23283) 200000))⟩,
    ⟨135, true, ((mkRat (113881) 1000000))⟩,
    ⟨46, true, ((mkRat (138531) 500000))⟩,
    ⟨167, true, ((mkRat (248901) 1000000))⟩,
    ⟨567, true, ((mkRat (156843) 1000000))⟩,
    ⟨79, true, ((mkRat (6929) 31250))⟩,
    ⟨37, true, ((mkRat (97407) 250000))⟩,
    ⟨47, true, ((mkRat (110281) 200000))⟩,
    ⟨347, true, ((mkRat (60483) 200000))⟩,
    ⟨357, true, ((mkRat (342843) 1000000))⟩,
    ⟨457, true, ((mkRat (72507) 250000))⟩,
    ⟨459, true, ((mkRat (54681) 500000))⟩,
    ⟨567, true, ((mkRat (86469) 500000))⟩,
    ⟨367, true, ((mkRat (100623) 1000000))⟩,
    ⟨456, true, ((mkRat (173267) 1000000))⟩,
    ⟨379, true, ((mkRat (119529) 1000000))⟩,
    ⟨49, true, ((mkRat (125929) 500000))⟩,
    ⟨379, true, ((mkRat (31049) 250000))⟩,
    ⟨47, true, ((mkRat (283293) 500000))⟩,
    ⟨345, true, ((mkRat (359267) 1000000))⟩,
    ⟨347, true, ((mkRat (77549) 250000))⟩,
    ⟨357, true, ((mkRat (366561) 1000000))⟩,
    ⟨457, true, ((mkRat (147681) 500000))⟩,
    ⟨367, true, ((mkRat (52609) 500000))⟩,
    ⟨49, true, ((mkRat (25449) 100000))⟩,
    ⟨459, true, ((mkRat (56749) 500000))⟩,
    ⟨379, true, ((mkRat (130259) 1000000))⟩,
    ⟨167, true, ((mkRat (31551) 125000))⟩,
    ⟨79, true, ((mkRat (5597) 25000))⟩,
    ⟨47, true, ((mkRat (57137) 100000))⟩,
    ⟨347, true, ((mkRat (316259) 1000000))⟩,
    ⟨357, true, ((mkRat (92789) 250000))⟩,
    ⟨457, true, ((mkRat (149749) 500000))⟩,
    ⟨567, true, ((mkRat (173757) 1000000))⟩,
    ⟨456, true, ((mkRat (5639) 31250))⟩,
    ⟨367, true, ((mkRat (171) 1600))⟩,
    ⟨49, true, ((mkRat (255319) 1000000))⟩,
    ⟨459, true, ((mkRat (22843) 200000))⟩,
    ⟨379, true, ((mkRat (132311) 1000000))⟩,
    ⟨47, true, ((mkRat (572199) 1000000))⟩,
    ⟨345, true, ((mkRat (22903) 62500))⟩,
    ⟨347, true, ((mkRat (318311) 1000000))⟩,
    ⟨357, true, ((mkRat (5838) 15625))⟩,
    ⟨457, true, ((mkRat (60043) 200000))⟩,
    ⟨367, true, ((mkRat (107579) 1000000))⟩,
    ⟨49, true, ((mkRat (255463) 1000000))⟩,
    ⟨459, true, ((mkRat (1806) 15625))⟩,
    ⟨379, true, ((mkRat (66591) 500000))⟩,
    ⟨167, true, ((mkRat (126543) 500000))⟩,
    ⟨79, true, ((mkRat (44867) 200000))⟩,
    ⟨47, true, ((mkRat (286399) 500000))⟩,
    ⟨347, true, ((mkRat (159591) 500000))⟩,
    ⟨357, true, ((mkRat (5849) 15625))⟩,
    ⟨457, true, ((mkRat (18849) 62500))⟩,
    ⟨567, true, ((mkRat (43479) 250000))⟩,
    ⟨456, true, ((mkRat (90939) 500000))⟩,
    ⟨367, true, ((mkRat (6739) 62500))⟩,
    ⟨49, true, ((mkRat (255567) 1000000))⟩,
    ⟨459, true, ((mkRat (57911) 500000))⟩,
    ⟨379, true, ((mkRat (26697) 200000))⟩,
    ⟨47, true, ((mkRat (286451) 500000))⟩,
    ⟨345, true, ((mkRat (183939) 500000))⟩,
    ⟨347, true, ((mkRat (63897) 200000))⟩,
    ⟨357, true, ((mkRat (18737) 50000))⟩,
    ⟨457, true, ((mkRat (150911) 500000))⟩,
    ⟨367, true, ((mkRat (53967) 500000))⟩,
    ⟨49, true, ((mkRat (51117) 200000))⟩,
    ⟨459, true, ((mkRat (116111) 1000000))⟩,
    ⟨379, true, ((mkRat (133621) 1000000))⟩,
    ⟨167, true, ((mkRat (253187) 1000000))⟩,
    ⟨79, true, ((mkRat (224403) 1000000))⟩,
    ⟨47, true, ((mkRat (143247) 250000))⟩,
    ⟨347, true, ((mkRat (319621) 1000000))⟩,
    ⟨357, true, ((mkRat (7497) 20000))⟩,
    ⟨457, true, ((mkRat (302111) 1000000))⟩,
    ⟨567, true, ((mkRat (8697) 50000))⟩,
    ⟨456, true, ((mkRat (11387) 62500))⟩,
    ⟨367, true, ((mkRat (26993) 250000))⟩,
    ⟨49, true, ((mkRat (639) 2500))⟩,
    ⟨459, true, ((mkRat (116161) 1000000))⟩,
    ⟨379, true, ((mkRat (133669) 1000000))⟩,
    ⟨47, true, ((mkRat (573003) 1000000))⟩,
    ⟨345, true, ((mkRat (5753) 15625))⟩,
    ⟨347, true, ((mkRat (319669) 1000000))⟩,
    ⟨357, true, ((mkRat (5858) 15625))⟩,
    ⟨457, true, ((mkRat (302161) 1000000))⟩,
    ⟨367, true, ((mkRat (107989) 1000000))⟩,
    ⟨49, true, ((mkRat (255603) 1000000))⟩,
    ⟨459, true, ((mkRat (1816) 15625))⟩,
    ⟨379, true, ((mkRat (13369) 100000))⟩,
    ⟨167, true, ((mkRat (253203) 1000000))⟩,
    ⟨79, true, ((mkRat (112207) 500000))⟩,
    ⟨47, true, ((mkRat (573017) 1000000))⟩,
    ⟨347, true, ((mkRat (31969) 100000))⟩,
    ⟨357, true, ((mkRat (374929) 1000000))⟩,
    ⟨457, true, ((mkRat (18889) 62500))⟩,
    ⟨567, true, ((mkRat (173943) 1000000))⟩,
    ⟨456, true, ((mkRat (182261) 1000000))⟩,
    ⟨367, true, ((mkRat (21599) 200000))⟩,
    ⟨49, true, ((mkRat (51121) 200000))⟩,
    ⟨459, true, ((mkRat (23247) 200000))⟩,
    ⟨379, true, ((mkRat (133697) 1000000))⟩,
    ⟨345, true, ((mkRat (368261) 1000000))⟩,
    ⟨347, true, ((mkRat (319697) 1000000))⟩,
    ⟨357, true, ((mkRat (187469) 500000))⟩,
    ⟨457, true, ((mkRat (60447) 200000))⟩,
    ⟨367, true, ((mkRat (53999) 500000))⟩,
    ⟨459, true, ((mkRat (116249) 1000000))⟩,
    ⟨379, true, ((mkRat (1337) 10000))⟩,
    ⟨167, true, ((mkRat (126603) 500000))⟩,
    ⟨347, true, ((mkRat (3197) 10000))⟩,
    ⟨357, true, ((mkRat (374941) 1000000))⟩,
    ⟨457, true, ((mkRat (302249) 1000000))⟩,
    ⟨567, true, ((mkRat (21743) 125000))⟩,
    ⟨456, true, ((mkRat (45569) 250000))⟩,
    ⟨367, true, ((mkRat (107999) 1000000))⟩,
    ⟨459, true, ((mkRat (116251) 1000000))⟩,
    ⟨379, true, ((mkRat (66851) 500000))⟩,
    ⟨37, true, ((mkRat (404627) 1000000))⟩,
    ⟨345, true, ((mkRat (92069) 250000))⟩,
    ⟨347, true, ((mkRat (159851) 500000))⟩,
    ⟨457, true, ((mkRat (302251) 1000000))⟩,
    ⟨459, true, ((mkRat (58127) 500000))⟩,
    ⟨79, true, ((mkRat (7013) 31250))⟩,
    ⟨47, true, ((mkRat (573021) 1000000))⟩,
    ⟨457, true, ((mkRat (151127) 500000))⟩,
    ⟨456, true, ((mkRat (182279) 1000000))⟩,
    ⟨49, true, ((mkRat (127803) 500000))⟩,
    ⟨459, true, ((mkRat (23251) 200000))⟩,
    ⟨39, true, ((mkRat (100191) 200000))⟩,
    ⟨47, true, ((mkRat (286511) 500000))⟩,
    ⟨345, true, ((mkRat (368279) 1000000))⟩,
    ⟨457, true, ((mkRat (60451) 200000))⟩,
    ⟨456, true, ((mkRat (4557) 25000))⟩,
    ⟨345, true, ((mkRat (9207) 25000))⟩,
    ⟨459, true, ((mkRat (3633) 31250))⟩,
    ⟨46, true, ((mkRat (4666) 15625))⟩,
    ⟨457, true, ((mkRat (18891) 62500))⟩]
theorem bittt_node_rmmppppppStage1Records_eq : bittt_node_rmmppppppStage1Records = bittt_node_rmmppppppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppppStage1Area0_checked :
    bittt_node_rmmppppppStage1.area.checkSlice .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Area1_checked :
    bittt_node_rmmppppppStage1.area.checkSlice .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Area2_checked :
    bittt_node_rmmppppppStage1.area.checkSlice .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Area3_checked :
    bittt_node_rmmppppppStage1.area.checkSlice .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Area4_checked :
    bittt_node_rmmppppppStage1.area.checkSlice .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Area5_checked :
    bittt_node_rmmppppppStage1.area.checkSlice .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Area6_checked :
    bittt_node_rmmppppppStage1.area.checkSlice .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Area7_checked :
    bittt_node_rmmppppppStage1.area.checkSlice .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Area8_checked :
    bittt_node_rmmppppppStage1.area.checkSlice .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Area9_checked :
    bittt_node_rmmppppppStage1.area.checkSlice .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Area10_checked :
    bittt_node_rmmppppppStage1.area.checkSlice .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Area11_checked :
    bittt_node_rmmppppppStage1.area.checkSlice .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Area12_checked :
    bittt_node_rmmppppppStage1.area.checkSlice .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records (144,1) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Area_checked :
    bittt_node_rmmppppppStage1.area.check .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 1)] bittt_node_rmmppppppStage1Records_eq (by decide +kernel) bittt_node_rmmppppppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppppStage1Area0_checked, bittt_node_rmmppppppStage1Area1_checked, bittt_node_rmmppppppStage1Area2_checked, bittt_node_rmmppppppStage1Area3_checked, bittt_node_rmmppppppStage1Area4_checked, bittt_node_rmmppppppStage1Area5_checked, bittt_node_rmmppppppStage1Area6_checked, bittt_node_rmmppppppStage1Area7_checked, bittt_node_rmmppppppStage1Area8_checked, bittt_node_rmmppppppStage1Area9_checked, bittt_node_rmmppppppStage1Area10_checked, bittt_node_rmmppppppStage1Area11_checked, bittt_node_rmmppppppStage1Area12_checked]

theorem bittt_node_rmmppppppStage1Factors0_checked :
    (listSlice bittt_node_rmmppppppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Factors1_checked :
    (listSlice bittt_node_rmmppppppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Factors2_checked :
    (listSlice bittt_node_rmmppppppStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Factors3_checked :
    (listSlice bittt_node_rmmppppppStage1.coordinate.factors (24,1)).all (CoordinateFactor.check .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Factors_checked : bittt_node_rmmppppppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppppStage1Factors0_checked, bittt_node_rmmppppppStage1Factors1_checked, bittt_node_rmmppppppStage1Factors2_checked, bittt_node_rmmppppppStage1Factors3_checked]

def bittt_node_rmmppppppStage1CutData1 : List Cut := (bittt_node_rmmppppppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppppStage1CutBox1 : Box := [((mkRat (701413) 1000000), 1), ((mkRat (74921) 200000), (mkRat (927421) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (361267) 1000000), (mkRat (166939) 200000)), ((mkRat (133231) 500000), (mkRat (711793) 1000000)), ((mkRat (799553) 1000000), 1), ((mkRat (543493) 1000000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (42317) 50000)), ((mkRat (29311) 62500), (mkRat (817331) 1000000))]
theorem bittt_node_rmmppppppStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1CutData1 = some bittt_node_rmmppppppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppppStage1CutData2 : List Cut := (bittt_node_rmmppppppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppppStage1CutBox2 : Box := [((mkRat (701413) 1000000), 1), ((mkRat (74921) 200000), (mkRat (927421) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (191549) 250000)), ((mkRat (361267) 1000000), (mkRat (166939) 200000)), ((mkRat (133231) 500000), (mkRat (711793) 1000000)), ((mkRat (799553) 1000000), 1), ((mkRat (543493) 1000000), (mkRat (210989) 250000)), ((mkRat (589027) 1000000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (528693) 1000000), (mkRat (102533) 125000)), ((mkRat (29311) 62500), (mkRat (817331) 1000000))]
theorem bittt_node_rmmppppppStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage1CutBox1 bittt_node_rmmppppppStage1CutData2 = some bittt_node_rmmppppppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppppStage1CutData3 : List Cut := (bittt_node_rmmppppppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppppStage1CutBox3 : Box := [((mkRat (701413) 1000000), 1), ((mkRat (74921) 200000), (mkRat (927421) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (93) 1000), (mkRat (211769) 1000000)), ((mkRat (467609) 1000000), (mkRat (191549) 250000)), ((mkRat (361267) 1000000), (mkRat (166939) 200000)), ((mkRat (268613) 1000000), (mkRat (127601) 200000)), ((mkRat (799553) 1000000), 1), ((mkRat (543493) 1000000), (mkRat (210989) 250000)), ((mkRat (589027) 1000000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (528693) 1000000), (mkRat (102533) 125000)), ((mkRat (29311) 62500), (mkRat (816973) 1000000))]
theorem bittt_node_rmmppppppStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage1CutBox2 bittt_node_rmmppppppStage1CutData3 = some bittt_node_rmmppppppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppppStage1CutData4 : List Cut := (bittt_node_rmmppppppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppppStage1CutBox4 : Box := [((mkRat (701413) 1000000), 1), ((mkRat (74921) 200000), (mkRat (927421) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (93) 1000), (mkRat (211769) 1000000)), ((mkRat (467609) 1000000), (mkRat (729129) 1000000)), ((mkRat (373567) 1000000), (mkRat (166939) 200000)), ((mkRat (268613) 1000000), (mkRat (592571) 1000000)), ((mkRat (799553) 1000000), 1), ((mkRat (543493) 1000000), (mkRat (210989) 250000)), ((mkRat (589027) 1000000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (528693) 1000000), (mkRat (102533) 125000)), ((mkRat (276933) 500000), (mkRat (816973) 1000000))]
theorem bittt_node_rmmppppppStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage1CutBox3 bittt_node_rmmppppppStage1CutData4 = some bittt_node_rmmppppppStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppppStage1CutData5 : List Cut := (bittt_node_rmmppppppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppppStage1CutBox5 : Box := [((mkRat (701413) 1000000), 1), ((mkRat (74921) 200000), (mkRat (927421) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (397721) 1000000)), ((mkRat (93) 1000), (mkRat (211769) 1000000)), ((mkRat (467609) 1000000), (mkRat (172527) 250000)), ((mkRat (373567) 1000000), (mkRat (830041) 1000000)), ((mkRat (268613) 1000000), (mkRat (592571) 1000000)), ((mkRat (79961) 100000), 1), ((mkRat (543493) 1000000), (mkRat (210989) 250000)), ((mkRat (589027) 1000000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (528693) 1000000), (mkRat (102533) 125000)), ((mkRat (606597) 1000000), (mkRat (816973) 1000000))]
theorem bittt_node_rmmppppppStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage1CutBox4 bittt_node_rmmppppppStage1CutData5 = some bittt_node_rmmppppppStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppppStage1CutData6 : List Cut := (bittt_node_rmmppppppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppppStage1CutBox6 : Box := [((mkRat (87687) 125000), 1), ((mkRat (74921) 200000), (mkRat (185479) 200000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (397721) 1000000)), ((mkRat (93) 1000), (mkRat (211769) 1000000)), ((mkRat (467609) 1000000), (mkRat (172527) 250000)), ((mkRat (373567) 1000000), (mkRat (830041) 1000000)), ((mkRat (268613) 1000000), (mkRat (592571) 1000000)), ((mkRat (79961) 100000), 1), ((mkRat (543493) 1000000), (mkRat (210989) 250000)), ((mkRat (589027) 1000000), (mkRat (437473) 500000)), ((mkRat (374941) 500000), 1), ((mkRat (528693) 1000000), (mkRat (102533) 125000)), ((mkRat (606597) 1000000), (mkRat (816973) 1000000))]
theorem bittt_node_rmmppppppStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage1CutBox5 bittt_node_rmmppppppStage1CutData6 = some bittt_node_rmmppppppStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppppStage1CutData7 : List Cut := (bittt_node_rmmppppppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppppStage1CutBox7 : Box := [((mkRat (87687) 125000), 1), ((mkRat (74921) 200000), (mkRat (185479) 200000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (397721) 1000000)), ((mkRat (93) 1000), (mkRat (211769) 1000000)), ((mkRat (467609) 1000000), (mkRat (172527) 250000)), ((mkRat (373567) 1000000), (mkRat (830041) 1000000)), ((mkRat (268613) 1000000), (mkRat (592571) 1000000)), ((mkRat (79961) 100000), 1), ((mkRat (135923) 250000), (mkRat (421973) 500000)), ((mkRat (117819) 200000), (mkRat (437473) 500000)), ((mkRat (378853) 500000), 1), ((mkRat (528693) 1000000), (mkRat (820213) 1000000)), ((mkRat (606597) 1000000), (mkRat (816973) 1000000))]
theorem bittt_node_rmmppppppStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage1CutBox6 bittt_node_rmmppppppStage1CutData7 = some bittt_node_rmmppppppStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppppppStage1CutData8 : List Cut := (bittt_node_rmmppppppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppppStage1CutBox8 : Box := [((mkRat (87687) 125000), 1), ((mkRat (74921) 200000), (mkRat (185479) 200000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (397721) 1000000)), ((mkRat (93) 1000), (mkRat (181471) 1000000)), ((mkRat (29229) 62500), (mkRat (172527) 250000)), ((mkRat (373567) 1000000), (mkRat (830041) 1000000)), ((mkRat (135823) 500000), (mkRat (592571) 1000000)), ((mkRat (79961) 100000), 1), ((mkRat (135923) 250000), (mkRat (421973) 500000)), ((mkRat (117819) 200000), (mkRat (437473) 500000)), ((mkRat (378853) 500000), 1), ((mkRat (105807) 200000), (mkRat (820213) 1000000)), ((mkRat (606597) 1000000), (mkRat (163379) 200000))]
theorem bittt_node_rmmppppppStage1Cut8_checked : fastRefineBox (bittt_node_rmmppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage1CutBox7 bittt_node_rmmppppppStage1CutData8 = some bittt_node_rmmppppppStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppppppStage1CutData9 : List Cut := (bittt_node_rmmppppppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppppStage1CutBox9 : Box := [((mkRat (87687) 125000), 1), ((mkRat (74921) 200000), (mkRat (185479) 200000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (93) 1000), (mkRat (181471) 1000000)), ((mkRat (29229) 62500), (mkRat (172527) 250000)), ((mkRat (374413) 1000000), (mkRat (829057) 1000000)), ((mkRat (135823) 500000), (mkRat (592387) 1000000)), ((mkRat (79961) 100000), 1), ((mkRat (135923) 250000), (mkRat (421973) 500000)), ((mkRat (117819) 200000), (mkRat (437473) 500000)), ((mkRat (378853) 500000), 1), ((mkRat (105807) 200000), (mkRat (820213) 1000000)), ((mkRat (606749) 1000000), (mkRat (163379) 200000))]
theorem bittt_node_rmmppppppStage1Cut9_checked : fastRefineBox (bittt_node_rmmppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage1CutBox8 bittt_node_rmmppppppStage1CutData9 = some bittt_node_rmmppppppStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppppppStage1CutData10 : List Cut := (bittt_node_rmmppppppStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppppStage1CutBox10 : Box := [((mkRat (701731) 1000000), 1), ((mkRat (74921) 200000), (mkRat (463671) 500000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (93) 1000), (mkRat (181471) 1000000)), ((mkRat (29229) 62500), (mkRat (344993) 500000)), ((mkRat (374413) 1000000), (mkRat (829057) 1000000)), ((mkRat (135823) 500000), (mkRat (592387) 1000000)), ((mkRat (799733) 1000000), 1), ((mkRat (135923) 250000), (mkRat (421973) 500000)), ((mkRat (117819) 200000), (mkRat (437473) 500000)), ((mkRat (378951) 500000), 1), ((mkRat (105807) 200000), (mkRat (820213) 1000000)), ((mkRat (606749) 1000000), (mkRat (163379) 200000))]
theorem bittt_node_rmmppppppStage1Cut10_checked : fastRefineBox (bittt_node_rmmppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage1CutBox9 bittt_node_rmmppppppStage1CutData10 = some bittt_node_rmmppppppStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppppppStage1CutData11 : List Cut := (bittt_node_rmmppppppStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppppStage1CutBox11 : Box := [((mkRat (701731) 1000000), 1), ((mkRat (74921) 200000), (mkRat (463671) 500000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (93) 1000), (mkRat (181331) 1000000)), ((mkRat (23391) 50000), (mkRat (344993) 500000)), ((mkRat (374413) 1000000), (mkRat (829057) 1000000)), ((mkRat (54411) 200000), (mkRat (592387) 1000000)), ((mkRat (799733) 1000000), 1), ((mkRat (135923) 250000), (mkRat (421973) 500000)), ((mkRat (117819) 200000), (mkRat (437473) 500000)), ((mkRat (378951) 500000), 1), ((mkRat (264549) 500000), (mkRat (820213) 1000000)), ((mkRat (606749) 1000000), (mkRat (408441) 500000))]
theorem bittt_node_rmmppppppStage1Cut11_checked : fastRefineBox (bittt_node_rmmppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage1CutBox10 bittt_node_rmmppppppStage1CutData11 = some bittt_node_rmmppppppStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppppppStage1CutData12 : List Cut := (bittt_node_rmmppppppStage1.coordinate.updates.drop 55).take 4
def bittt_node_rmmppppppStage1CutBox12 : Box := [((mkRat (701731) 1000000), 1), ((mkRat (74921) 200000), (mkRat (463671) 500000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (93) 1000), (mkRat (181331) 1000000)), ((mkRat (23391) 50000), (mkRat (344993) 500000)), ((mkRat (374527) 1000000), (mkRat (207231) 250000)), ((mkRat (54411) 200000), (mkRat (296181) 500000)), ((mkRat (799733) 1000000), 1), ((mkRat (135923) 250000), (mkRat (421973) 500000)), ((mkRat (117819) 200000), (mkRat (437473) 500000)), ((mkRat (378951) 500000), 1), ((mkRat (264549) 500000), (mkRat (820213) 1000000)), ((mkRat (151709) 250000), (mkRat (408441) 500000))]
theorem bittt_node_rmmppppppStage1Cut12_checked : fastRefineBox (bittt_node_rmmppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage1CutBox11 bittt_node_rmmppppppStage1CutData12 = some bittt_node_rmmppppppStage1CutBox12 := by
  decide +kernel

theorem bittt_node_rmmppppppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1.coordinate.updates = some bittt_node_rmmppppppStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppppStage1CutData1 ++ (bittt_node_rmmppppppStage1CutData2 ++ (bittt_node_rmmppppppStage1CutData3 ++ (bittt_node_rmmppppppStage1CutData4 ++ (bittt_node_rmmppppppStage1CutData5 ++ (bittt_node_rmmppppppStage1CutData6 ++ (bittt_node_rmmppppppStage1CutData7 ++ (bittt_node_rmmppppppStage1CutData8 ++ (bittt_node_rmmppppppStage1CutData9 ++ (bittt_node_rmmppppppStage1CutData10 ++ (bittt_node_rmmppppppStage1CutData11 ++ (bittt_node_rmmppppppStage1CutData12)))))))))))
  have hUpdates : chunks = bittt_node_rmmppppppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppppStage1CutBox12 = bittt_node_rmmppppppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage1Input updates = some bittt_node_rmmppppppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppppStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppppStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppppStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppppStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppppppStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppppppStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppppppStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppppppStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppppppStage1Cut11_checked (bittt_node_rmmppppppStage1Cut12_checked)))))))))))))

theorem bittt_node_rmmppppppStage1Coordinate_checked :
    bittt_node_rmmppppppStage1.coordinate.check .bittt bittt_node_rmmppppppStage1Input bittt_node_rmmppppppStage1Facts5 bittt_node_rmmppppppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppppStage1Factors_checked bittt_node_rmmppppppStage1Cuts_checked

theorem bittt_node_rmmppppppStage1_checked : bittt_node_rmmppppppStage1.check .bittt bittt_node_rmmppppppStage1Input (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppppStage1Signs_checked bittt_node_rmmppppppStage1Area_checked (bittt_node_rmmppppppStage1Records_eq ▸ bittt_node_rmmppppppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
