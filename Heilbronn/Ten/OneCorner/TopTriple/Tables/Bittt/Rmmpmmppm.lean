module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpmmppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmpmmppmStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (1282439221) 45350000000)),
    .box (0, 3, 6) true ((mkRat (-20411628357) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (21499) 250000)),
    .box (0, 4, 9) false ((mkRat (-28595508309) 226750000000)),
    .box (3, 5, 8) false ((mkRat (3944581517983) 181400000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 4, ((2, 4, 5), true)⟩ 8 4 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 0, ((0, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 0, ((0, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (319054567623) 500000000000)),
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 3, 5, 7⟩ ((0, 6, 7), false),
    .plucker ⟨6, 0, 3, 5, 8⟩ ((0, 6, 8), false),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (211891) 500000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (118206629) 125000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (122903460143) 250000000000)))], #[⟨.relation (.fan (0, 1, 4) 5), [33, 14, 7], ⟨areaIndex (0, 1, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [37, 29, 11], ⟨areaIndex (0, 4, 9), false, ((mkRat (97093) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [5, 3, 7, 0, 33], ⟨areaIndex (0, 2, 5), true, ((mkRat (64477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [6, 3, 7, 1, 33], ⟨areaIndex (0, 3, 5), true, ((mkRat (72903) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 6, 17, 4, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 14, 44, 3, 6, 13, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 4 7 8), [8, 31, 28, 9, 10, 24, 38], ⟨areaIndex (5, 6, 7), true, ((mkRat (24003) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 42, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (157477) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [45, 43, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (30181) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [19, 6, 41], ⟨areaIndex (0, 3, 9), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [23, 49, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (340313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [33, 14, 7, 3, 47, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (137263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [33, 14, 7, 3, 48, 6], ⟨areaIndex (0, 3, 5), true, ((mkRat (305273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 4, 8, false⟩, [33, 14, 7, 3, 38, 39], ⟨areaIndex (4, 5, 8), false, ((mkRat (557857) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [13, 51, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (323263) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [45, 52, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (496557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 2, 6, 54, 32], ⟨areaIndex (0, 2, 4), true, ((mkRat (296859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [56, 3, 7, 54, 33], ⟨areaIndex (0, 2, 5), true, ((mkRat (14331) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [6, 3, 7, 55, 33], ⟨areaIndex (0, 3, 5), true, ((mkRat (30843) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [6, 31, 18, 9, 50, 24, 38], ⟨areaIndex (3, 5, 6), true, ((mkRat (164077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 57, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (32931) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [45, 58, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (249857) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [33, 14, 7, 3, 60, 56], ⟨areaIndex (0, 2, 5), true, ((mkRat (36177) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [33, 14, 7, 3, 61, 6], ⟨areaIndex (0, 3, 5), true, ((mkRat (7729) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 5, 6, true⟩, [36, 23, 12, 49, 9, 59, 31], ⟨areaIndex (5, 6, 9), true, ((mkRat (9999) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [13, 62, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (82677) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [45, 63, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (125111) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [24, 27, 64], ⟨areaIndex (4, 5, 9), true, ((mkRat (28599) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 2, 6, 65, 32], ⟨areaIndex (0, 2, 4), true, ((mkRat (303099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [68, 3, 7, 65, 33], ⟨areaIndex (0, 2, 5), true, ((mkRat (146473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [6, 3, 7, 66, 33], ⟨areaIndex (0, 3, 5), true, ((mkRat (309329) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 69, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (332473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [45, 70, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (500613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [33, 14, 7, 3, 71, 68], ⟨areaIndex (0, 2, 5), true, ((mkRat (146881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [33, 14, 7, 3, 72, 6], ⟨areaIndex (0, 3, 5), true, ((mkRat (38671) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [13, 73, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (332881) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [45, 74, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (125163) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 2, 6, 75, 32], ⟨areaIndex (0, 2, 4), true, ((mkRat (7623) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [77, 3, 7, 75, 33], ⟨areaIndex (0, 2, 5), true, ((mkRat (36849) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [6, 3, 7, 76, 33], ⟨areaIndex (0, 3, 5), true, ((mkRat (309377) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 78, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (83349) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [45, 79, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (500661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [33, 14, 7, 3, 80, 77], ⟨areaIndex (0, 2, 5), true, ((mkRat (29503) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [33, 14, 7, 3, 81, 6], ⟨areaIndex (0, 3, 5), true, ((mkRat (309379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [53, 31, 26, 24, 6, 83, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (402671) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [13, 82, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (66703) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [45, 83, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (500663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 2, 6, 85, 32], ⟨areaIndex (0, 2, 4), true, ((mkRat (305451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [87, 3, 7, 85, 33], ⟨areaIndex (0, 2, 5), true, ((mkRat (29533) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 88, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (66733) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [33, 14, 7, 3, 89, 87], ⟨areaIndex (0, 2, 5), true, ((mkRat (1477) 10000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [13, 90, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (3337) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 2, 6, 91, 32], ⟨areaIndex (0, 2, 4), true, ((mkRat (152803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [92, 3, 7, 91, 33], ⟨areaIndex (0, 2, 5), true, ((mkRat (4617) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 93, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (20859) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [33, 14, 7, 3, 94, 92], ⟨areaIndex (0, 2, 5), true, ((mkRat (73877) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [13, 95, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (166877) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 2, 6, 96, 32], ⟨areaIndex (0, 2, 4), true, ((mkRat (305651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [97, 3, 7, 96, 33], ⟨areaIndex (0, 2, 5), true, ((mkRat (147767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 98, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (333767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [33, 14, 7, 3, 99, 97], ⟨areaIndex (0, 2, 5), true, ((mkRat (14777) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [13, 100, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (33377) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 2, 6, 101, 32], ⟨areaIndex (0, 2, 4), true, ((mkRat (61133) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [102, 3, 7, 101, 33], ⟨areaIndex (0, 2, 5), true, ((mkRat (73887) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 103, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (166887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [33, 14, 7, 3, 104, 102], ⟨areaIndex (0, 2, 5), true, ((mkRat (5911) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [13, 105, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (13351) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 2, 6, 106, 32], ⟨areaIndex (0, 2, 4), true, ((mkRat (305669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [107, 3, 7, 106, 33], ⟨areaIndex (0, 2, 5), true, ((mkRat (2309) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 108, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (20861) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 2, 6, 109, 32], ⟨areaIndex (0, 2, 4), true, ((mkRat (30567) 100000))⟩⟩]⟩,
   ⟨[⟨.endpoint 110 (0, 2, 4) true, [((mkRat (-30567) 100000), []), (1, [1])]⟩,
    ⟨.endpoint 109 (0, 1, 2) false, [((mkRat (-20861) 62500), []), (1, [0, 1])]⟩,
    ⟨.endpoint 86 (0, 1, 3) false, [((mkRat (-500663) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 8 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 17 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 18 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 28 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 40 (0, 1, 5) false, [((mkRat (108211) 500000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 25 (4, 5, 8) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 26 (4, 6, 8) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 22 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 30 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 19 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 29 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 23 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 7 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 84 (0, 3, 6) true, [((mkRat (-402671) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 20 (3, 6, 8) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 67 (4, 5, 9) true, [((mkRat (-28599) 100000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 46 (5, 6, 7) false, [((mkRat (-24003) 200000), []), (-1, [4, 7]), (1, [4, 9]), (1, [5, 6]), (-1, [5, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 6, 4, 1) [5] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.relation (.quad (0, 7, 4, 1) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [0, 3]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.relation (.quad (0, 8, 4, 1) [5, 6] false), [((mkRat (-93) 125), []), (1, [0, 3]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.relation (.quad (1, 5, 8, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 11]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.quad (3, 7, 8, 6) [9] false), [((mkRat (-449) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 15 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 21 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 16 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 24 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 31 (5, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 11]), (1, [5, 6]), (-1, [5, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.relation (.quad (4, 5, 9, 8) [6] false), [((mkRat (-449) 1000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [10]), (-1, [10, 13]), (1, [11, 12])]⟩],
    [⟨0, 1, true, ((mkRat (30567) 100000))⟩,
    ⟨1, 1, true, ((mkRat (20861) 62500))⟩,
    ⟨2, 0, true, ((mkRat (500663) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (91407) 125000))⟩,
    ⟨4, 0, true, ((mkRat (693303) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (279) 1000))⟩,
    ⟨5, 9, true, ((mkRat (239981) 500000))⟩,
    ⟨6, 10, true, ((mkRat (586607) 1000000))⟩,
    ⟨6, 11, true, ((mkRat (628209) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (845811) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (312161) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (658227) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (450897) 500000))⟩,
    ⟨11, 12, false, ((mkRat (54779) 62500))⟩,
    ⟨12, 13, false, ((mkRat (845811) 1000000))⟩,
    ⟨13, 12, true, ((mkRat (100821) 200000))⟩,
    ⟨13, 13, true, ((mkRat (23587) 62500))⟩,
    ⟨14, 13, false, ((mkRat (822873) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (861687) 1000000))⟩,
    ⟨16, 3, true, ((mkRat (282577) 1000000))⟩,
    ⟨16, 4, false, ((mkRat (34377) 200000))⟩,
    ⟨16, 5, true, ((mkRat (231101) 500000))⟩,
    ⟨17, 7, true, ((mkRat (214309) 500000))⟩,
    ⟨18, 6, false, ((mkRat (324393) 500000))⟩,
    ⟨19, 12, true, ((mkRat (35999) 62500))⟩,
    ⟨20, 7, true, ((mkRat (149541) 250000))⟩,
    ⟨21, 2, false, ((mkRat (244513) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (71823) 250000))⟩,
    ⟨23, 8, true, ((mkRat (812703) 1000000))⟩,
    ⟨24, 10, true, ((mkRat (594383) 1000000))⟩,
    ⟨25, 5, false, ((mkRat (621427) 1000000))⟩,
    ⟨25, 10, true, ((mkRat (38811) 62500))⟩,
    ⟨26, 11, true, ((mkRat (372089) 500000))⟩,
    ⟨27, 6, false, ((mkRat (608451) 1000000))⟩,
    ⟨28, 1, true, ((mkRat (380347) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (414813) 500000))⟩,
    ⟨29, 1, false, ((mkRat (114327) 125000))⟩,
    ⟨30, 10, false, ((mkRat (54779) 62500))⟩,
    ⟨5, 9, true, ((mkRat (481891) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (168681) 200000))⟩,
    ⟨9, 5, false, ((mkRat (152969) 250000))⟩,
    ⟨9, 10, true, ((mkRat (35559) 50000))⟩,
    ⟨31, 6, false, ((mkRat (37323) 62500))⟩,
    ⟨10, 7, false, ((mkRat (432973) 500000))⟩,
    ⟨13, 13, true, ((mkRat (99373) 250000))⟩,
    ⟨14, 13, false, ((mkRat (806327) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (106999) 125000))⟩,
    ⟨32, 6, true, ((mkRat (156927) 500000))⟩,
    ⟨33, 7, true, ((mkRat (162753) 250000))⟩,
    ⟨16, 3, true, ((mkRat (303983) 1000000))⟩,
    ⟨16, 4, false, ((mkRat (9577) 62500))⟩,
    ⟨19, 12, true, ((mkRat (146887) 250000))⟩,
    ⟨21, 2, false, ((mkRat (110639) 500000))⟩,
    ⟨25, 5, false, ((mkRat (578029) 1000000))⟩,
    ⟨26, 11, true, ((mkRat (765893) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (283113) 500000))⟩,
    ⟨34, 13, false, ((mkRat (12591) 15625))⟩,
    ⟨28, 1, true, ((mkRat (84057) 200000))⟩,
    ⟨28, 2, true, ((mkRat (50841) 500000))⟩,
    ⟨3, 8, true, ((mkRat (420243) 500000))⟩,
    ⟨29, 1, false, ((mkRat (907249) 1000000))⟩,
    ⟨30, 10, false, ((mkRat (874617) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (251267) 500000))⟩,
    ⟨7, 9, false, ((mkRat (26157) 31250))⟩,
    ⟨9, 10, true, ((mkRat (365461) 500000))⟩,
    ⟨31, 6, false, ((mkRat (550803) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (423479) 500000))⟩,
    ⟨13, 13, true, ((mkRat (105291) 250000))⟩,
    ⟨14, 13, false, ((mkRat (159997) 200000))⟩,
    ⟨15, 12, false, ((mkRat (425941) 500000))⟩,
    ⟨32, 6, true, ((mkRat (339999) 1000000))⟩,
    ⟨33, 7, true, ((mkRat (334873) 500000))⟩,
    ⟨16, 3, true, ((mkRat (321783) 1000000))⟩,
    ⟨16, 4, false, ((mkRat (34903) 250000))⟩,
    ⟨19, 12, true, ((mkRat (37573) 62500))⟩,
    ⟨21, 2, false, ((mkRat (5021) 25000))⟩,
    ⟨21, 3, false, ((mkRat (198323) 500000))⟩,
    ⟨25, 5, false, ((mkRat (567909) 1000000))⟩,
    ⟨26, 8, true, ((mkRat (844353) 1000000))⟩,
    ⟨26, 11, true, ((mkRat (793841) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (550283) 1000000))⟩,
    ⟨34, 13, false, ((mkRat (790289) 1000000))⟩],
    [((mkRat (693303) 1000000), 1), ((mkRat (84057) 200000), (mkRat (907249) 1000000)), ((mkRat (50841) 500000), (mkRat (5021) 25000)), ((mkRat (321783) 1000000), (mkRat (198323) 500000)), ((mkRat (93) 1000), (mkRat (34903) 250000)), ((mkRat (231101) 500000), (mkRat (567909) 1000000)), ((mkRat (339999) 1000000), (mkRat (550283) 1000000)), ((mkRat (334873) 500000), (mkRat (423479) 500000)), ((mkRat (844353) 1000000), 1), ((mkRat (251267) 500000), (mkRat (26157) 31250)), ((mkRat (365461) 500000), (mkRat (874617) 1000000)), ((mkRat (793841) 1000000), 1), ((mkRat (37573) 62500), (mkRat (425941) 500000)), ((mkRat (105291) 250000), (mkRat (790289) 1000000))]⟩⟩

def bittt_node_rmmpmmppmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-2713514537) 6250000000)),
    .box (0, 3, 6) true ((mkRat (-13980679057) 25000000000)),
    .box (0, 3, 9) true ((mkRat (-3125900239) 12500000000)),
    .box (0, 4, 6) false ((mkRat (-1014124283) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-143851514653) 500000000000)),
    .box (0, 5, 7) false ((mkRat (-136701525309) 500000000000)),
    .box (0, 5, 8) false ((mkRat (-49555402561) 250000000000)),
    .box (0, 5, 9) false ((mkRat (-41881806017) 250000000000)),
    .box (0, 6, 7) false ((mkRat (-52450983273) 500000000000)),
    .box (0, 6, 8) false ((mkRat (15187728547) 250000000000)),
    .box (0, 6, 9) false ((mkRat (32252738459) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-19004904459) 250000000000)),
    .box (1, 3, 5) false ((mkRat (-10699152237) 250000000000)),
    .box (1, 3, 6) true ((mkRat (1463509979) 25000000000)),
    .box (1, 5, 6) true ((mkRat (-19672497361) 500000000000)),
    .box (1, 5, 7) true ((mkRat (-39621579227) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-25250816817) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-9347247531) 250000000000)),
    .box (1, 8, 9) false ((mkRat (12192687989) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-112366413841) 500000000000)),
    .box (2, 4, 9) false ((mkRat (22758349527) 250000000000)),
    .box (2, 5, 6) false ((mkRat (-35596119271) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-168526401559) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-366386777667) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-149474914839) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-31529320369) 250000000000)),
    .box (2, 6, 8) false ((mkRat (-39024944101) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-438635238107) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-205720376003) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-1348914447) 31250000000)),
    .box (3, 6, 8) false ((mkRat (-92826491513) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-235340538521) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-35568743169) 250000000000)),
    .box (4, 6, 7) true ((mkRat (1684791153) 50000000000)),
    .box (4, 6, 9) true ((mkRat (8950638683) 100000000000)),
    .box (5, 6, 7) false ((mkRat (11636544771) 250000000000)),
    .box (5, 8, 9) false ((mkRat (88075615151) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (32781619287) 1000000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .capacity ⟨(1, 4, 8), [], 6, ((1, 6, 8), true)⟩ false ((mkRat (47178198159) 200000000000)),
    .capacity ⟨(2, 4, 7), [9], 6, ((2, 4, 6), true)⟩ false ((mkRat (5173152641) 7812500000)),
    .capacity ⟨(4, 5, 7), [6], 9, ((5, 7, 9), false)⟩ true ((mkRat (119638877511) 250000000000)),
    .capacity ⟨(4, 6, 7), [], 9, ((6, 7, 9), false)⟩ true ((mkRat (113720014209) 500000000000)),
    .capacity ⟨(4, 6, 9), [], 2, ((2, 6, 9), false)⟩ true ((mkRat (45783208209) 250000000000)),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((1, 7, 9), false)],
    ⟨[(.floor (0, 3, 4) true, ((mkRat (11504220217) 12500000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 5, 9) false, ((mkRat (41881806017) 250000000000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 4, 8) false .box, ((mkRat (619172461497) 1000000000000))),
    (.cap (0, 5, 7) false .box, ((mkRat (260586669) 500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (249360722607) 500000000000)))], #[⟨.relation (.fan (0, 5, 7) 9), [3, 2, 7], ⟨areaIndex (0, 5, 7), true, ((mkRat (353527) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 5, 7) 9), [9, 3, 7], ⟨areaIndex (0, 5, 9), false, ((mkRat (167587) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [4, 1, 6, 0, 8], ⟨areaIndex (3, 4, 5), true, ((mkRat (456611) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 10, 7, 0, 3, 13, 5], ⟨areaIndex (0, 5, 7), false, ((mkRat (84091) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [11, 5, 7, 0, 3, 13, 10], ⟨areaIndex (0, 5, 9), true, ((mkRat (322693) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [3, 15, 7], ⟨areaIndex (0, 5, 7), true, ((mkRat (508693) 1000000))⟩⟩]⟩, .interval 16 14⟩

def bittt_node_rmmpmmppmStage0Input : Box := [((mkRat (211891) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]

def bittt_node_rmmpmmppmStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmpmmppmStage0SignData1 : List SignStep := (bittt_node_rmmpmmppmStage0.signs.drop 0).take 8
def bittt_node_rmmpmmppmStage0Facts1 : List SFact := bittt_node_rmmpmmppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmppmStage0Facts0
theorem bittt_node_rmmpmmppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts0 bittt_node_rmmpmmppmStage0SignData1 = some bittt_node_rmmpmmppmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0SignData2 : List SignStep := (bittt_node_rmmpmmppmStage0.signs.drop 8).take 8
def bittt_node_rmmpmmppmStage0Facts2 : List SFact := bittt_node_rmmpmmppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmppmStage0Facts1
theorem bittt_node_rmmpmmppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts1 bittt_node_rmmpmmppmStage0SignData2 = some bittt_node_rmmpmmppmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0SignData3 : List SignStep := (bittt_node_rmmpmmppmStage0.signs.drop 16).take 8
def bittt_node_rmmpmmppmStage0Facts3 : List SFact := bittt_node_rmmpmmppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmppmStage0Facts2
theorem bittt_node_rmmpmmppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts2 bittt_node_rmmpmmppmStage0SignData3 = some bittt_node_rmmpmmppmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0SignData4 : List SignStep := (bittt_node_rmmpmmppmStage0.signs.drop 24).take 8
def bittt_node_rmmpmmppmStage0Facts4 : List SFact := bittt_node_rmmpmmppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmppmStage0Facts3
theorem bittt_node_rmmpmmppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts3 bittt_node_rmmpmmppmStage0SignData4 = some bittt_node_rmmpmmppmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0SignData5 : List SignStep := (bittt_node_rmmpmmppmStage0.signs.drop 32).take 8
def bittt_node_rmmpmmppmStage0Facts5 : List SFact := bittt_node_rmmpmmppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmppmStage0Facts4
theorem bittt_node_rmmpmmppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts4 bittt_node_rmmpmmppmStage0SignData5 = some bittt_node_rmmpmmppmStage0Facts5 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0SignData6 : List SignStep := (bittt_node_rmmpmmppmStage0.signs.drop 40).take 1
def bittt_node_rmmpmmppmStage0Facts6 : List SFact := bittt_node_rmmpmmppmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmppmStage0Facts5
theorem bittt_node_rmmpmmppmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts5 bittt_node_rmmpmmppmStage0SignData6 = some bittt_node_rmmpmmppmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts0 bittt_node_rmmpmmppmStage0.signs = some bittt_node_rmmpmmppmStage0Facts6 := by
  let chunks := bittt_node_rmmpmmppmStage0SignData1 ++ (bittt_node_rmmpmmppmStage0SignData2 ++ (bittt_node_rmmpmmppmStage0SignData3 ++ (bittt_node_rmmpmmppmStage0SignData4 ++ (bittt_node_rmmpmmppmStage0SignData5 ++ (bittt_node_rmmpmmppmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmmpmmppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts0 steps = some bittt_node_rmmpmmppmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmmpmmppmStage0Signs1_checked (replaySigns_compose bittt_node_rmmpmmppmStage0Signs2_checked (replaySigns_compose bittt_node_rmmpmmppmStage0Signs3_checked (replaySigns_compose bittt_node_rmmpmmppmStage0Signs4_checked (replaySigns_compose bittt_node_rmmpmmppmStage0Signs5_checked (bittt_node_rmmpmmppmStage0Signs6_checked))))))

theorem bittt_node_rmmpmmppmStage0Seeds0_checked :
    (listSlice bittt_node_rmmpmmppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Seeds1_checked :
    (listSlice bittt_node_rmmpmmppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Seeds2_checked :
    (listSlice bittt_node_rmmpmmppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Seeds3_checked :
    (listSlice bittt_node_rmmpmmppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Seeds4_checked :
    (listSlice bittt_node_rmmpmmppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Seeds_checked : bittt_node_rmmpmmppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmppmStage0Seeds0_checked, bittt_node_rmmpmmppmStage0Seeds1_checked, bittt_node_rmmpmmppmStage0Seeds2_checked, bittt_node_rmmpmmppmStage0Seeds3_checked, bittt_node_rmmpmmppmStage0Seeds4_checked]

def bittt_node_rmmpmmppmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (211891) 500000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (118206629) 125000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨148, false, ((mkRat (122903460143) 250000000000))⟩,
    ⟨15, false, ((mkRat (108211) 500000))⟩,
    ⟨49, false, ((mkRat (97093) 125000))⟩,
    ⟨25, true, ((mkRat (64477) 500000))⟩,
    ⟨35, true, ((mkRat (72903) 250000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨135, true, ((mkRat (24571) 250000))⟩,
    ⟨567, true, ((mkRat (24003) 200000))⟩,
    ⟨12, true, ((mkRat (157477) 500000))⟩,
    ⟨13, true, ((mkRat (30181) 62500))⟩,
    ⟨39, true, ((mkRat (154313) 1000000))⟩,
    ⟨38, true, ((mkRat (340313) 1000000))⟩,
    ⟨25, true, ((mkRat (137263) 1000000))⟩,
    ⟨35, true, ((mkRat (305273) 1000000))⟩,
    ⟨458, false, ((mkRat (557857) 1000000))⟩,
    ⟨12, true, ((mkRat (323263) 1000000))⟩,
    ⟨13, true, ((mkRat (496557) 1000000))⟩,
    ⟨24, true, ((mkRat (296859) 1000000))⟩,
    ⟨25, true, ((mkRat (14331) 100000))⟩,
    ⟨35, true, ((mkRat (30843) 100000))⟩,
    ⟨356, true, ((mkRat (164077) 1000000))⟩,
    ⟨12, true, ((mkRat (32931) 100000))⟩,
    ⟨13, true, ((mkRat (249857) 500000))⟩,
    ⟨25, true, ((mkRat (36177) 250000))⟩,
    ⟨35, true, ((mkRat (7729) 25000))⟩,
    ⟨569, true, ((mkRat (9999) 100000))⟩,
    ⟨12, true, ((mkRat (82677) 250000))⟩,
    ⟨13, true, ((mkRat (125111) 250000))⟩,
    ⟨459, true, ((mkRat (28599) 100000))⟩,
    ⟨24, true, ((mkRat (303099) 1000000))⟩,
    ⟨25, true, ((mkRat (146473) 1000000))⟩,
    ⟨35, true, ((mkRat (309329) 1000000))⟩,
    ⟨12, true, ((mkRat (332473) 1000000))⟩,
    ⟨13, true, ((mkRat (500613) 1000000))⟩,
    ⟨25, true, ((mkRat (146881) 1000000))⟩,
    ⟨35, true, ((mkRat (38671) 125000))⟩,
    ⟨12, true, ((mkRat (332881) 1000000))⟩,
    ⟨13, true, ((mkRat (125163) 250000))⟩,
    ⟨24, true, ((mkRat (7623) 25000))⟩,
    ⟨25, true, ((mkRat (36849) 250000))⟩,
    ⟨35, true, ((mkRat (309377) 1000000))⟩,
    ⟨12, true, ((mkRat (83349) 250000))⟩,
    ⟨13, true, ((mkRat (500661) 1000000))⟩,
    ⟨25, true, ((mkRat (29503) 200000))⟩,
    ⟨35, true, ((mkRat (309379) 1000000))⟩,
    ⟨36, true, ((mkRat (402671) 1000000))⟩,
    ⟨12, true, ((mkRat (66703) 200000))⟩,
    ⟨13, true, ((mkRat (500663) 1000000))⟩,
    ⟨24, true, ((mkRat (305451) 1000000))⟩,
    ⟨25, true, ((mkRat (29533) 200000))⟩,
    ⟨12, true, ((mkRat (66733) 200000))⟩,
    ⟨25, true, ((mkRat (1477) 10000))⟩,
    ⟨12, true, ((mkRat (3337) 10000))⟩,
    ⟨24, true, ((mkRat (152803) 500000))⟩,
    ⟨25, true, ((mkRat (4617) 31250))⟩,
    ⟨12, true, ((mkRat (20859) 62500))⟩,
    ⟨25, true, ((mkRat (73877) 500000))⟩,
    ⟨12, true, ((mkRat (166877) 500000))⟩,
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
theorem bittt_node_rmmpmmppmStage0Records_eq : bittt_node_rmmpmmppmStage0Records = bittt_node_rmmpmmppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpmmppmStage0Area0_checked :
    bittt_node_rmmpmmppmStage0.area.checkSlice .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 bittt_node_rmmpmmppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Area1_checked :
    bittt_node_rmmpmmppmStage0.area.checkSlice .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 bittt_node_rmmpmmppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Area2_checked :
    bittt_node_rmmpmmppmStage0.area.checkSlice .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 bittt_node_rmmpmmppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Area3_checked :
    bittt_node_rmmpmmppmStage0.area.checkSlice .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 bittt_node_rmmpmmppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Area4_checked :
    bittt_node_rmmpmmppmStage0.area.checkSlice .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 bittt_node_rmmpmmppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Area5_checked :
    bittt_node_rmmpmmppmStage0.area.checkSlice .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 bittt_node_rmmpmmppmStage0Records (60,11) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Area_checked :
    bittt_node_rmmpmmppmStage0.area.check .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpmmppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 11)] bittt_node_rmmpmmppmStage0Records_eq (by decide +kernel) bittt_node_rmmpmmppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmppmStage0Area0_checked, bittt_node_rmmpmmppmStage0Area1_checked, bittt_node_rmmpmmppmStage0Area2_checked, bittt_node_rmmpmmppmStage0Area3_checked, bittt_node_rmmpmmppmStage0Area4_checked, bittt_node_rmmpmmppmStage0Area5_checked]

theorem bittt_node_rmmpmmppmStage0Factors0_checked :
    (listSlice bittt_node_rmmpmmppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 bittt_node_rmmpmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Factors1_checked :
    (listSlice bittt_node_rmmpmmppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 bittt_node_rmmpmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Factors2_checked :
    (listSlice bittt_node_rmmpmmppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 bittt_node_rmmpmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Factors3_checked :
    (listSlice bittt_node_rmmpmmppmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 bittt_node_rmmpmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Factors4_checked :
    (listSlice bittt_node_rmmpmmppmStage0.coordinate.factors (32,3)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 bittt_node_rmmpmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Factors_checked : bittt_node_rmmpmmppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 bittt_node_rmmpmmppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmppmStage0Factors0_checked, bittt_node_rmmpmmppmStage0Factors1_checked, bittt_node_rmmpmmppmStage0Factors2_checked, bittt_node_rmmpmmppmStage0Factors3_checked, bittt_node_rmmpmmppmStage0Factors4_checked]

def bittt_node_rmmpmmppmStage0CutData1 : List Cut := (bittt_node_rmmpmmppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmpmmppmStage0CutBox1 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]
theorem bittt_node_rmmpmmppmStage0Cut1_checked : fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0CutData1 = some bittt_node_rmmpmmppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0CutData2 : List Cut := (bittt_node_rmmpmmppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmpmmppmStage0CutBox2 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]
theorem bittt_node_rmmpmmppmStage0Cut2_checked : fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0CutBox1 bittt_node_rmmpmmppmStage0CutData2 = some bittt_node_rmmpmmppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0CutData3 : List Cut := (bittt_node_rmmpmmppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmpmmppmStage0CutBox3 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (191401) 1000000), (mkRat (658227) 1000000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (450897) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (54779) 62500)), ((mkRat (313381) 1000000), (mkRat (845811) 1000000))]
theorem bittt_node_rmmpmmppmStage0Cut3_checked : fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0CutBox2 bittt_node_rmmpmmppmStage0CutData3 = some bittt_node_rmmpmmppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0CutData4 : List Cut := (bittt_node_rmmpmmppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmpmmppmStage0CutBox4 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (282577) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (191401) 1000000), (mkRat (658227) 1000000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (450897) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (100821) 200000), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (822873) 1000000))]
theorem bittt_node_rmmpmmppmStage0Cut4_checked : fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0CutBox3 bittt_node_rmmpmmppmStage0CutData4 = some bittt_node_rmmpmmppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0CutData5 : List Cut := (bittt_node_rmmpmmppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmpmmppmStage0CutBox5 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (282577) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (34377) 200000)), ((mkRat (231101) 500000), (mkRat (658227) 1000000)), ((mkRat (279) 1000), (mkRat (324393) 500000)), ((mkRat (214309) 500000), (mkRat (450897) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (35999) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (822873) 1000000))]
theorem bittt_node_rmmpmmppmStage0Cut5_checked : fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0CutBox4 bittt_node_rmmpmmppmStage0CutData5 = some bittt_node_rmmpmmppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0CutData6 : List Cut := (bittt_node_rmmpmmppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmpmmppmStage0CutBox6 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (244513) 1000000)), ((mkRat (282577) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (34377) 200000)), ((mkRat (231101) 500000), (mkRat (658227) 1000000)), ((mkRat (71823) 250000), (mkRat (324393) 500000)), ((mkRat (149541) 250000), (mkRat (450897) 500000)), ((mkRat (812703) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (594383) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (35999) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (822873) 1000000))]
theorem bittt_node_rmmpmmppmStage0Cut6_checked : fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0CutBox5 bittt_node_rmmpmmppmStage0CutData6 = some bittt_node_rmmpmmppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0CutData7 : List Cut := (bittt_node_rmmpmmppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmpmmppmStage0CutBox7 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (380347) 1000000), 1), ((mkRat (93) 1000), (mkRat (244513) 1000000)), ((mkRat (282577) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (34377) 200000)), ((mkRat (231101) 500000), (mkRat (621427) 1000000)), ((mkRat (71823) 250000), (mkRat (608451) 1000000)), ((mkRat (149541) 250000), (mkRat (450897) 500000)), ((mkRat (812703) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (38811) 62500), (mkRat (441077) 500000)), ((mkRat (372089) 500000), 1), ((mkRat (35999) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (822873) 1000000))]
theorem bittt_node_rmmpmmppmStage0Cut7_checked : fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0CutBox6 bittt_node_rmmpmmppmStage0CutData7 = some bittt_node_rmmpmmppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0CutData8 : List Cut := (bittt_node_rmmpmmppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmpmmppmStage0CutBox8 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (380347) 1000000), (mkRat (114327) 125000)), ((mkRat (93) 1000), (mkRat (244513) 1000000)), ((mkRat (282577) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (34377) 200000)), ((mkRat (231101) 500000), (mkRat (621427) 1000000)), ((mkRat (71823) 250000), (mkRat (608451) 1000000)), ((mkRat (149541) 250000), (mkRat (450897) 500000)), ((mkRat (414813) 500000), 1), ((mkRat (481891) 1000000), (mkRat (168681) 200000)), ((mkRat (38811) 62500), (mkRat (54779) 62500)), ((mkRat (372089) 500000), 1), ((mkRat (35999) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (822873) 1000000))]
theorem bittt_node_rmmpmmppmStage0Cut8_checked : fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0CutBox7 bittt_node_rmmpmmppmStage0CutData8 = some bittt_node_rmmpmmppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0CutData9 : List Cut := (bittt_node_rmmpmmppmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmpmmppmStage0CutBox9 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (380347) 1000000), (mkRat (114327) 125000)), ((mkRat (93) 1000), (mkRat (244513) 1000000)), ((mkRat (282577) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (34377) 200000)), ((mkRat (231101) 500000), (mkRat (152969) 250000)), ((mkRat (71823) 250000), (mkRat (37323) 62500)), ((mkRat (149541) 250000), (mkRat (432973) 500000)), ((mkRat (414813) 500000), 1), ((mkRat (481891) 1000000), (mkRat (168681) 200000)), ((mkRat (35559) 50000), (mkRat (54779) 62500)), ((mkRat (372089) 500000), 1), ((mkRat (35999) 62500), (mkRat (861687) 1000000)), ((mkRat (99373) 250000), (mkRat (822873) 1000000))]
theorem bittt_node_rmmpmmppmStage0Cut9_checked : fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0CutBox8 bittt_node_rmmpmmppmStage0CutData9 = some bittt_node_rmmpmmppmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0CutData10 : List Cut := (bittt_node_rmmpmmppmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmpmmppmStage0CutBox10 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (380347) 1000000), (mkRat (114327) 125000)), ((mkRat (93) 1000), (mkRat (244513) 1000000)), ((mkRat (303983) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (34377) 200000)), ((mkRat (231101) 500000), (mkRat (152969) 250000)), ((mkRat (156927) 500000), (mkRat (37323) 62500)), ((mkRat (162753) 250000), (mkRat (432973) 500000)), ((mkRat (414813) 500000), 1), ((mkRat (481891) 1000000), (mkRat (168681) 200000)), ((mkRat (35559) 50000), (mkRat (54779) 62500)), ((mkRat (372089) 500000), 1), ((mkRat (35999) 62500), (mkRat (106999) 125000)), ((mkRat (99373) 250000), (mkRat (806327) 1000000))]
theorem bittt_node_rmmpmmppmStage0Cut10_checked : fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0CutBox9 bittt_node_rmmpmmppmStage0CutData10 = some bittt_node_rmmpmmppmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0CutData11 : List Cut := (bittt_node_rmmpmmppmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmpmmppmStage0CutBox11 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (380347) 1000000), (mkRat (114327) 125000)), ((mkRat (93) 1000), (mkRat (110639) 500000)), ((mkRat (303983) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (9577) 62500)), ((mkRat (231101) 500000), (mkRat (578029) 1000000)), ((mkRat (156927) 500000), (mkRat (37323) 62500)), ((mkRat (162753) 250000), (mkRat (432973) 500000)), ((mkRat (414813) 500000), 1), ((mkRat (481891) 1000000), (mkRat (168681) 200000)), ((mkRat (35559) 50000), (mkRat (54779) 62500)), ((mkRat (765893) 1000000), 1), ((mkRat (146887) 250000), (mkRat (106999) 125000)), ((mkRat (99373) 250000), (mkRat (806327) 1000000))]
theorem bittt_node_rmmpmmppmStage0Cut11_checked : fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0CutBox10 bittt_node_rmmpmmppmStage0CutData11 = some bittt_node_rmmpmmppmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0CutData12 : List Cut := (bittt_node_rmmpmmppmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmpmmppmStage0CutBox12 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (84057) 200000), (mkRat (114327) 125000)), ((mkRat (50841) 500000), (mkRat (110639) 500000)), ((mkRat (303983) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (9577) 62500)), ((mkRat (231101) 500000), (mkRat (578029) 1000000)), ((mkRat (156927) 500000), (mkRat (283113) 500000)), ((mkRat (162753) 250000), (mkRat (432973) 500000)), ((mkRat (420243) 500000), 1), ((mkRat (481891) 1000000), (mkRat (168681) 200000)), ((mkRat (35559) 50000), (mkRat (54779) 62500)), ((mkRat (765893) 1000000), 1), ((mkRat (146887) 250000), (mkRat (106999) 125000)), ((mkRat (99373) 250000), (mkRat (12591) 15625))]
theorem bittt_node_rmmpmmppmStage0Cut12_checked : fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0CutBox11 bittt_node_rmmpmmppmStage0CutData12 = some bittt_node_rmmpmmppmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0CutData13 : List Cut := (bittt_node_rmmpmmppmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmpmmppmStage0CutBox13 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (84057) 200000), (mkRat (907249) 1000000)), ((mkRat (50841) 500000), (mkRat (110639) 500000)), ((mkRat (303983) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (9577) 62500)), ((mkRat (231101) 500000), (mkRat (578029) 1000000)), ((mkRat (156927) 500000), (mkRat (283113) 500000)), ((mkRat (162753) 250000), (mkRat (432973) 500000)), ((mkRat (420243) 500000), 1), ((mkRat (251267) 500000), (mkRat (26157) 31250)), ((mkRat (365461) 500000), (mkRat (874617) 1000000)), ((mkRat (765893) 1000000), 1), ((mkRat (146887) 250000), (mkRat (106999) 125000)), ((mkRat (99373) 250000), (mkRat (12591) 15625))]
theorem bittt_node_rmmpmmppmStage0Cut13_checked : fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0CutBox12 bittt_node_rmmpmmppmStage0CutData13 = some bittt_node_rmmpmmppmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0CutData14 : List Cut := (bittt_node_rmmpmmppmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmpmmppmStage0CutBox14 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (84057) 200000), (mkRat (907249) 1000000)), ((mkRat (50841) 500000), (mkRat (110639) 500000)), ((mkRat (303983) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (9577) 62500)), ((mkRat (231101) 500000), (mkRat (578029) 1000000)), ((mkRat (156927) 500000), (mkRat (550803) 1000000)), ((mkRat (162753) 250000), (mkRat (423479) 500000)), ((mkRat (420243) 500000), 1), ((mkRat (251267) 500000), (mkRat (26157) 31250)), ((mkRat (365461) 500000), (mkRat (874617) 1000000)), ((mkRat (765893) 1000000), 1), ((mkRat (146887) 250000), (mkRat (425941) 500000)), ((mkRat (105291) 250000), (mkRat (159997) 200000))]
theorem bittt_node_rmmpmmppmStage0Cut14_checked : fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0CutBox13 bittt_node_rmmpmmppmStage0CutData14 = some bittt_node_rmmpmmppmStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0CutData15 : List Cut := (bittt_node_rmmpmmppmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmmpmmppmStage0CutBox15 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (84057) 200000), (mkRat (907249) 1000000)), ((mkRat (50841) 500000), (mkRat (110639) 500000)), ((mkRat (321783) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (34903) 250000)), ((mkRat (231101) 500000), (mkRat (578029) 1000000)), ((mkRat (339999) 1000000), (mkRat (550803) 1000000)), ((mkRat (334873) 500000), (mkRat (423479) 500000)), ((mkRat (420243) 500000), 1), ((mkRat (251267) 500000), (mkRat (26157) 31250)), ((mkRat (365461) 500000), (mkRat (874617) 1000000)), ((mkRat (765893) 1000000), 1), ((mkRat (37573) 62500), (mkRat (425941) 500000)), ((mkRat (105291) 250000), (mkRat (159997) 200000))]
theorem bittt_node_rmmpmmppmStage0Cut15_checked : fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0CutBox14 bittt_node_rmmpmmppmStage0CutData15 = some bittt_node_rmmpmmppmStage0CutBox15 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0CutData16 : List Cut := (bittt_node_rmmpmmppmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmmpmmppmStage0CutBox16 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (84057) 200000), (mkRat (907249) 1000000)), ((mkRat (50841) 500000), (mkRat (5021) 25000)), ((mkRat (321783) 1000000), (mkRat (198323) 500000)), ((mkRat (93) 1000), (mkRat (34903) 250000)), ((mkRat (231101) 500000), (mkRat (567909) 1000000)), ((mkRat (339999) 1000000), (mkRat (550803) 1000000)), ((mkRat (334873) 500000), (mkRat (423479) 500000)), ((mkRat (844353) 1000000), 1), ((mkRat (251267) 500000), (mkRat (26157) 31250)), ((mkRat (365461) 500000), (mkRat (874617) 1000000)), ((mkRat (793841) 1000000), 1), ((mkRat (37573) 62500), (mkRat (425941) 500000)), ((mkRat (105291) 250000), (mkRat (159997) 200000))]
theorem bittt_node_rmmpmmppmStage0Cut16_checked : fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0CutBox15 bittt_node_rmmpmmppmStage0CutData16 = some bittt_node_rmmpmmppmStage0CutBox16 := by
  decide +kernel

def bittt_node_rmmpmmppmStage0CutData17 : List Cut := (bittt_node_rmmpmmppmStage0.coordinate.updates.drop 80).take 2
def bittt_node_rmmpmmppmStage0CutBox17 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (84057) 200000), (mkRat (907249) 1000000)), ((mkRat (50841) 500000), (mkRat (5021) 25000)), ((mkRat (321783) 1000000), (mkRat (198323) 500000)), ((mkRat (93) 1000), (mkRat (34903) 250000)), ((mkRat (231101) 500000), (mkRat (567909) 1000000)), ((mkRat (339999) 1000000), (mkRat (550283) 1000000)), ((mkRat (334873) 500000), (mkRat (423479) 500000)), ((mkRat (844353) 1000000), 1), ((mkRat (251267) 500000), (mkRat (26157) 31250)), ((mkRat (365461) 500000), (mkRat (874617) 1000000)), ((mkRat (793841) 1000000), 1), ((mkRat (37573) 62500), (mkRat (425941) 500000)), ((mkRat (105291) 250000), (mkRat (790289) 1000000))]
theorem bittt_node_rmmpmmppmStage0Cut17_checked : fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0CutBox16 bittt_node_rmmpmmppmStage0CutData17 = some bittt_node_rmmpmmppmStage0CutBox17 := by
  decide +kernel

theorem bittt_node_rmmpmmppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0.coordinate.updates = some bittt_node_rmmpmmppmStage0.coordinate.final := by
  let chunks := bittt_node_rmmpmmppmStage0CutData1 ++ (bittt_node_rmmpmmppmStage0CutData2 ++ (bittt_node_rmmpmmppmStage0CutData3 ++ (bittt_node_rmmpmmppmStage0CutData4 ++ (bittt_node_rmmpmmppmStage0CutData5 ++ (bittt_node_rmmpmmppmStage0CutData6 ++ (bittt_node_rmmpmmppmStage0CutData7 ++ (bittt_node_rmmpmmppmStage0CutData8 ++ (bittt_node_rmmpmmppmStage0CutData9 ++ (bittt_node_rmmpmmppmStage0CutData10 ++ (bittt_node_rmmpmmppmStage0CutData11 ++ (bittt_node_rmmpmmppmStage0CutData12 ++ (bittt_node_rmmpmmppmStage0CutData13 ++ (bittt_node_rmmpmmppmStage0CutData14 ++ (bittt_node_rmmpmmppmStage0CutData15 ++ (bittt_node_rmmpmmppmStage0CutData16 ++ (bittt_node_rmmpmmppmStage0CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmpmmppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmpmmppmStage0CutBox17 = bittt_node_rmmpmmppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0Input updates = some bittt_node_rmmpmmppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmpmmppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmpmmppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmpmmppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmpmmppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmpmmppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmpmmppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmpmmppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmpmmppmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmpmmppmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmpmmppmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmpmmppmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmpmmppmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmpmmppmStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmpmmppmStage0Cut14_checked (fastRefineBox_compose bittt_node_rmmpmmppmStage0Cut15_checked (fastRefineBox_compose bittt_node_rmmpmmppmStage0Cut16_checked (bittt_node_rmmpmmppmStage0Cut17_checked))))))))))))))))))

theorem bittt_node_rmmpmmppmStage0Coordinate_checked :
    bittt_node_rmmpmmppmStage0.coordinate.check .bittt bittt_node_rmmpmmppmStage0Input bittt_node_rmmpmmppmStage0Facts6 bittt_node_rmmpmmppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmpmmppmStage0Factors_checked bittt_node_rmmpmmppmStage0Cuts_checked

theorem bittt_node_rmmpmmppmStage0_checked : bittt_node_rmmpmmppmStage0.check .bittt bittt_node_rmmpmmppmStage0Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmpmmppmStage0Signs_checked bittt_node_rmmpmmppmStage0Area_checked (bittt_node_rmmpmmppmStage0Records_eq ▸ bittt_node_rmmpmmppmStage0Coordinate_checked)

def bittt_node_rmmpmmppmEndInput : Box := [((mkRat (693303) 1000000), 1), ((mkRat (84057) 200000), (mkRat (907249) 1000000)), ((mkRat (50841) 500000), (mkRat (5021) 25000)), ((mkRat (321783) 1000000), (mkRat (198323) 500000)), ((mkRat (93) 1000), (mkRat (34903) 250000)), ((mkRat (231101) 500000), (mkRat (567909) 1000000)), ((mkRat (339999) 1000000), (mkRat (550283) 1000000)), ((mkRat (334873) 500000), (mkRat (423479) 500000)), ((mkRat (844353) 1000000), 1), ((mkRat (251267) 500000), (mkRat (26157) 31250)), ((mkRat (365461) 500000), (mkRat (874617) 1000000)), ((mkRat (793841) 1000000), 1), ((mkRat (37573) 62500), (mkRat (425941) 500000)), ((mkRat (105291) 250000), (mkRat (790289) 1000000))]

def bittt_node_rmmpmmppmEndFacts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmpmmppmEndSignData1 : List SignStep := (bittt_node_rmmpmmppmEnd.signs.drop 0).take 8
def bittt_node_rmmpmmppmEndFacts1 : List SFact := bittt_node_rmmpmmppmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmppmEndFacts0
theorem bittt_node_rmmpmmppmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmpmmppmEndInput bittt_node_rmmpmmppmEndFacts0 bittt_node_rmmpmmppmEndSignData1 = some bittt_node_rmmpmmppmEndFacts1 := by
  decide +kernel

def bittt_node_rmmpmmppmEndSignData2 : List SignStep := (bittt_node_rmmpmmppmEnd.signs.drop 8).take 8
def bittt_node_rmmpmmppmEndFacts2 : List SFact := bittt_node_rmmpmmppmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmppmEndFacts1
theorem bittt_node_rmmpmmppmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmpmmppmEndInput bittt_node_rmmpmmppmEndFacts1 bittt_node_rmmpmmppmEndSignData2 = some bittt_node_rmmpmmppmEndFacts2 := by
  decide +kernel

def bittt_node_rmmpmmppmEndSignData3 : List SignStep := (bittt_node_rmmpmmppmEnd.signs.drop 16).take 8
def bittt_node_rmmpmmppmEndFacts3 : List SFact := bittt_node_rmmpmmppmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmppmEndFacts2
theorem bittt_node_rmmpmmppmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmpmmppmEndInput bittt_node_rmmpmmppmEndFacts2 bittt_node_rmmpmmppmEndSignData3 = some bittt_node_rmmpmmppmEndFacts3 := by
  decide +kernel

def bittt_node_rmmpmmppmEndSignData4 : List SignStep := (bittt_node_rmmpmmppmEnd.signs.drop 24).take 8
def bittt_node_rmmpmmppmEndFacts4 : List SFact := bittt_node_rmmpmmppmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmppmEndFacts3
theorem bittt_node_rmmpmmppmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmpmmppmEndInput bittt_node_rmmpmmppmEndFacts3 bittt_node_rmmpmmppmEndSignData4 = some bittt_node_rmmpmmppmEndFacts4 := by
  decide +kernel

def bittt_node_rmmpmmppmEndSignData5 : List SignStep := (bittt_node_rmmpmmppmEnd.signs.drop 32).take 8
def bittt_node_rmmpmmppmEndFacts5 : List SFact := bittt_node_rmmpmmppmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmppmEndFacts4
theorem bittt_node_rmmpmmppmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmpmmppmEndInput bittt_node_rmmpmmppmEndFacts4 bittt_node_rmmpmmppmEndSignData5 = some bittt_node_rmmpmmppmEndFacts5 := by
  decide +kernel

def bittt_node_rmmpmmppmEndSignData6 : List SignStep := (bittt_node_rmmpmmppmEnd.signs.drop 40).take 7
def bittt_node_rmmpmmppmEndFacts6 : List SFact := bittt_node_rmmpmmppmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmppmEndFacts5
theorem bittt_node_rmmpmmppmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmmpmmppmEndInput bittt_node_rmmpmmppmEndFacts5 bittt_node_rmmpmmppmEndSignData6 = some bittt_node_rmmpmmppmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmmpmmppmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmpmmppmEndInput bittt_node_rmmpmmppmEndFacts0 bittt_node_rmmpmmppmEnd.signs = some bittt_node_rmmpmmppmEndFacts6 := by
  let chunks := bittt_node_rmmpmmppmEndSignData1 ++ (bittt_node_rmmpmmppmEndSignData2 ++ (bittt_node_rmmpmmppmEndSignData3 ++ (bittt_node_rmmpmmppmEndSignData4 ++ (bittt_node_rmmpmmppmEndSignData5 ++ (bittt_node_rmmpmmppmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmmpmmppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpmmppmEndInput bittt_node_rmmpmmppmEndFacts0 steps = some bittt_node_rmmpmmppmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmmpmmppmEndSigns1_checked (replaySigns_compose bittt_node_rmmpmmppmEndSigns2_checked (replaySigns_compose bittt_node_rmmpmmppmEndSigns3_checked (replaySigns_compose bittt_node_rmmpmmppmEndSigns4_checked (replaySigns_compose bittt_node_rmmpmmppmEndSigns5_checked (bittt_node_rmmpmmppmEndSigns6_checked))))))

theorem bittt_node_rmmpmmppmEndSeeds0_checked :
    (listSlice bittt_node_rmmpmmppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmppmEndInput bittt_node_rmmpmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmEndSeeds1_checked :
    (listSlice bittt_node_rmmpmmppmEnd.area.seeds (8,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmppmEndInput bittt_node_rmmpmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmEndSeeds_checked : bittt_node_rmmpmmppmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmppmEndInput bittt_node_rmmpmmppmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmppmEndSeeds0_checked, bittt_node_rmmpmmppmEndSeeds1_checked]

def bittt_node_rmmpmmppmEndRecords : Array Endpoint := #[⟨34, true, ((mkRat (11504220217) 12500000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (41881806017) 250000000000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨48, false, ((mkRat (619172461497) 1000000000000))⟩,
    ⟨57, false, ((mkRat (260586669) 500000000))⟩,
    ⟨347, false, ((mkRat (249360722607) 500000000000))⟩,
    ⟨57, true, ((mkRat (353527) 1000000))⟩,
    ⟨59, false, ((mkRat (167587) 500000))⟩,
    ⟨345, true, ((mkRat (456611) 1000000))⟩,
    ⟨57, false, ((mkRat (84091) 200000))⟩,
    ⟨59, true, ((mkRat (322693) 1000000))⟩,
    ⟨57, true, ((mkRat (508693) 1000000))⟩]
theorem bittt_node_rmmpmmppmEndRecords_eq : bittt_node_rmmpmmppmEndRecords = bittt_node_rmmpmmppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpmmppmEndArea0_checked :
    bittt_node_rmmpmmppmEnd.area.checkSlice .bittt bittt_node_rmmpmmppmEndInput bittt_node_rmmpmmppmEndFacts6 bittt_node_rmmpmmppmEndRecords (0,6) = true := by
  decide +kernel

theorem bittt_node_rmmpmmppmEndArea_checked :
    bittt_node_rmmpmmppmEnd.area.check .bittt bittt_node_rmmpmmppmEndInput bittt_node_rmmpmmppmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpmmppmEndRecords [(0, 6)] bittt_node_rmmpmmppmEndRecords_eq (by decide +kernel) bittt_node_rmmpmmppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmppmEndArea0_checked]

theorem bittt_node_rmmpmmppmEnd_checked : bittt_node_rmmpmmppmEnd.check .bittt bittt_node_rmmpmmppmEndInput (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmpmmppmEndSigns_checked bittt_node_rmmpmmppmEndArea_checked
  rw [← bittt_node_rmmpmmppmEndRecords_eq]
  decide +kernel

def bittt_node_rmmpmmppm : Branch :=
  .refine bittt_node_rmmpmmppmStage0 (.area bittt_node_rmmpmmppmEnd)

theorem bittt_node_rmmpmmppm_checked : bittt_node_rmmpmmppm.check .bittt [((mkRat (211891) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))] (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  change bittt_node_rmmpmmppmStage0.check .bittt bittt_node_rmmpmmppmStage0Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) && (bittt_node_rmmpmmppmEnd.check .bittt bittt_node_rmmpmmppmEndInput (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true
  rw [bittt_node_rmmpmmppmStage0_checked, bittt_node_rmmpmmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
