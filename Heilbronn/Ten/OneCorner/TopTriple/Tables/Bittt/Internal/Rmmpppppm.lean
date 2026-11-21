module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmpppppm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmpppppmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (14435182251) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 2, 5), [], 4, ((2, 4, 5), true)⟩ 8 4 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 4, 5), [], 0, ((0, 3, 5), true)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 0, ((0, 3, 6), true)⟩ 0 2 true,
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
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 1, true⟩,
    .plucker ⟨1, 0, 6, 7, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (307607) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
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
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (176582786893) 226750000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (709690549) 1000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (17894203) 25000000)))], #[⟨.relation (.fan (0, 1, 4) 5), [31, 11, 8], ⟨areaIndex (0, 1, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [6, 3, 8, 0, 31], ⟨areaIndex (0, 2, 5), true, ((mkRat (64477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 8, 1, 31], ⟨areaIndex (0, 3, 5), true, ((mkRat (66191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [13, 7, 15, 5, 34], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [16, 2, 12, 7, 35], ⟨areaIndex (0, 4, 8), true, ((mkRat (200037) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 11, 42, 3, 7, 10, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 40, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (157477) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [44, 41, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (28503) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [30, 44, 41, 3, 43, 12, 16], ⟨areaIndex (4, 5, 8), true, ((mkRat (60409) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [31, 11, 8, 3, 45, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (137263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [31, 11, 8, 3, 46, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (299069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 4, true⟩, [31, 11, 8, 3, 33, 35], ⟨areaIndex (3, 4, 5), false, ((mkRat (356559) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 5, false⟩, [37, 26, 23, 17, 50, 38], ⟨areaIndex (3, 5, 9), false, ((mkRat (77803) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [51, 29, 21, 18, 16, 47, 27], ⟨areaIndex (4, 6, 8), true, ((mkRat (124947) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 4, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 4, 8) false .box), ((mkRat (394577) 500000))⟩, ⟨.seed (.cost (2, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (22557383) 28343750))⟩⟩) ⟨areaIndex (3, 4, 8), areaIndex (2, 3, 8), areaIndex (2, 4, 8), (mkRat (20164) 15625)⟩, [16, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (125567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [10, 48, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (323263) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [44, 49, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (490353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 54, 30], ⟨areaIndex (0, 2, 4), true, ((mkRat (296859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [56, 3, 8, 54, 31], ⟨areaIndex (0, 2, 5), true, ((mkRat (14331) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 8, 55, 31], ⟨areaIndex (0, 3, 5), true, ((mkRat (306997) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 57, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (32931) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [44, 58, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (498281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [31, 11, 8, 3, 59, 56], ⟨areaIndex (0, 2, 5), true, ((mkRat (36177) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [31, 11, 8, 3, 60, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (308829) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [10, 61, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (82677) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [44, 62, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (500113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 63, 30], ⟨areaIndex (0, 2, 4), true, ((mkRat (303099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [65, 3, 8, 63, 31], ⟨areaIndex (0, 2, 5), true, ((mkRat (146473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 8, 64, 31], ⟨areaIndex (0, 3, 5), true, ((mkRat (77313) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 66, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (332473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [44, 67, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (62567) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [31, 11, 8, 3, 68, 65], ⟨areaIndex (0, 2, 5), true, ((mkRat (146881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [31, 11, 8, 3, 69, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (6187) 20000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [10, 70, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (332881) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [44, 71, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (250317) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 72, 30], ⟨areaIndex (0, 2, 4), true, ((mkRat (7623) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [74, 3, 8, 72, 31], ⟨areaIndex (0, 2, 5), true, ((mkRat (36849) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 8, 73, 31], ⟨areaIndex (0, 3, 5), true, ((mkRat (309373) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 75, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (83349) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [44, 76, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (500657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [31, 11, 8, 3, 77, 74], ⟨areaIndex (0, 2, 5), true, ((mkRat (29503) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [31, 11, 8, 3, 78, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (154689) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [10, 79, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (66703) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [44, 80, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (250331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 81, 30], ⟨areaIndex (0, 2, 4), true, ((mkRat (305451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [83, 3, 8, 81, 31], ⟨areaIndex (0, 2, 5), true, ((mkRat (29533) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 8, 82, 31], ⟨areaIndex (0, 3, 5), true, ((mkRat (309379) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 84, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (66733) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [44, 85, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (500663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [31, 11, 8, 3, 86, 83], ⟨areaIndex (0, 2, 5), true, ((mkRat (1477) 10000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [10, 88, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (3337) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 89, 30], ⟨areaIndex (0, 2, 4), true, ((mkRat (152803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [90, 3, 8, 89, 31], ⟨areaIndex (0, 2, 5), true, ((mkRat (4617) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 91, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (20859) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [31, 11, 8, 3, 92, 90], ⟨areaIndex (0, 2, 5), true, ((mkRat (73877) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [10, 93, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (166877) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 94, 30], ⟨areaIndex (0, 2, 4), true, ((mkRat (305651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [95, 3, 8, 94, 31], ⟨areaIndex (0, 2, 5), true, ((mkRat (147767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 96, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (333767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [31, 11, 8, 3, 97, 95], ⟨areaIndex (0, 2, 5), true, ((mkRat (14777) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [10, 98, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (33377) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 99, 30], ⟨areaIndex (0, 2, 4), true, ((mkRat (61133) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [100, 3, 8, 99, 31], ⟨areaIndex (0, 2, 5), true, ((mkRat (73887) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 101, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (166887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [31, 11, 8, 3, 102, 100], ⟨areaIndex (0, 2, 5), true, ((mkRat (5911) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [10, 103, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (13351) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 104, 30], ⟨areaIndex (0, 2, 4), true, ((mkRat (305669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [105, 3, 8, 104, 31], ⟨areaIndex (0, 2, 5), true, ((mkRat (2309) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 106, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (20861) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 107, 30], ⟨areaIndex (0, 2, 4), true, ((mkRat (30567) 100000))⟩⟩]⟩,
   ⟨[⟨.endpoint 108 (0, 2, 4) true, [((mkRat (-30567) 100000), []), (1, [1])]⟩,
    ⟨.endpoint 107 (0, 1, 2) false, [((mkRat (-20861) 62500), []), (1, [0, 1])]⟩,
    ⟨.endpoint 87 (0, 1, 3) false, [((mkRat (-500663) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 4 (0, 1, 7) false, [((mkRat (-347) 500), []), (1, [0, 8])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 53 (2, 4, 8) false, [((mkRat (-125567) 1000000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 15 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 16 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 25 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 39 (0, 1, 5) false, [((mkRat (108211) 500000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 106 (0, 2, 5) true, [((mkRat (-2309) 15625), []), (1, [1, 5])]⟩,
    ⟨.endpoint 11 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 52 (4, 6, 8) true, [((mkRat (-124947) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 23 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 17 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 26 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 24 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 18 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 8 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 9 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 19 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 13 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 22 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 14 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 20 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 28 (5, 6, 7) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 9]), (-1, [5, 6]), (1, [5, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 21 (3, 6, 9) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 12]), (-1, [6, 13]), (-1, [7]), (1, [7, 12]), (1, [13])]⟩],
    [⟨0, 1, true, ((mkRat (30567) 100000))⟩,
    ⟨1, 0, true, ((mkRat (20861) 62500))⟩,
    ⟨1, 1, true, ((mkRat (20861) 62500))⟩,
    ⟨2, 0, true, ((mkRat (500663) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (347) 500))⟩,
    ⟨3, 8, true, ((mkRat (347) 500))⟩,
    ⟨4, 3, true, ((mkRat (279) 1000))⟩,
    ⟨5, 10, true, ((mkRat (404567) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (239981) 500000))⟩,
    ⟨7, 10, true, ((mkRat (586607) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (628209) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (845811) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (38981) 125000))⟩,
    ⟨10, 5, true, ((mkRat (2309) 15625))⟩,
    ⟨11, 5, false, ((mkRat (768899) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (522) 625))⟩,
    ⟨13, 12, false, ((mkRat (54779) 62500))⟩,
    ⟨14, 13, false, ((mkRat (218787) 250000))⟩,
    ⟨15, 12, true, ((mkRat (30049) 62500))⟩,
    ⟨15, 13, true, ((mkRat (23587) 62500))⟩,
    ⟨16, 13, false, ((mkRat (827861) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (861687) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (3143) 15625))⟩,
    ⟨19, 4, false, ((mkRat (108211) 500000))⟩,
    ⟨19, 5, true, ((mkRat (231101) 500000))⟩,
    ⟨20, 7, true, ((mkRat (226909) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (114227) 250000))⟩,
    ⟨22, 2, false, ((mkRat (248261) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (99259) 125000))⟩,
    ⟨23, 11, true, ((mkRat (185237) 250000))⟩,
    ⟨24, 1, true, ((mkRat (74921) 200000))⟩,
    ⟨25, 1, false, ((mkRat (929921) 1000000))⟩,
    ⟨26, 10, false, ((mkRat (54779) 62500))⟩,
    ⟨8, 9, false, ((mkRat (844343) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (448383) 500000))⟩,
    ⟨28, 6, false, ((mkRat (438111) 500000))⟩,
    ⟨12, 7, false, ((mkRat (803869) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (259187) 500000))⟩,
    ⟨16, 13, false, ((mkRat (409667) 500000))⟩,
    ⟨17, 12, false, ((mkRat (847899) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (1537) 6250))⟩,
    ⟨29, 7, false, ((mkRat (189117) 250000))⟩,
    ⟨21, 13, true, ((mkRat (462521) 1000000))⟩,
    ⟨30, 6, false, ((mkRat (839937) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (795239) 1000000))⟩,
    ⟨23, 11, true, ((mkRat (46401) 62500))⟩,
    ⟨24, 2, true, ((mkRat (12501) 125000))⟩,
    ⟨25, 1, false, ((mkRat (464631) 500000))⟩,
    ⟨26, 10, false, ((mkRat (875057) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (48697) 100000))⟩,
    ⟨7, 10, true, ((mkRat (294501) 500000))⟩,
    ⟨8, 9, false, ((mkRat (33759) 40000))⟩,
    ⟨15, 12, true, ((mkRat (527069) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (817331) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (42317) 50000))⟩,
    ⟨18, 7, true, ((mkRat (133231) 500000))⟩,
    ⟨29, 7, false, ((mkRat (367921) 500000))⟩,
    ⟨21, 13, true, ((mkRat (29311) 62500))⟩,
    ⟨30, 6, false, ((mkRat (166939) 200000))⟩,
    ⟨22, 3, false, ((mkRat (49721) 125000))⟩,
    ⟨23, 8, true, ((mkRat (799553) 1000000))⟩,
    ⟨23, 11, true, ((mkRat (749791) 1000000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (166939) 200000)), ((mkRat (133231) 500000), (mkRat (367921) 500000)), ((mkRat (799553) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (42317) 50000)), ((mkRat (29311) 62500), (mkRat (817331) 1000000))]⟩⟩

def bittt_node_rmmpppppmStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-204236428929) 500000000000)),
    .box (0, 3, 6) true ((mkRat (-11847956921) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-12943139263) 50000000000)),
    .box (0, 4, 6) false ((mkRat (855900041) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-25245110349) 125000000000)),
    .box (0, 5, 7) false ((mkRat (-11681264891) 62500000000)),
    .box (0, 5, 8) false ((mkRat (-13953975601) 250000000000)),
    .box (0, 5, 9) false ((mkRat (-32580047) 488281250)),
    .box (1, 2, 9) true ((mkRat (-1050267991) 31250000000)),
    .box (1, 5, 8) true ((mkRat (60352331243) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (53258610939) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-16934482221) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-247398574409) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-217698911947) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-25059056333) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-106833072071) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-11187918601) 62500000000)),
    .box (3, 5, 9) false ((mkRat (18319607927) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-24229484987) 200000000000)),
    .box (4, 5, 9) true ((mkRat (-504063063) 8000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 1, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (252201753) 1000000000)),
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (674778069) 1000000000)),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 3, 5, 9⟩ ((0, 7, 9), true),
    .plucker ⟨7, 0, 5, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true)],
   ⟨[(.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (112656214819) 125000000000))),
    (.floor (0, 3, 5) true, ((mkRat (204236428929) 500000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (49721) 125000))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (875057) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (121512221) 125000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (86413537) 100000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (37385495437) 62500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (536400207) 1000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (674778069) 1000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (241587969) 500000000)))], #[⟨.relation (.fan (0, 4, 7) 6), [36, 24, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (61517) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 27, 30], ⟨areaIndex (4, 5, 9), false, ((mkRat (37147) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [8, 1, 6, 2, 32], ⟨areaIndex (0, 5, 7), true, ((mkRat (8113) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [11, 2, 14, 0, 34], ⟨areaIndex (1, 4, 7), true, ((mkRat (103409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 7⟩), [24, 0, 44, 7, 36], ⟨areaIndex (1, 4, 6), true, ((mkRat (12651) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [18, 8, 27, 4, 38], ⟨areaIndex (0, 4, 9), true, ((mkRat (276581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [19, 43, 5, 28, 39], ⟨areaIndex (0, 5, 6), true, ((mkRat (101023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 7⟩), [18, 30, 20, 27, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (23283) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 30, 6, 48, 5, 27, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (6929) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [45, 41, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (98587) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [16, 4, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (158057) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [50, 13, 47, 1, 46, 12, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (114647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [36, 24, 9, 7, 32, 33], ⟨areaIndex (0, 1, 6), false, ((mkRat (612321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [38, 27, 48, 18, 5, 6, 43], ⟨areaIndex (0, 5, 9), true, ((mkRat (46959) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 3, false⟩, [40, 30, 27, 52, 4, 5, 51], ⟨areaIndex (0, 3, 9), true, ((mkRat (89303) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 4, false⟩, [40, 30, 27, 52, 6, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (32099) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 5, false⟩, [40, 30, 27, 52, 37, 39], ⟨areaIndex (3, 5, 9), false, ((mkRat (265077) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [19, 54, 5, 29, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (26151) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [18, 49, 27, 55, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (24201) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 30, 6, 59, 5, 27, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (222441) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [18, 4, 56], ⟨areaIndex (0, 3, 9), true, ((mkRat (96133) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [53, 13, 58, 1, 46, 12, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (60441) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [27, 62, 30], ⟨areaIndex (4, 5, 7), true, ((mkRat (153441) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [18, 60, 27, 61, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (63659) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 30, 6, 64, 5, 27, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (223423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [18, 65, 27, 61, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (15937) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 30, 6, 66, 5, 27, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (223451) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [18, 66, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (39187) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [18, 67, 27, 61, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (127501) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [68, 4, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (35061) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [18, 69, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (313501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [70, 6, 5, 8, 35], ⟨areaIndex (0, 5, 7), true, ((mkRat (325159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [71, 4, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (70123) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [36, 24, 9, 7, 73, 71], ⟨areaIndex (3, 6, 7), true, ((mkRat (146941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [38, 27, 69, 18, 5, 6, 72], ⟨areaIndex (0, 5, 9), true, ((mkRat (187947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 5, true⟩, [57, 29, 21, 19, 5, 75], ⟨areaIndex (0, 5, 6), true, ((mkRat (6539) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [13, 1, 76], ⟨areaIndex (0, 1, 6), true, ((mkRat (4541) 15625))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 8 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 15 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 22 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 71 (3, 4, 7) false, [((mkRat (-1313501) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 17 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 26 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 10 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 74 (3, 6, 7) false, [((mkRat (-146941) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 77 (0, 1, 6) false, [((mkRat (-4541) 15625), []), (1, [0, 6])]⟩,
    ⟨.endpoint 69 (3, 7, 9) true, [((mkRat (-127501) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 18 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 27 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 19 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 28 (5, 6, 7) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 9]), (-1, [5, 6]), (1, [5, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 6 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 61 (0, 3, 9) true, [((mkRat (-96133) 200000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 41 (0, 4, 6) false, [((mkRat (61517) 125000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 63 (4, 5, 7) true, [((mkRat (-153441) 500000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 24 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 30 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 7, 4, 1) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [0, 3]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 31 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 23 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.relation (.quad (1, 6, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 9]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩],
    [⟨0, 2, true, ((mkRat (100079) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (103733) 125000))⟩,
    ⟨2, 0, true, ((mkRat (701413) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (914789) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (874983) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (534893) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (589027) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (210989) 250000))⟩,
    ⟨8, 5, false, ((mkRat (191549) 250000))⟩,
    ⟨9, 6, false, ((mkRat (401233) 500000))⟩,
    ⟨10, 6, true, ((mkRat (4541) 15625))⟩,
    ⟨11, 12, false, ((mkRat (4143) 5000))⟩,
    ⟨12, 12, true, ((mkRat (528693) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (816973) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (7037) 25000))⟩,
    ⟨15, 7, false, ((mkRat (144897) 200000))⟩,
    ⟨16, 4, false, ((mkRat (211769) 1000000))⟩,
    ⟨16, 5, true, ((mkRat (467609) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (66697) 125000))⟩,
    ⟨18, 6, false, ((mkRat (780313) 1000000))⟩,
    ⟨19, 5, false, ((mkRat (3629) 5000))⟩,
    ⟨20, 7, false, ((mkRat (38717) 62500))⟩,
    ⟨21, 13, true, ((mkRat (120493) 200000))⟩,
    ⟨22, 3, false, ((mkRat (397721) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (167399) 200000))⟩,
    ⟨24, 5, false, ((mkRat (86591) 125000))⟩,
    ⟨25, 11, true, ((mkRat (374941) 500000))⟩,
    ⟨0, 2, true, ((mkRat (50831) 500000))⟩,
    ⟨1, 8, true, ((mkRat (168647) 200000))⟩,
    ⟨2, 0, true, ((mkRat (87687) 125000))⟩,
    ⟨3, 1, false, ((mkRat (909213) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (874713) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (134119) 250000))⟩,
    ⟨6, 10, true, ((mkRat (589573) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (168777) 200000))⟩,
    ⟨11, 12, false, ((mkRat (414109) 500000))⟩,
    ⟨26, 11, true, ((mkRat (751341) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (26471) 50000))⟩,
    ⟨13, 13, false, ((mkRat (816791) 1000000))⟩,
    ⟨27, 12, false, ((mkRat (826631) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (146417) 500000))⟩,
    ⟨16, 4, false, ((mkRat (182513) 1000000))⟩,
    ⟨16, 5, true, ((mkRat (29229) 62500))⟩,
    ⟨18, 6, false, ((mkRat (369257) 500000))⟩,
    ⟨20, 7, false, ((mkRat (38699) 62500))⟩,
    ⟨21, 13, true, ((mkRat (60331) 100000))⟩,
    ⟨22, 3, false, ((mkRat (19833) 50000))⟩,
    ⟨24, 5, false, ((mkRat (345877) 500000))⟩,
    ⟨28, 7, false, ((mkRat (61643) 100000))⟩,
    ⟨25, 11, true, ((mkRat (46971) 62500))⟩,
    ⟨0, 2, true, ((mkRat (51143) 500000))⟩,
    ⟨1, 8, true, ((mkRat (210919) 250000))⟩,
    ⟨2, 0, true, ((mkRat (703373) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (909019) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (218649) 250000))⟩,
    ⟨5, 9, true, ((mkRat (5371) 10000))⟩,
    ⟨6, 10, true, ((mkRat (589789) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (421927) 500000))⟩,
    ⟨26, 11, true, ((mkRat (188093) 250000))⟩,
    ⟨12, 12, true, ((mkRat (26487) 50000))⟩,
    ⟨13, 13, false, ((mkRat (816711) 1000000))⟩,
    ⟨27, 12, false, ((mkRat (165283) 200000))⟩,
    ⟨14, 7, true, ((mkRat (310159) 1000000))⟩,
    ⟨16, 4, false, ((mkRat (11337) 62500))⟩,
    ⟨16, 5, true, ((mkRat (93783) 200000))⟩,
    ⟨18, 6, false, ((mkRat (14733) 20000))⟩,
    ⟨21, 13, true, ((mkRat (604283) 1000000))⟩,
    ⟨22, 3, false, ((mkRat (4953) 12500))⟩,
    ⟨24, 5, false, ((mkRat (69137) 100000))⟩,
    ⟨28, 7, false, ((mkRat (153823) 250000))⟩],
    [((mkRat (703373) 1000000), 1), ((mkRat (74921) 200000), (mkRat (909019) 1000000)), ((mkRat (51143) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (4953) 12500)), ((mkRat (93) 1000), (mkRat (11337) 62500)), ((mkRat (93783) 200000), (mkRat (69137) 100000)), ((mkRat (4541) 15625), (mkRat (14733) 20000)), ((mkRat (310159) 1000000), (mkRat (153823) 250000)), ((mkRat (210919) 250000), 1), ((mkRat (5371) 10000), (mkRat (421927) 500000)), ((mkRat (589789) 1000000), (mkRat (218649) 250000)), ((mkRat (188093) 250000), 1), ((mkRat (26487) 50000), (mkRat (165283) 200000)), ((mkRat (604283) 1000000), (mkRat (816711) 1000000))]⟩⟩

def bittt_node_rmmpppppmStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmpppppmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmpppppmStage0SignData1 : List SignStep := (bittt_node_rmmpppppmStage0.signs.drop 0).take 8
def bittt_node_rmmpppppmStage0Facts1 : List SFact := bittt_node_rmmpppppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmStage0Facts0
theorem bittt_node_rmmpppppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts0 bittt_node_rmmpppppmStage0SignData1 = some bittt_node_rmmpppppmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmpppppmStage0SignData2 : List SignStep := (bittt_node_rmmpppppmStage0.signs.drop 8).take 8
def bittt_node_rmmpppppmStage0Facts2 : List SFact := bittt_node_rmmpppppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmStage0Facts1
theorem bittt_node_rmmpppppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts1 bittt_node_rmmpppppmStage0SignData2 = some bittt_node_rmmpppppmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmpppppmStage0SignData3 : List SignStep := (bittt_node_rmmpppppmStage0.signs.drop 16).take 8
def bittt_node_rmmpppppmStage0Facts3 : List SFact := bittt_node_rmmpppppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmStage0Facts2
theorem bittt_node_rmmpppppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts2 bittt_node_rmmpppppmStage0SignData3 = some bittt_node_rmmpppppmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmpppppmStage0SignData4 : List SignStep := (bittt_node_rmmpppppmStage0.signs.drop 24).take 8
def bittt_node_rmmpppppmStage0Facts4 : List SFact := bittt_node_rmmpppppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmStage0Facts3
theorem bittt_node_rmmpppppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts3 bittt_node_rmmpppppmStage0SignData4 = some bittt_node_rmmpppppmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmpppppmStage0SignData5 : List SignStep := (bittt_node_rmmpppppmStage0.signs.drop 32).take 2
def bittt_node_rmmpppppmStage0Facts5 : List SFact := bittt_node_rmmpppppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmStage0Facts4
theorem bittt_node_rmmpppppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts4 bittt_node_rmmpppppmStage0SignData5 = some bittt_node_rmmpppppmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmpppppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts0 bittt_node_rmmpppppmStage0.signs = some bittt_node_rmmpppppmStage0Facts5 := by
  let chunks := bittt_node_rmmpppppmStage0SignData1 ++ (bittt_node_rmmpppppmStage0SignData2 ++ (bittt_node_rmmpppppmStage0SignData3 ++ (bittt_node_rmmpppppmStage0SignData4 ++ (bittt_node_rmmpppppmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmpppppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts0 steps = some bittt_node_rmmpppppmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmpppppmStage0Signs1_checked (replaySigns_compose bittt_node_rmmpppppmStage0Signs2_checked (replaySigns_compose bittt_node_rmmpppppmStage0Signs3_checked (replaySigns_compose bittt_node_rmmpppppmStage0Signs4_checked (bittt_node_rmmpppppmStage0Signs5_checked)))))

theorem bittt_node_rmmpppppmStage0Seeds0_checked :
    (listSlice bittt_node_rmmpppppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage0Seeds1_checked :
    (listSlice bittt_node_rmmpppppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage0Seeds2_checked :
    (listSlice bittt_node_rmmpppppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage0Seeds3_checked :
    (listSlice bittt_node_rmmpppppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage0Seeds4_checked :
    (listSlice bittt_node_rmmpppppmStage0.area.seeds (32,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage0Seeds_checked : bittt_node_rmmpppppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppmStage0Seeds0_checked, bittt_node_rmmpppppmStage0Seeds1_checked, bittt_node_rmmpppppmStage0Seeds2_checked, bittt_node_rmmpppppmStage0Seeds3_checked, bittt_node_rmmpppppmStage0Seeds4_checked]

def bittt_node_rmmpppppmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (307607) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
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
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨134, false, ((mkRat (176582786893) 226750000000))⟩,
    ⟨238, false, ((mkRat (709690549) 1000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨357, false, ((mkRat (17894203) 25000000))⟩,
    ⟨15, false, ((mkRat (108211) 500000))⟩,
    ⟨25, true, ((mkRat (64477) 500000))⟩,
    ⟨35, true, ((mkRat (66191) 250000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨48, true, ((mkRat (200037) 1000000))⟩,
    ⟨135, true, ((mkRat (24571) 250000))⟩,
    ⟨12, true, ((mkRat (157477) 500000))⟩,
    ⟨13, true, ((mkRat (28503) 62500))⟩,
    ⟨458, true, ((mkRat (60409) 500000))⟩,
    ⟨25, true, ((mkRat (137263) 1000000))⟩,
    ⟨35, true, ((mkRat (299069) 1000000))⟩,
    ⟨345, false, ((mkRat (356559) 500000))⟩,
    ⟨359, false, ((mkRat (77803) 125000))⟩,
    ⟨468, true, ((mkRat (124947) 1000000))⟩,
    ⟨248, true, ((mkRat (125567) 1000000))⟩,
    ⟨12, true, ((mkRat (323263) 1000000))⟩,
    ⟨13, true, ((mkRat (490353) 1000000))⟩,
    ⟨24, true, ((mkRat (296859) 1000000))⟩,
    ⟨25, true, ((mkRat (14331) 100000))⟩,
    ⟨35, true, ((mkRat (306997) 1000000))⟩,
    ⟨12, true, ((mkRat (32931) 100000))⟩,
    ⟨13, true, ((mkRat (498281) 1000000))⟩,
    ⟨25, true, ((mkRat (36177) 250000))⟩,
    ⟨35, true, ((mkRat (308829) 1000000))⟩,
    ⟨12, true, ((mkRat (82677) 250000))⟩,
    ⟨13, true, ((mkRat (500113) 1000000))⟩,
    ⟨24, true, ((mkRat (303099) 1000000))⟩,
    ⟨25, true, ((mkRat (146473) 1000000))⟩,
    ⟨35, true, ((mkRat (77313) 250000))⟩,
    ⟨12, true, ((mkRat (332473) 1000000))⟩,
    ⟨13, true, ((mkRat (62567) 125000))⟩,
    ⟨25, true, ((mkRat (146881) 1000000))⟩,
    ⟨35, true, ((mkRat (6187) 20000))⟩,
    ⟨12, true, ((mkRat (332881) 1000000))⟩,
    ⟨13, true, ((mkRat (250317) 500000))⟩,
    ⟨24, true, ((mkRat (7623) 25000))⟩,
    ⟨25, true, ((mkRat (36849) 250000))⟩,
    ⟨35, true, ((mkRat (309373) 1000000))⟩,
    ⟨12, true, ((mkRat (83349) 250000))⟩,
    ⟨13, true, ((mkRat (500657) 1000000))⟩,
    ⟨25, true, ((mkRat (29503) 200000))⟩,
    ⟨35, true, ((mkRat (154689) 500000))⟩,
    ⟨12, true, ((mkRat (66703) 200000))⟩,
    ⟨13, true, ((mkRat (250331) 500000))⟩,
    ⟨24, true, ((mkRat (305451) 1000000))⟩,
    ⟨25, true, ((mkRat (29533) 200000))⟩,
    ⟨35, true, ((mkRat (309379) 1000000))⟩,
    ⟨12, true, ((mkRat (66733) 200000))⟩,
    ⟨13, true, ((mkRat (500663) 1000000))⟩,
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
theorem bittt_node_rmmpppppmStage0Records_eq : bittt_node_rmmpppppmStage0Records = bittt_node_rmmpppppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpppppmStage0Area0_checked :
    bittt_node_rmmpppppmStage0.area.checkSlice .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 bittt_node_rmmpppppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage0Area1_checked :
    bittt_node_rmmpppppmStage0.area.checkSlice .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 bittt_node_rmmpppppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage0Area2_checked :
    bittt_node_rmmpppppmStage0.area.checkSlice .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 bittt_node_rmmpppppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage0Area3_checked :
    bittt_node_rmmpppppmStage0.area.checkSlice .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 bittt_node_rmmpppppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage0Area4_checked :
    bittt_node_rmmpppppmStage0.area.checkSlice .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 bittt_node_rmmpppppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage0Area5_checked :
    bittt_node_rmmpppppmStage0.area.checkSlice .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 bittt_node_rmmpppppmStage0Records (60,10) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage0Area_checked :
    bittt_node_rmmpppppmStage0.area.check .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpppppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 10)] bittt_node_rmmpppppmStage0Records_eq (by decide +kernel) bittt_node_rmmpppppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppmStage0Area0_checked, bittt_node_rmmpppppmStage0Area1_checked, bittt_node_rmmpppppmStage0Area2_checked, bittt_node_rmmpppppmStage0Area3_checked, bittt_node_rmmpppppmStage0Area4_checked, bittt_node_rmmpppppmStage0Area5_checked]

theorem bittt_node_rmmpppppmStage0Factors0_checked :
    (listSlice bittt_node_rmmpppppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 bittt_node_rmmpppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage0Factors1_checked :
    (listSlice bittt_node_rmmpppppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 bittt_node_rmmpppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage0Factors2_checked :
    (listSlice bittt_node_rmmpppppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 bittt_node_rmmpppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage0Factors3_checked :
    (listSlice bittt_node_rmmpppppmStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 bittt_node_rmmpppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage0Factors_checked : bittt_node_rmmpppppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 bittt_node_rmmpppppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppmStage0Factors0_checked, bittt_node_rmmpppppmStage0Factors1_checked, bittt_node_rmmpppppmStage0Factors2_checked, bittt_node_rmmpppppmStage0Factors3_checked]

def bittt_node_rmmpppppmStage0CutData1 : List Cut := (bittt_node_rmmpppppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmpppppmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmpppppmStage0Cut1_checked : fastRefineBox (bittt_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0CutData1 = some bittt_node_rmmpppppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmpppppmStage0CutData2 : List Cut := (bittt_node_rmmpppppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmpppppmStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (347) 500), 1), ((mkRat (239981) 500000), (mkRat (11027) 12500)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmpppppmStage0Cut2_checked : fastRefineBox (bittt_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage0CutBox1 bittt_node_rmmpppppmStage0CutData2 = some bittt_node_rmmpppppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmpppppmStage0CutData3 : List Cut := (bittt_node_rmmpppppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmpppppmStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (38981) 125000)), ((mkRat (2309) 15625), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (347) 500), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmpppppmStage0Cut3_checked : fastRefineBox (bittt_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage0CutBox2 bittt_node_rmmpppppmStage0CutData3 = some bittt_node_rmmpppppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmpppppmStage0CutData4 : List Cut := (bittt_node_rmmpppppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmpppppmStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (38981) 125000)), ((mkRat (2309) 15625), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (522) 625)), ((mkRat (347) 500), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (30049) 62500), (mkRat (54779) 62500)), ((mkRat (23587) 62500), (mkRat (218787) 250000))]
theorem bittt_node_rmmpppppmStage0Cut4_checked : fastRefineBox (bittt_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage0CutBox3 bittt_node_rmmpppppmStage0CutData4 = some bittt_node_rmmpppppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmpppppmStage0CutData5 : List Cut := (bittt_node_rmmpppppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmpppppmStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (3143) 15625), (mkRat (522) 625)), ((mkRat (347) 500), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (827861) 1000000))]
theorem bittt_node_rmmpppppmStage0Cut5_checked : fastRefineBox (bittt_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage0CutBox4 bittt_node_rmmpppppmStage0CutData5 = some bittt_node_rmmpppppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmpppppmStage0CutData6 : List Cut := (bittt_node_rmmpppppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmpppppmStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (226909) 1000000), (mkRat (522) 625)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (185237) 250000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (114227) 250000), (mkRat (827861) 1000000))]
theorem bittt_node_rmmpppppmStage0Cut6_checked : fastRefineBox (bittt_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage0CutBox5 bittt_node_rmmpppppmStage0CutData6 = some bittt_node_rmmpppppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmpppppmStage0CutData7 : List Cut := (bittt_node_rmmpppppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmpppppmStage0CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (74921) 200000), (mkRat (929921) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (448383) 500000)), ((mkRat (226909) 1000000), (mkRat (522) 625)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (114227) 250000), (mkRat (827861) 1000000))]
theorem bittt_node_rmmpppppmStage0Cut7_checked : fastRefineBox (bittt_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage0CutBox6 bittt_node_rmmpppppmStage0CutData7 = some bittt_node_rmmpppppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmpppppmStage0CutData8 : List Cut := (bittt_node_rmmpppppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmpppppmStage0CutBox8 : Box := [((mkRat (347) 500), 1), ((mkRat (74921) 200000), (mkRat (929921) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (438111) 500000)), ((mkRat (226909) 1000000), (mkRat (803869) 1000000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (259187) 500000), (mkRat (847899) 1000000)), ((mkRat (114227) 250000), (mkRat (409667) 500000))]
theorem bittt_node_rmmpppppmStage0Cut8_checked : fastRefineBox (bittt_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage0CutBox7 bittt_node_rmmpppppmStage0CutData8 = some bittt_node_rmmpppppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmpppppmStage0CutData9 : List Cut := (bittt_node_rmmpppppmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmpppppmStage0CutBox9 : Box := [((mkRat (347) 500), 1), ((mkRat (74921) 200000), (mkRat (929921) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (839937) 1000000)), ((mkRat (1537) 6250), (mkRat (189117) 250000)), ((mkRat (795239) 1000000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (259187) 500000), (mkRat (847899) 1000000)), ((mkRat (462521) 1000000), (mkRat (409667) 500000))]
theorem bittt_node_rmmpppppmStage0Cut9_checked : fastRefineBox (bittt_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage0CutBox8 bittt_node_rmmpppppmStage0CutData9 = some bittt_node_rmmpppppmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmpppppmStage0CutData10 : List Cut := (bittt_node_rmmpppppmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmpppppmStage0CutBox10 : Box := [((mkRat (347) 500), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (839937) 1000000)), ((mkRat (1537) 6250), (mkRat (189117) 250000)), ((mkRat (795239) 1000000), 1), ((mkRat (48697) 100000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (875057) 1000000)), ((mkRat (46401) 62500), 1), ((mkRat (259187) 500000), (mkRat (847899) 1000000)), ((mkRat (462521) 1000000), (mkRat (409667) 500000))]
theorem bittt_node_rmmpppppmStage0Cut10_checked : fastRefineBox (bittt_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage0CutBox9 bittt_node_rmmpppppmStage0CutData10 = some bittt_node_rmmpppppmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmpppppmStage0CutData11 : List Cut := (bittt_node_rmmpppppmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmpppppmStage0CutBox11 : Box := [((mkRat (347) 500), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (839937) 1000000)), ((mkRat (1537) 6250), (mkRat (189117) 250000)), ((mkRat (795239) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (46401) 62500), 1), ((mkRat (527069) 1000000), (mkRat (42317) 50000)), ((mkRat (462521) 1000000), (mkRat (817331) 1000000))]
theorem bittt_node_rmmpppppmStage0Cut11_checked : fastRefineBox (bittt_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage0CutBox10 bittt_node_rmmpppppmStage0CutData11 = some bittt_node_rmmpppppmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmpppppmStage0CutData12 : List Cut := (bittt_node_rmmpppppmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmpppppmStage0CutBox12 : Box := [((mkRat (347) 500), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (166939) 200000)), ((mkRat (133231) 500000), (mkRat (367921) 500000)), ((mkRat (795239) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (46401) 62500), 1), ((mkRat (527069) 1000000), (mkRat (42317) 50000)), ((mkRat (29311) 62500), (mkRat (817331) 1000000))]
theorem bittt_node_rmmpppppmStage0Cut12_checked : fastRefineBox (bittt_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage0CutBox11 bittt_node_rmmpppppmStage0CutData12 = some bittt_node_rmmpppppmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmpppppmStage0CutData13 : List Cut := (bittt_node_rmmpppppmStage0.coordinate.updates.drop 60).take 2
def bittt_node_rmmpppppmStage0CutBox13 : Box := [((mkRat (347) 500), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (166939) 200000)), ((mkRat (133231) 500000), (mkRat (367921) 500000)), ((mkRat (799553) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (42317) 50000)), ((mkRat (29311) 62500), (mkRat (817331) 1000000))]
theorem bittt_node_rmmpppppmStage0Cut13_checked : fastRefineBox (bittt_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage0CutBox12 bittt_node_rmmpppppmStage0CutData13 = some bittt_node_rmmpppppmStage0CutBox13 := by
  decide +kernel

theorem bittt_node_rmmpppppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0.coordinate.updates = some bittt_node_rmmpppppmStage0.coordinate.final := by
  let chunks := bittt_node_rmmpppppmStage0CutData1 ++ (bittt_node_rmmpppppmStage0CutData2 ++ (bittt_node_rmmpppppmStage0CutData3 ++ (bittt_node_rmmpppppmStage0CutData4 ++ (bittt_node_rmmpppppmStage0CutData5 ++ (bittt_node_rmmpppppmStage0CutData6 ++ (bittt_node_rmmpppppmStage0CutData7 ++ (bittt_node_rmmpppppmStage0CutData8 ++ (bittt_node_rmmpppppmStage0CutData9 ++ (bittt_node_rmmpppppmStage0CutData10 ++ (bittt_node_rmmpppppmStage0CutData11 ++ (bittt_node_rmmpppppmStage0CutData12 ++ (bittt_node_rmmpppppmStage0CutData13))))))))))))
  have hUpdates : chunks = bittt_node_rmmpppppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmpppppmStage0CutBox13 = bittt_node_rmmpppppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage0Input updates = some bittt_node_rmmpppppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmpppppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmpppppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmpppppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmpppppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmpppppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmpppppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmpppppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmpppppmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmpppppmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmpppppmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmpppppmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmpppppmStage0Cut12_checked (bittt_node_rmmpppppmStage0Cut13_checked))))))))))))))

theorem bittt_node_rmmpppppmStage0Coordinate_checked :
    bittt_node_rmmpppppmStage0.coordinate.check .bittt bittt_node_rmmpppppmStage0Input bittt_node_rmmpppppmStage0Facts5 bittt_node_rmmpppppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmpppppmStage0Factors_checked bittt_node_rmmpppppmStage0Cuts_checked

theorem bittt_node_rmmpppppmStage0_checked : bittt_node_rmmpppppmStage0.check .bittt bittt_node_rmmpppppmStage0Input (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmpppppmStage0Signs_checked bittt_node_rmmpppppmStage0Area_checked (bittt_node_rmmpppppmStage0Records_eq ▸ bittt_node_rmmpppppmStage0Coordinate_checked)

def bittt_node_rmmpppppmStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (166939) 200000)), ((mkRat (133231) 500000), (mkRat (367921) 500000)), ((mkRat (799553) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (42317) 50000)), ((mkRat (29311) 62500), (mkRat (817331) 1000000))]

def bittt_node_rmmpppppmStage1Facts0 : List SFact := (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmpppppmStage1SignData1 : List SignStep := (bittt_node_rmmpppppmStage1.signs.drop 0).take 8
def bittt_node_rmmpppppmStage1Facts1 : List SFact := bittt_node_rmmpppppmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmStage1Facts0
theorem bittt_node_rmmpppppmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts0 bittt_node_rmmpppppmStage1SignData1 = some bittt_node_rmmpppppmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmpppppmStage1SignData2 : List SignStep := (bittt_node_rmmpppppmStage1.signs.drop 8).take 8
def bittt_node_rmmpppppmStage1Facts2 : List SFact := bittt_node_rmmpppppmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmStage1Facts1
theorem bittt_node_rmmpppppmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts1 bittt_node_rmmpppppmStage1SignData2 = some bittt_node_rmmpppppmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmpppppmStage1SignData3 : List SignStep := (bittt_node_rmmpppppmStage1.signs.drop 16).take 8
def bittt_node_rmmpppppmStage1Facts3 : List SFact := bittt_node_rmmpppppmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmStage1Facts2
theorem bittt_node_rmmpppppmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts2 bittt_node_rmmpppppmStage1SignData3 = some bittt_node_rmmpppppmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmpppppmStage1SignData4 : List SignStep := (bittt_node_rmmpppppmStage1.signs.drop 24).take 8
def bittt_node_rmmpppppmStage1Facts4 : List SFact := bittt_node_rmmpppppmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmStage1Facts3
theorem bittt_node_rmmpppppmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts3 bittt_node_rmmpppppmStage1SignData4 = some bittt_node_rmmpppppmStage1Facts4 := by
  decide +kernel

def bittt_node_rmmpppppmStage1SignData5 : List SignStep := (bittt_node_rmmpppppmStage1.signs.drop 32).take 7
def bittt_node_rmmpppppmStage1Facts5 : List SFact := bittt_node_rmmpppppmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppmStage1Facts4
theorem bittt_node_rmmpppppmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts4 bittt_node_rmmpppppmStage1SignData5 = some bittt_node_rmmpppppmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmpppppmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts0 bittt_node_rmmpppppmStage1.signs = some bittt_node_rmmpppppmStage1Facts5 := by
  let chunks := bittt_node_rmmpppppmStage1SignData1 ++ (bittt_node_rmmpppppmStage1SignData2 ++ (bittt_node_rmmpppppmStage1SignData3 ++ (bittt_node_rmmpppppmStage1SignData4 ++ (bittt_node_rmmpppppmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmpppppmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts0 steps = some bittt_node_rmmpppppmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmpppppmStage1Signs1_checked (replaySigns_compose bittt_node_rmmpppppmStage1Signs2_checked (replaySigns_compose bittt_node_rmmpppppmStage1Signs3_checked (replaySigns_compose bittt_node_rmmpppppmStage1Signs4_checked (bittt_node_rmmpppppmStage1Signs5_checked)))))

theorem bittt_node_rmmpppppmStage1Seeds0_checked :
    (listSlice bittt_node_rmmpppppmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage1Seeds1_checked :
    (listSlice bittt_node_rmmpppppmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage1Seeds2_checked :
    (listSlice bittt_node_rmmpppppmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage1Seeds3_checked :
    (listSlice bittt_node_rmmpppppmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage1Seeds4_checked :
    (listSlice bittt_node_rmmpppppmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage1Seeds5_checked :
    (listSlice bittt_node_rmmpppppmStage1.area.seeds (40,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage1Seeds_checked : bittt_node_rmmpppppmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppmStage1Seeds0_checked, bittt_node_rmmpppppmStage1Seeds1_checked, bittt_node_rmmpppppmStage1Seeds2_checked, bittt_node_rmmpppppmStage1Seeds3_checked, bittt_node_rmmpppppmStage1Seeds4_checked, bittt_node_rmmpppppmStage1Seeds5_checked]

def bittt_node_rmmpppppmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (112656214819) 125000000000))⟩,
    ⟨35, true, ((mkRat (204236428929) 500000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (49721) 125000))⟩,
    ⟨17, false, (1)⟩,
    ⟨18, false, ((mkRat (875057) 1000000))⟩,
    ⟨34, false, ((mkRat (121512221) 125000000))⟩,
    ⟨47, false, ((mkRat (86413537) 100000000))⟩,
    ⟨345, false, ((mkRat (37385495437) 62500000000))⟩,
    ⟨347, false, ((mkRat (536400207) 1000000000))⟩,
    ⟨357, false, ((mkRat (674778069) 1000000000))⟩,
    ⟨457, false, ((mkRat (241587969) 500000000))⟩,
    ⟨46, false, ((mkRat (61517) 125000))⟩,
    ⟨459, false, ((mkRat (37147) 125000))⟩,
    ⟨57, true, ((mkRat (8113) 25000))⟩,
    ⟨147, true, ((mkRat (103409) 1000000))⟩,
    ⟨146, true, ((mkRat (12651) 125000))⟩,
    ⟨49, true, ((mkRat (276581) 1000000))⟩,
    ⟨56, true, ((mkRat (101023) 1000000))⟩,
    ⟨379, true, ((mkRat (23283) 200000))⟩,
    ⟨79, true, ((mkRat (6929) 31250))⟩,
    ⟨16, false, ((mkRat (98587) 125000))⟩,
    ⟨37, true, ((mkRat (158057) 500000))⟩,
    ⟨459, true, ((mkRat (114647) 1000000))⟩,
    ⟨16, false, ((mkRat (612321) 1000000))⟩,
    ⟨59, true, ((mkRat (46959) 250000))⟩,
    ⟨39, true, ((mkRat (89303) 200000))⟩,
    ⟨49, false, ((mkRat (32099) 62500))⟩,
    ⟨359, false, ((mkRat (265077) 500000))⟩,
    ⟨56, true, ((mkRat (26151) 250000))⟩,
    ⟨379, true, ((mkRat (24201) 200000))⟩,
    ⟨79, true, ((mkRat (222441) 1000000))⟩,
    ⟨39, true, ((mkRat (96133) 200000))⟩,
    ⟨459, true, ((mkRat (60441) 500000))⟩,
    ⟨457, true, ((mkRat (153441) 500000))⟩,
    ⟨379, true, ((mkRat (63659) 500000))⟩,
    ⟨79, true, ((mkRat (223423) 1000000))⟩,
    ⟨379, true, ((mkRat (15937) 125000))⟩,
    ⟨79, true, ((mkRat (223451) 1000000))⟩,
    ⟨347, true, ((mkRat (39187) 125000))⟩,
    ⟨379, true, ((mkRat (127501) 1000000))⟩,
    ⟨37, true, ((mkRat (35061) 100000))⟩,
    ⟨347, true, ((mkRat (313501) 1000000))⟩,
    ⟨57, true, ((mkRat (325159) 1000000))⟩,
    ⟨37, true, ((mkRat (70123) 200000))⟩,
    ⟨367, true, ((mkRat (146941) 1000000))⟩,
    ⟨59, true, ((mkRat (187947) 1000000))⟩,
    ⟨56, true, ((mkRat (6539) 62500))⟩,
    ⟨16, true, ((mkRat (4541) 15625))⟩]
theorem bittt_node_rmmpppppmStage1Records_eq : bittt_node_rmmpppppmStage1Records = bittt_node_rmmpppppmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpppppmStage1Area0_checked :
    bittt_node_rmmpppppmStage1.area.checkSlice .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 bittt_node_rmmpppppmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage1Area1_checked :
    bittt_node_rmmpppppmStage1.area.checkSlice .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 bittt_node_rmmpppppmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage1Area2_checked :
    bittt_node_rmmpppppmStage1.area.checkSlice .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 bittt_node_rmmpppppmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage1Area3_checked :
    bittt_node_rmmpppppmStage1.area.checkSlice .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 bittt_node_rmmpppppmStage1Records (36,1) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage1Area_checked :
    bittt_node_rmmpppppmStage1.area.check .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpppppmStage1Records [(0, 12), (12, 12), (24, 12), (36, 1)] bittt_node_rmmpppppmStage1Records_eq (by decide +kernel) bittt_node_rmmpppppmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppmStage1Area0_checked, bittt_node_rmmpppppmStage1Area1_checked, bittt_node_rmmpppppmStage1Area2_checked, bittt_node_rmmpppppmStage1Area3_checked]

theorem bittt_node_rmmpppppmStage1Factors0_checked :
    (listSlice bittt_node_rmmpppppmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 bittt_node_rmmpppppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage1Factors1_checked :
    (listSlice bittt_node_rmmpppppmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 bittt_node_rmmpppppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage1Factors2_checked :
    (listSlice bittt_node_rmmpppppmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 bittt_node_rmmpppppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage1Factors3_checked :
    (listSlice bittt_node_rmmpppppmStage1.coordinate.factors (24,5)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 bittt_node_rmmpppppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppmStage1Factors_checked : bittt_node_rmmpppppmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 bittt_node_rmmpppppmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppmStage1Factors0_checked, bittt_node_rmmpppppmStage1Factors1_checked, bittt_node_rmmpppppmStage1Factors2_checked, bittt_node_rmmpppppmStage1Factors3_checked]

def bittt_node_rmmpppppmStage1CutData1 : List Cut := (bittt_node_rmmpppppmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmpppppmStage1CutBox1 : Box := [((mkRat (701413) 1000000), 1), ((mkRat (74921) 200000), (mkRat (914789) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (166939) 200000)), ((mkRat (133231) 500000), (mkRat (367921) 500000)), ((mkRat (103733) 125000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (42317) 50000)), ((mkRat (29311) 62500), (mkRat (817331) 1000000))]
theorem bittt_node_rmmpppppmStage1Cut1_checked : fastRefineBox (bittt_node_rmmpppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1CutData1 = some bittt_node_rmmpppppmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmpppppmStage1CutData2 : List Cut := (bittt_node_rmmpppppmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmpppppmStage1CutBox2 : Box := [((mkRat (701413) 1000000), 1), ((mkRat (74921) 200000), (mkRat (914789) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (191549) 250000)), ((mkRat (279) 1000), (mkRat (401233) 500000)), ((mkRat (133231) 500000), (mkRat (367921) 500000)), ((mkRat (103733) 125000), 1), ((mkRat (534893) 1000000), (mkRat (210989) 250000)), ((mkRat (589027) 1000000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (42317) 50000)), ((mkRat (29311) 62500), (mkRat (817331) 1000000))]
theorem bittt_node_rmmpppppmStage1Cut2_checked : fastRefineBox (bittt_node_rmmpppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage1CutBox1 bittt_node_rmmpppppmStage1CutData2 = some bittt_node_rmmpppppmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmpppppmStage1CutData3 : List Cut := (bittt_node_rmmpppppmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmpppppmStage1CutBox3 : Box := [((mkRat (701413) 1000000), 1), ((mkRat (74921) 200000), (mkRat (914789) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (191549) 250000)), ((mkRat (4541) 15625), (mkRat (401233) 500000)), ((mkRat (7037) 25000), (mkRat (367921) 500000)), ((mkRat (103733) 125000), 1), ((mkRat (534893) 1000000), (mkRat (210989) 250000)), ((mkRat (589027) 1000000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (528693) 1000000), (mkRat (4143) 5000)), ((mkRat (29311) 62500), (mkRat (816973) 1000000))]
theorem bittt_node_rmmpppppmStage1Cut3_checked : fastRefineBox (bittt_node_rmmpppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage1CutBox2 bittt_node_rmmpppppmStage1CutData3 = some bittt_node_rmmpppppmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmpppppmStage1CutData4 : List Cut := (bittt_node_rmmpppppmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmpppppmStage1CutBox4 : Box := [((mkRat (701413) 1000000), 1), ((mkRat (74921) 200000), (mkRat (914789) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (93) 1000), (mkRat (211769) 1000000)), ((mkRat (467609) 1000000), (mkRat (191549) 250000)), ((mkRat (4541) 15625), (mkRat (780313) 1000000)), ((mkRat (7037) 25000), (mkRat (144897) 200000)), ((mkRat (103733) 125000), 1), ((mkRat (534893) 1000000), (mkRat (210989) 250000)), ((mkRat (589027) 1000000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (528693) 1000000), (mkRat (4143) 5000)), ((mkRat (66697) 125000), (mkRat (816973) 1000000))]
theorem bittt_node_rmmpppppmStage1Cut4_checked : fastRefineBox (bittt_node_rmmpppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage1CutBox3 bittt_node_rmmpppppmStage1CutData4 = some bittt_node_rmmpppppmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmpppppmStage1CutData5 : List Cut := (bittt_node_rmmpppppmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmpppppmStage1CutBox5 : Box := [((mkRat (701413) 1000000), 1), ((mkRat (74921) 200000), (mkRat (914789) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (397721) 1000000)), ((mkRat (93) 1000), (mkRat (211769) 1000000)), ((mkRat (467609) 1000000), (mkRat (3629) 5000)), ((mkRat (4541) 15625), (mkRat (780313) 1000000)), ((mkRat (7037) 25000), (mkRat (38717) 62500)), ((mkRat (167399) 200000), 1), ((mkRat (534893) 1000000), (mkRat (210989) 250000)), ((mkRat (589027) 1000000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (528693) 1000000), (mkRat (4143) 5000)), ((mkRat (120493) 200000), (mkRat (816973) 1000000))]
theorem bittt_node_rmmpppppmStage1Cut5_checked : fastRefineBox (bittt_node_rmmpppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage1CutBox4 bittt_node_rmmpppppmStage1CutData5 = some bittt_node_rmmpppppmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmpppppmStage1CutData6 : List Cut := (bittt_node_rmmpppppmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmpppppmStage1CutBox6 : Box := [((mkRat (87687) 125000), 1), ((mkRat (74921) 200000), (mkRat (914789) 1000000)), ((mkRat (50831) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (397721) 1000000)), ((mkRat (93) 1000), (mkRat (211769) 1000000)), ((mkRat (467609) 1000000), (mkRat (86591) 125000)), ((mkRat (4541) 15625), (mkRat (780313) 1000000)), ((mkRat (7037) 25000), (mkRat (38717) 62500)), ((mkRat (168647) 200000), 1), ((mkRat (534893) 1000000), (mkRat (210989) 250000)), ((mkRat (589027) 1000000), (mkRat (874983) 1000000)), ((mkRat (374941) 500000), 1), ((mkRat (528693) 1000000), (mkRat (4143) 5000)), ((mkRat (120493) 200000), (mkRat (816973) 1000000))]
theorem bittt_node_rmmpppppmStage1Cut6_checked : fastRefineBox (bittt_node_rmmpppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage1CutBox5 bittt_node_rmmpppppmStage1CutData6 = some bittt_node_rmmpppppmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmpppppmStage1CutData7 : List Cut := (bittt_node_rmmpppppmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmpppppmStage1CutBox7 : Box := [((mkRat (87687) 125000), 1), ((mkRat (74921) 200000), (mkRat (909213) 1000000)), ((mkRat (50831) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (397721) 1000000)), ((mkRat (93) 1000), (mkRat (211769) 1000000)), ((mkRat (467609) 1000000), (mkRat (86591) 125000)), ((mkRat (4541) 15625), (mkRat (780313) 1000000)), ((mkRat (7037) 25000), (mkRat (38717) 62500)), ((mkRat (168647) 200000), 1), ((mkRat (134119) 250000), (mkRat (168777) 200000)), ((mkRat (589573) 1000000), (mkRat (874713) 1000000)), ((mkRat (374941) 500000), 1), ((mkRat (528693) 1000000), (mkRat (4143) 5000)), ((mkRat (120493) 200000), (mkRat (816973) 1000000))]
theorem bittt_node_rmmpppppmStage1Cut7_checked : fastRefineBox (bittt_node_rmmpppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage1CutBox6 bittt_node_rmmpppppmStage1CutData7 = some bittt_node_rmmpppppmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmpppppmStage1CutData8 : List Cut := (bittt_node_rmmpppppmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmpppppmStage1CutBox8 : Box := [((mkRat (87687) 125000), 1), ((mkRat (74921) 200000), (mkRat (909213) 1000000)), ((mkRat (50831) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (397721) 1000000)), ((mkRat (93) 1000), (mkRat (211769) 1000000)), ((mkRat (467609) 1000000), (mkRat (86591) 125000)), ((mkRat (4541) 15625), (mkRat (780313) 1000000)), ((mkRat (7037) 25000), (mkRat (38717) 62500)), ((mkRat (168647) 200000), 1), ((mkRat (134119) 250000), (mkRat (168777) 200000)), ((mkRat (589573) 1000000), (mkRat (874713) 1000000)), ((mkRat (751341) 1000000), 1), ((mkRat (26471) 50000), (mkRat (826631) 1000000)), ((mkRat (120493) 200000), (mkRat (816791) 1000000))]
theorem bittt_node_rmmpppppmStage1Cut8_checked : fastRefineBox (bittt_node_rmmpppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage1CutBox7 bittt_node_rmmpppppmStage1CutData8 = some bittt_node_rmmpppppmStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmpppppmStage1CutData9 : List Cut := (bittt_node_rmmpppppmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmpppppmStage1CutBox9 : Box := [((mkRat (87687) 125000), 1), ((mkRat (74921) 200000), (mkRat (909213) 1000000)), ((mkRat (50831) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (397721) 1000000)), ((mkRat (93) 1000), (mkRat (182513) 1000000)), ((mkRat (29229) 62500), (mkRat (86591) 125000)), ((mkRat (4541) 15625), (mkRat (369257) 500000)), ((mkRat (146417) 500000), (mkRat (38699) 62500)), ((mkRat (168647) 200000), 1), ((mkRat (134119) 250000), (mkRat (168777) 200000)), ((mkRat (589573) 1000000), (mkRat (874713) 1000000)), ((mkRat (751341) 1000000), 1), ((mkRat (26471) 50000), (mkRat (826631) 1000000)), ((mkRat (120493) 200000), (mkRat (816791) 1000000))]
theorem bittt_node_rmmpppppmStage1Cut9_checked : fastRefineBox (bittt_node_rmmpppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage1CutBox8 bittt_node_rmmpppppmStage1CutData9 = some bittt_node_rmmpppppmStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmpppppmStage1CutData10 : List Cut := (bittt_node_rmmpppppmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmpppppmStage1CutBox10 : Box := [((mkRat (87687) 125000), 1), ((mkRat (74921) 200000), (mkRat (909213) 1000000)), ((mkRat (50831) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (19833) 50000)), ((mkRat (93) 1000), (mkRat (182513) 1000000)), ((mkRat (29229) 62500), (mkRat (345877) 500000)), ((mkRat (4541) 15625), (mkRat (369257) 500000)), ((mkRat (146417) 500000), (mkRat (61643) 100000)), ((mkRat (168647) 200000), 1), ((mkRat (134119) 250000), (mkRat (168777) 200000)), ((mkRat (589573) 1000000), (mkRat (874713) 1000000)), ((mkRat (46971) 62500), 1), ((mkRat (26471) 50000), (mkRat (826631) 1000000)), ((mkRat (60331) 100000), (mkRat (816791) 1000000))]
theorem bittt_node_rmmpppppmStage1Cut10_checked : fastRefineBox (bittt_node_rmmpppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage1CutBox9 bittt_node_rmmpppppmStage1CutData10 = some bittt_node_rmmpppppmStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmpppppmStage1CutData11 : List Cut := (bittt_node_rmmpppppmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmpppppmStage1CutBox11 : Box := [((mkRat (703373) 1000000), 1), ((mkRat (74921) 200000), (mkRat (909019) 1000000)), ((mkRat (51143) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (19833) 50000)), ((mkRat (93) 1000), (mkRat (182513) 1000000)), ((mkRat (29229) 62500), (mkRat (345877) 500000)), ((mkRat (4541) 15625), (mkRat (369257) 500000)), ((mkRat (146417) 500000), (mkRat (61643) 100000)), ((mkRat (210919) 250000), 1), ((mkRat (134119) 250000), (mkRat (168777) 200000)), ((mkRat (589573) 1000000), (mkRat (218649) 250000)), ((mkRat (46971) 62500), 1), ((mkRat (26471) 50000), (mkRat (826631) 1000000)), ((mkRat (60331) 100000), (mkRat (816791) 1000000))]
theorem bittt_node_rmmpppppmStage1Cut11_checked : fastRefineBox (bittt_node_rmmpppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage1CutBox10 bittt_node_rmmpppppmStage1CutData11 = some bittt_node_rmmpppppmStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmpppppmStage1CutData12 : List Cut := (bittt_node_rmmpppppmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmpppppmStage1CutBox12 : Box := [((mkRat (703373) 1000000), 1), ((mkRat (74921) 200000), (mkRat (909019) 1000000)), ((mkRat (51143) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (19833) 50000)), ((mkRat (93) 1000), (mkRat (182513) 1000000)), ((mkRat (29229) 62500), (mkRat (345877) 500000)), ((mkRat (4541) 15625), (mkRat (369257) 500000)), ((mkRat (146417) 500000), (mkRat (61643) 100000)), ((mkRat (210919) 250000), 1), ((mkRat (5371) 10000), (mkRat (421927) 500000)), ((mkRat (589789) 1000000), (mkRat (218649) 250000)), ((mkRat (188093) 250000), 1), ((mkRat (26487) 50000), (mkRat (826631) 1000000)), ((mkRat (60331) 100000), (mkRat (816791) 1000000))]
theorem bittt_node_rmmpppppmStage1Cut12_checked : fastRefineBox (bittt_node_rmmpppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage1CutBox11 bittt_node_rmmpppppmStage1CutData12 = some bittt_node_rmmpppppmStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmpppppmStage1CutData13 : List Cut := (bittt_node_rmmpppppmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmmpppppmStage1CutBox13 : Box := [((mkRat (703373) 1000000), 1), ((mkRat (74921) 200000), (mkRat (909019) 1000000)), ((mkRat (51143) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (19833) 50000)), ((mkRat (93) 1000), (mkRat (11337) 62500)), ((mkRat (93783) 200000), (mkRat (345877) 500000)), ((mkRat (4541) 15625), (mkRat (369257) 500000)), ((mkRat (310159) 1000000), (mkRat (61643) 100000)), ((mkRat (210919) 250000), 1), ((mkRat (5371) 10000), (mkRat (421927) 500000)), ((mkRat (589789) 1000000), (mkRat (218649) 250000)), ((mkRat (188093) 250000), 1), ((mkRat (26487) 50000), (mkRat (165283) 200000)), ((mkRat (60331) 100000), (mkRat (816711) 1000000))]
theorem bittt_node_rmmpppppmStage1Cut13_checked : fastRefineBox (bittt_node_rmmpppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage1CutBox12 bittt_node_rmmpppppmStage1CutData13 = some bittt_node_rmmpppppmStage1CutBox13 := by
  decide +kernel

def bittt_node_rmmpppppmStage1CutData14 : List Cut := (bittt_node_rmmpppppmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmmpppppmStage1CutBox14 : Box := [((mkRat (703373) 1000000), 1), ((mkRat (74921) 200000), (mkRat (909019) 1000000)), ((mkRat (51143) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (4953) 12500)), ((mkRat (93) 1000), (mkRat (11337) 62500)), ((mkRat (93783) 200000), (mkRat (69137) 100000)), ((mkRat (4541) 15625), (mkRat (14733) 20000)), ((mkRat (310159) 1000000), (mkRat (153823) 250000)), ((mkRat (210919) 250000), 1), ((mkRat (5371) 10000), (mkRat (421927) 500000)), ((mkRat (589789) 1000000), (mkRat (218649) 250000)), ((mkRat (188093) 250000), 1), ((mkRat (26487) 50000), (mkRat (165283) 200000)), ((mkRat (604283) 1000000), (mkRat (816711) 1000000))]
theorem bittt_node_rmmpppppmStage1Cut14_checked : fastRefineBox (bittt_node_rmmpppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage1CutBox13 bittt_node_rmmpppppmStage1CutData14 = some bittt_node_rmmpppppmStage1CutBox14 := by
  decide +kernel

theorem bittt_node_rmmpppppmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmpppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1.coordinate.updates = some bittt_node_rmmpppppmStage1.coordinate.final := by
  let chunks := bittt_node_rmmpppppmStage1CutData1 ++ (bittt_node_rmmpppppmStage1CutData2 ++ (bittt_node_rmmpppppmStage1CutData3 ++ (bittt_node_rmmpppppmStage1CutData4 ++ (bittt_node_rmmpppppmStage1CutData5 ++ (bittt_node_rmmpppppmStage1CutData6 ++ (bittt_node_rmmpppppmStage1CutData7 ++ (bittt_node_rmmpppppmStage1CutData8 ++ (bittt_node_rmmpppppmStage1CutData9 ++ (bittt_node_rmmpppppmStage1CutData10 ++ (bittt_node_rmmpppppmStage1CutData11 ++ (bittt_node_rmmpppppmStage1CutData12 ++ (bittt_node_rmmpppppmStage1CutData13 ++ (bittt_node_rmmpppppmStage1CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rmmpppppmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmpppppmStage1CutBox14 = bittt_node_rmmpppppmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmpppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage1Input updates = some bittt_node_rmmpppppmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmpppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmpppppmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmpppppmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmpppppmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmpppppmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmpppppmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmpppppmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmpppppmStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmpppppmStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmpppppmStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmpppppmStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmpppppmStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmpppppmStage1Cut12_checked (fastRefineBox_compose bittt_node_rmmpppppmStage1Cut13_checked (bittt_node_rmmpppppmStage1Cut14_checked)))))))))))))))

theorem bittt_node_rmmpppppmStage1Coordinate_checked :
    bittt_node_rmmpppppmStage1.coordinate.check .bittt bittt_node_rmmpppppmStage1Input bittt_node_rmmpppppmStage1Facts5 bittt_node_rmmpppppmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmpppppmStage1Factors_checked bittt_node_rmmpppppmStage1Cuts_checked

theorem bittt_node_rmmpppppmStage1_checked : bittt_node_rmmpppppmStage1.check .bittt bittt_node_rmmpppppmStage1Input (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmpppppmStage1Signs_checked bittt_node_rmmpppppmStage1Area_checked (bittt_node_rmmpppppmStage1Records_eq ▸ bittt_node_rmmpppppmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
