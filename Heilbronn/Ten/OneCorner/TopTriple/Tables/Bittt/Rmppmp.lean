module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmppmpStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (16795979453) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3360340687) 45350000000)),
    .support ⟨(0, 1, 6), [], 3, ((1, 3, 6), false)⟩ 2 3 true,
    .support ⟨(0, 2, 5), [], 4, ((2, 4, 5), true)⟩ 8 4 true,
    .support ⟨(0, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 4, 6), [], 0, ((0, 4, 6), false)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 0, ((0, 6, 7), true)⟩ 0 2 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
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
    .line ⟨0, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨4, 0, 1, 5, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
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
    (.cap (2, 3, 4) true .box, ((mkRat (22557383) 28343750))),
    (.cap (2, 3, 8) true .box, ((mkRat (709690549) 1000000000)))], #[⟨.relation (.fan (0, 1, 4) 5), [27, 11, 8], ⟨areaIndex (0, 1, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 3) 6), [28, 14, 7], ⟨areaIndex (0, 2, 6), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 1, 6, 0, 26], ⟨areaIndex (0, 2, 4), true, ((mkRat (155829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 1, 6, 0, 29], ⟨areaIndex (0, 1, 3), true, ((mkRat (155829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [36, 2, 8, 0, 27], ⟨areaIndex (0, 2, 5), true, ((mkRat (136501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [6, 2, 8, 37, 27], ⟨areaIndex (0, 3, 5), true, ((mkRat (2657) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [6, 3, 7, 1, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (64941) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [8, 3, 40, 2, 27], ⟨areaIndex (0, 5, 6), true, ((mkRat (31127) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [36, 7, 5, 6, 28], ⟨areaIndex (0, 4, 6), true, ((mkRat (2657) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 6, 17, 4, 31], ⟨areaIndex (2, 3, 4), true, ((mkRat (23573) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 3⟩), [14, 3, 10, 7, 35], ⟨areaIndex (1, 3, 6), true, ((mkRat (79927) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 11, 43, 2, 6, 9, 29], ⟨areaIndex (1, 3, 5), true, ((mkRat (7589) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 38, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (322501) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [45, 39, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (120031) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [13, 2, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (77627) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [32, 4, 6], ⟨areaIndex (0, 2, 4), true, ((mkRat (160603) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [14, 10, 44], ⟨areaIndex (1, 2, 3), true, ((mkRat (172927) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [27, 11, 8, 2, 46, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (148761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [27, 11, 8, 2, 47, 6], ⟨areaIndex (0, 3, 5), true, ((mkRat (304633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [27, 11, 8, 2, 48, 42], ⟨areaIndex (0, 5, 6), true, ((mkRat (66581) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 0, 4, false⟩, [28, 14, 7, 5, 29, 30], ⟨areaIndex (0, 4, 6), false, ((mkRat (766901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 1, 3, true⟩, [28, 14, 7, 5, 47, 50], ⟨areaIndex (1, 3, 6), true, ((mkRat (47721) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 3, 4, false⟩, [28, 14, 7, 5, 6, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (237257) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 4, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (0, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 4, 8) false .box), ((mkRat (394577) 500000))⟩, ⟨.seed (.cost (2, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (22557383) 28343750))⟩⟩) ⟨areaIndex (3, 4, 8), areaIndex (2, 3, 8), areaIndex (2, 4, 8), (mkRat (1156) 625)⟩, [18, 33], ⟨areaIndex (2, 4, 8), true, ((mkRat (171947) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 51, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (334761) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [45, 52, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (519057) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [13, 2, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (159581) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [14, 10, 55], ⟨areaIndex (1, 2, 3), true, ((mkRat (94221) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 1, 6, 58, 26], ⟨areaIndex (0, 2, 4), true, ((mkRat (358389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [62, 2, 8, 58, 27], ⟨areaIndex (0, 2, 5), true, ((mkRat (160187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [6, 2, 8, 59, 27], ⟨areaIndex (0, 3, 5), true, ((mkRat (31363) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [6, 60, 7, 1, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (293423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [8, 60, 65, 2, 27], ⟨areaIndex (0, 5, 6), true, ((mkRat (141569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [14, 59, 61, 7, 28], ⟨areaIndex (1, 3, 6), true, ((mkRat (207053) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 6), [6, 13, 56, 2, 7, 11, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (70839) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 63, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (346187) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [68, 64, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (137077) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [13, 2, 66], ⟨areaIndex (0, 1, 6), true, ((mkRat (327569) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [14, 10, 67], ⟨areaIndex (1, 2, 3), true, ((mkRat (393053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [27, 11, 8, 2, 69, 62], ⟨areaIndex (0, 2, 5), true, ((mkRat (40707) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [27, 11, 8, 2, 70, 6], ⟨areaIndex (0, 3, 5), true, ((mkRat (32039) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [27, 11, 8, 2, 71, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (143511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 1, 3, true⟩, [28, 14, 7, 5, 70, 72], ⟨areaIndex (1, 3, 6), true, ((mkRat (217549) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 73, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (87207) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [68, 74, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (138767) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [13, 2, 75], ⟨areaIndex (0, 1, 6), true, ((mkRat (329511) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [14, 10, 76], ⟨areaIndex (1, 2, 3), true, ((mkRat (403549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 1, 6, 77, 26], ⟨areaIndex (0, 2, 4), true, ((mkRat (185089) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [81, 2, 8, 77, 27], ⟨areaIndex (0, 2, 5), true, ((mkRat (166163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [6, 2, 8, 78, 27], ⟨areaIndex (0, 3, 5), true, ((mkRat (10061) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [6, 79, 7, 1, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (18881) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [8, 79, 84, 2, 27], ⟨areaIndex (0, 5, 6), true, ((mkRat (29193) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [14, 78, 80, 7, 28], ⟨areaIndex (1, 3, 6), true, ((mkRat (221537) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 82, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (352163) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [68, 83, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (55663) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [13, 2, 85], ⟨areaIndex (0, 1, 6), true, ((mkRat (66393) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [14, 10, 86], ⟨areaIndex (1, 2, 3), true, ((mkRat (407537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [27, 11, 8, 2, 87, 81], ⟨areaIndex (0, 2, 5), true, ((mkRat (166933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [27, 11, 8, 2, 88, 6], ⟨areaIndex (0, 3, 5), true, ((mkRat (322313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [27, 11, 8, 2, 89, 84], ⟨areaIndex (0, 5, 6), true, ((mkRat (36633) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 1, 3, true⟩, [28, 14, 7, 5, 88, 90], ⟨areaIndex (1, 3, 6), true, ((mkRat (11141) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 91, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (352933) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [68, 92, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (556991) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [13, 2, 93], ⟨areaIndex (0, 1, 6), true, ((mkRat (83133) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [14, 10, 94], ⟨areaIndex (1, 2, 3), true, ((mkRat (20441) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 1, 6, 95, 26], ⟨areaIndex (0, 2, 4), true, ((mkRat (373619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [99, 2, 8, 95, 27], ⟨areaIndex (0, 2, 5), true, ((mkRat (167907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [6, 2, 8, 96, 27], ⟨areaIndex (0, 3, 5), true, ((mkRat (322397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [6, 97, 7, 1, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (304627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [8, 97, 102, 2, 27], ⟨areaIndex (0, 5, 6), true, ((mkRat (9203) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [14, 96, 98, 7, 28], ⟨areaIndex (1, 3, 6), true, ((mkRat (279) 1250))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 100, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (353907) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [68, 101, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (22283) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [13, 2, 103], ⟨areaIndex (0, 1, 6), true, ((mkRat (5207) 15625))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [14, 10, 104], ⟨areaIndex (1, 2, 3), true, ((mkRat (1023) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [27, 11, 8, 2, 105, 99], ⟨areaIndex (0, 2, 5), true, ((mkRat (42033) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [27, 11, 8, 2, 106, 6], ⟨areaIndex (0, 3, 5), true, ((mkRat (20151) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [27, 11, 8, 2, 107, 102], ⟨areaIndex (0, 5, 6), true, ((mkRat (147413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 1, 3, true⟩, [28, 14, 7, 5, 106, 108], ⟨areaIndex (1, 3, 6), true, ((mkRat (223307) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 109, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (88533) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [68, 110, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (278547) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [13, 2, 111], ⟨areaIndex (0, 1, 6), true, ((mkRat (333413) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [14, 10, 112], ⟨areaIndex (1, 2, 3), true, ((mkRat (409307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 1, 6, 113, 26], ⟨areaIndex (0, 2, 4), true, ((mkRat (374623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [117, 2, 8, 113, 27], ⟨areaIndex (0, 2, 5), true, ((mkRat (5263) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [6, 2, 8, 114, 27], ⟨areaIndex (0, 3, 5), true, ((mkRat (322421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [6, 115, 7, 1, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (152683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [8, 115, 120, 2, 27], ⟨areaIndex (0, 5, 6), true, ((mkRat (73811) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [14, 114, 116, 7, 28], ⟨areaIndex (1, 3, 6), true, ((mkRat (27917) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 118, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (22151) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [68, 119, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (557099) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [13, 2, 121], ⟨areaIndex (0, 1, 6), true, ((mkRat (166811) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [14, 10, 122], ⟨areaIndex (1, 2, 3), true, ((mkRat (51167) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [27, 11, 8, 2, 123, 117], ⟨areaIndex (0, 2, 5), true, ((mkRat (168481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [27, 11, 8, 2, 124, 6], ⟨areaIndex (0, 3, 5), true, ((mkRat (161211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [27, 11, 8, 2, 125, 120], ⟨areaIndex (0, 5, 6), true, ((mkRat (14767) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 1, 3, true⟩, [28, 14, 7, 5, 124, 126], ⟨areaIndex (1, 3, 6), true, ((mkRat (13959) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 127, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (354481) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [68, 128, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (5571) 10000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [13, 2, 129], ⟨areaIndex (0, 1, 6), true, ((mkRat (33367) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [14, 10, 130], ⟨areaIndex (1, 2, 3), true, ((mkRat (6396) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 1, 6, 131, 26], ⟨areaIndex (0, 2, 4), true, ((mkRat (93729) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [135, 2, 8, 131, 27], ⟨areaIndex (0, 2, 5), true, ((mkRat (42141) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [6, 133, 7, 1, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (305581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [8, 133, 137, 2, 27], ⟨areaIndex (0, 5, 6), true, ((mkRat (147731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [14, 132, 134, 7, 28], ⟨areaIndex (1, 3, 6), true, ((mkRat (111673) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 136, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (88641) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [13, 2, 138], ⟨areaIndex (0, 1, 6), true, ((mkRat (333731) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [14, 10, 139], ⟨areaIndex (1, 2, 3), true, ((mkRat (204673) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [27, 11, 8, 2, 140, 135], ⟨areaIndex (0, 2, 5), true, ((mkRat (168583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [27, 11, 8, 2, 141, 137], ⟨areaIndex (0, 5, 6), true, ((mkRat (29549) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 143, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (354583) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [13, 2, 144], ⟨areaIndex (0, 1, 6), true, ((mkRat (66749) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 1, 6, 145, 26], ⟨areaIndex (0, 2, 4), true, ((mkRat (375001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [147, 2, 8, 145, 27], ⟨areaIndex (0, 2, 5), true, ((mkRat (168607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [6, 146, 7, 1, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (76411) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [8, 146, 149, 2, 27], ⟨areaIndex (0, 5, 6), true, ((mkRat (147763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 148, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (354607) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [13, 2, 150], ⟨areaIndex (0, 1, 6), true, ((mkRat (333763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [27, 11, 8, 2, 151, 147], ⟨areaIndex (0, 2, 5), true, ((mkRat (168613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [27, 11, 8, 2, 152, 149], ⟨areaIndex (0, 5, 6), true, ((mkRat (147767) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 153, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (354613) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [13, 2, 154], ⟨areaIndex (0, 1, 6), true, ((mkRat (333767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 1, 6, 155, 26], ⟨areaIndex (0, 2, 4), true, ((mkRat (187513) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [157, 2, 8, 155, 27], ⟨areaIndex (0, 2, 5), true, ((mkRat (8431) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [6, 156, 7, 1, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (152831) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [8, 156, 159, 2, 27], ⟨areaIndex (0, 5, 6), true, ((mkRat (36943) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 158, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (17731) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [13, 2, 160], ⟨areaIndex (0, 1, 6), true, ((mkRat (83443) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [27, 11, 8, 2, 161, 157], ⟨areaIndex (0, 2, 5), true, ((mkRat (84311) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [27, 11, 8, 2, 162, 159], ⟨areaIndex (0, 5, 6), true, ((mkRat (147773) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [9, 163, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (177311) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [13, 2, 164], ⟨areaIndex (0, 1, 6), true, ((mkRat (333773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 1, 6, 165, 26], ⟨areaIndex (0, 2, 4), true, ((mkRat (187517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [167, 2, 8, 165, 27], ⟨areaIndex (0, 2, 5), true, ((mkRat (10539) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [6, 166, 7, 1, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (305667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [8, 166, 169, 2, 27], ⟨areaIndex (0, 5, 6), true, ((mkRat (5911) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 168, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (5541) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [13, 2, 170], ⟨areaIndex (0, 1, 6), true, ((mkRat (13351) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 1, 6, 171, 26], ⟨areaIndex (0, 2, 4), true, ((mkRat (93759) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [173, 2, 8, 171, 27], ⟨areaIndex (0, 2, 5), true, ((mkRat (1349) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [6, 172, 7, 1, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (305669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [8, 172, 175, 2, 27], ⟨areaIndex (0, 5, 6), true, ((mkRat (2309) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [9, 174, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (2837) 8000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [13, 2, 176], ⟨areaIndex (0, 1, 6), true, ((mkRat (20861) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-279) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 177 (0, 1, 2) false, [((mkRat (-2837) 8000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 132 (0, 1, 3) false, [((mkRat (-5571) 10000), []), (1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 142 (1, 2, 3) true, [((mkRat (-204673) 500000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 57 (2, 4, 8) false, [((mkRat (-171947) 1000000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 20 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 17 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 18 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 23 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 12 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 34 (0, 1, 5) false, [((mkRat (108211) 500000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 9 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 174 (0, 2, 5) true, [((mkRat (-1349) 8000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 11 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 5 (0, 2, 6) true, [((mkRat (-93) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 35 (0, 2, 6) true, [((mkRat (108211) 500000), []), (-1, [1, 7])]⟩,
    ⟨.endpoint 178 (0, 1, 6) false, [((mkRat (-20861) 62500), []), (1, [0, 6])]⟩,
    ⟨.endpoint 21 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 25 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 19 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 24 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 22 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 176 (0, 5, 6) false, [((mkRat (-2309) 15625), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 128 (0, 3, 5) true, [((mkRat (-161211) 500000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 7 (0, 3, 6) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 8 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 68 (1, 3, 5) false, [((mkRat (-70839) 500000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 54 (0, 4, 6) false, [((mkRat (766901) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 16 (2, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (693303) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (279) 1000))⟩,
    ⟨1, 0, true, ((mkRat (2837) 8000))⟩,
    ⟨2, 0, true, ((mkRat (5571) 10000))⟩,
    ⟨3, 0, true, ((mkRat (693303) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (279) 1000))⟩,
    ⟨4, 1, false, ((mkRat (247103) 250000))⟩,
    ⟨5, 10, true, ((mkRat (450947) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (224191) 500000))⟩,
    ⟨6, 10, false, ((mkRat (845813) 1000000))⟩,
    ⟨7, 8, true, ((mkRat (391901) 500000))⟩,
    ⟨7, 9, true, ((mkRat (332981) 500000))⟩,
    ⟨8, 10, true, ((mkRat (332981) 500000))⟩,
    ⟨8, 11, true, ((mkRat (820149) 1000000))⟩,
    ⟨9, 9, false, ((mkRat (33437) 40000))⟩,
    ⟨10, 0, false, ((mkRat (476743) 500000))⟩,
    ⟨11, 4, true, ((mkRat (1524) 15625))⟩,
    ⟨12, 4, false, ((mkRat (312161) 1000000))⟩,
    ⟨13, 5, false, ((mkRat (765307) 1000000))⟩,
    ⟨14, 5, true, ((mkRat (170601) 1000000))⟩,
    ⟨15, 5, false, ((mkRat (758467) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (9409) 100000))⟩,
    ⟨17, 7, false, ((mkRat (312161) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (175029) 500000))⟩,
    ⟨19, 12, false, ((mkRat (420709) 500000))⟩,
    ⟨20, 13, false, ((mkRat (33437) 40000))⟩,
    ⟨21, 12, true, ((mkRat (286031) 500000))⟩,
    ⟨21, 13, true, ((mkRat (566569) 1000000))⟩,
    ⟨22, 13, false, ((mkRat (402161) 500000))⟩,
    ⟨23, 12, false, ((mkRat (202379) 250000))⟩,
    ⟨24, 5, true, ((mkRat (86523) 500000))⟩,
    ⟨25, 5, true, ((mkRat (174817) 500000))⟩,
    ⟨26, 6, true, ((mkRat (46491) 100000))⟩,
    ⟨26, 7, false, ((mkRat (67999) 250000))⟩,
    ⟨27, 4, false, ((mkRat (3316) 15625))⟩,
    ⟨27, 5, true, ((mkRat (236737) 500000))⟩,
    ⟨28, 5, false, ((mkRat (37903) 50000))⟩,
    ⟨29, 6, false, ((mkRat (438179) 500000))⟩,
    ⟨30, 6, true, ((mkRat (547473) 1000000))⟩,
    ⟨31, 1, false, ((mkRat (476743) 500000))⟩],
    [((mkRat (693303) 1000000), (mkRat (476743) 500000)), ((mkRat (693303) 1000000), (mkRat (476743) 500000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (1524) 15625), (mkRat (3316) 15625)), ((mkRat (236737) 500000), (mkRat (37903) 50000)), ((mkRat (547473) 1000000), (mkRat (438179) 500000)), ((mkRat (9409) 100000), (mkRat (67999) 250000)), ((mkRat (391901) 500000), 1), ((mkRat (332981) 500000), (mkRat (33437) 40000)), ((mkRat (332981) 500000), (mkRat (845813) 1000000)), ((mkRat (820149) 1000000), 1), ((mkRat (286031) 500000), (mkRat (202379) 250000)), ((mkRat (566569) 1000000), (mkRat (402161) 500000))]⟩⟩

def bittt_node_rmppmpEnd : CoordinateLeaf := ⟨bittt_node_rmppmpStage0, 32⟩

def bittt_node_rmppmpStage0Input : Box := [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]

def bittt_node_rmppmpStage0Facts0 : List SFact := (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))

def bittt_node_rmppmpStage0SignData1 : List SignStep := (bittt_node_rmppmpStage0.signs.drop 0).take 8
def bittt_node_rmppmpStage0Facts1 : List SFact := bittt_node_rmppmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmppmpStage0Facts0
theorem bittt_node_rmppmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts0 bittt_node_rmppmpStage0SignData1 = some bittt_node_rmppmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmppmpStage0SignData2 : List SignStep := (bittt_node_rmppmpStage0.signs.drop 8).take 8
def bittt_node_rmppmpStage0Facts2 : List SFact := bittt_node_rmppmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmppmpStage0Facts1
theorem bittt_node_rmppmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts1 bittt_node_rmppmpStage0SignData2 = some bittt_node_rmppmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmppmpStage0SignData3 : List SignStep := (bittt_node_rmppmpStage0.signs.drop 16).take 8
def bittt_node_rmppmpStage0Facts3 : List SFact := bittt_node_rmppmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmppmpStage0Facts2
theorem bittt_node_rmppmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts2 bittt_node_rmppmpStage0SignData3 = some bittt_node_rmppmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmppmpStage0SignData4 : List SignStep := (bittt_node_rmppmpStage0.signs.drop 24).take 8
def bittt_node_rmppmpStage0Facts4 : List SFact := bittt_node_rmppmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmppmpStage0Facts3
theorem bittt_node_rmppmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts3 bittt_node_rmppmpStage0SignData4 = some bittt_node_rmppmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmppmpStage0SignData5 : List SignStep := (bittt_node_rmppmpStage0.signs.drop 32).take 7
def bittt_node_rmppmpStage0Facts5 : List SFact := bittt_node_rmppmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmppmpStage0Facts4
theorem bittt_node_rmppmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts4 bittt_node_rmppmpStage0SignData5 = some bittt_node_rmppmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmppmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts0 bittt_node_rmppmpStage0.signs = some bittt_node_rmppmpStage0Facts5 := by
  let chunks := bittt_node_rmppmpStage0SignData1 ++ (bittt_node_rmppmpStage0SignData2 ++ (bittt_node_rmppmpStage0SignData3 ++ (bittt_node_rmppmpStage0SignData4 ++ (bittt_node_rmppmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rmppmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts0 steps = some bittt_node_rmppmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmppmpStage0Signs1_checked (replaySigns_compose bittt_node_rmppmpStage0Signs2_checked (replaySigns_compose bittt_node_rmppmpStage0Signs3_checked (replaySigns_compose bittt_node_rmppmpStage0Signs4_checked (bittt_node_rmppmpStage0Signs5_checked)))))

theorem bittt_node_rmppmpStage0Seeds0_checked :
    (listSlice bittt_node_rmppmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Seeds1_checked :
    (listSlice bittt_node_rmppmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Seeds2_checked :
    (listSlice bittt_node_rmppmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Seeds3_checked :
    (listSlice bittt_node_rmppmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Seeds4_checked :
    (listSlice bittt_node_rmppmpStage0.area.seeds (32,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Seeds_checked : bittt_node_rmppmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppmpStage0Seeds0_checked, bittt_node_rmppmpStage0Seeds1_checked, bittt_node_rmppmpStage0Seeds2_checked, bittt_node_rmppmpStage0Seeds3_checked, bittt_node_rmppmpStage0Seeds4_checked]

def bittt_node_rmppmpStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (279) 1000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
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
    ⟨234, false, ((mkRat (22557383) 28343750))⟩,
    ⟨238, false, ((mkRat (709690549) 1000000000))⟩,
    ⟨15, false, ((mkRat (108211) 500000))⟩,
    ⟨26, false, ((mkRat (108211) 500000))⟩,
    ⟨24, true, ((mkRat (155829) 500000))⟩,
    ⟨13, true, ((mkRat (155829) 500000))⟩,
    ⟨25, true, ((mkRat (136501) 1000000))⟩,
    ⟨35, true, ((mkRat (2657) 10000))⟩,
    ⟨46, true, ((mkRat (64941) 250000))⟩,
    ⟨56, true, ((mkRat (31127) 250000))⟩,
    ⟨46, true, ((mkRat (2657) 10000))⟩,
    ⟨234, true, ((mkRat (23573) 125000))⟩,
    ⟨136, true, ((mkRat (79927) 500000))⟩,
    ⟨135, true, ((mkRat (7589) 62500))⟩,
    ⟨12, true, ((mkRat (322501) 1000000))⟩,
    ⟨13, true, ((mkRat (120031) 250000))⟩,
    ⟨16, true, ((mkRat (77627) 250000))⟩,
    ⟨24, true, ((mkRat (160603) 500000))⟩,
    ⟨123, true, ((mkRat (172927) 500000))⟩,
    ⟨25, true, ((mkRat (148761) 1000000))⟩,
    ⟨35, true, ((mkRat (304633) 1000000))⟩,
    ⟨56, true, ((mkRat (66581) 500000))⟩,
    ⟨46, false, ((mkRat (766901) 1000000))⟩,
    ⟨136, true, ((mkRat (47721) 250000))⟩,
    ⟨346, true, ((mkRat (237257) 1000000))⟩,
    ⟨248, true, ((mkRat (171947) 1000000))⟩,
    ⟨12, true, ((mkRat (334761) 1000000))⟩,
    ⟨13, true, ((mkRat (519057) 1000000))⟩,
    ⟨16, true, ((mkRat (159581) 500000))⟩,
    ⟨123, true, ((mkRat (94221) 250000))⟩,
    ⟨24, true, ((mkRat (358389) 1000000))⟩,
    ⟨25, true, ((mkRat (160187) 1000000))⟩,
    ⟨35, true, ((mkRat (31363) 100000))⟩,
    ⟨46, true, ((mkRat (293423) 1000000))⟩,
    ⟨56, true, ((mkRat (141569) 1000000))⟩,
    ⟨136, true, ((mkRat (207053) 1000000))⟩,
    ⟨135, true, ((mkRat (70839) 500000))⟩,
    ⟨12, true, ((mkRat (346187) 1000000))⟩,
    ⟨13, true, ((mkRat (137077) 250000))⟩,
    ⟨16, true, ((mkRat (327569) 1000000))⟩,
    ⟨123, true, ((mkRat (393053) 1000000))⟩,
    ⟨25, true, ((mkRat (40707) 250000))⟩,
    ⟨35, true, ((mkRat (32039) 100000))⟩,
    ⟨56, true, ((mkRat (143511) 1000000))⟩,
    ⟨136, true, ((mkRat (217549) 1000000))⟩,
    ⟨12, true, ((mkRat (87207) 250000))⟩,
    ⟨13, true, ((mkRat (138767) 250000))⟩,
    ⟨16, true, ((mkRat (329511) 1000000))⟩,
    ⟨123, true, ((mkRat (403549) 1000000))⟩,
    ⟨24, true, ((mkRat (185089) 500000))⟩,
    ⟨25, true, ((mkRat (166163) 1000000))⟩,
    ⟨35, true, ((mkRat (10061) 31250))⟩,
    ⟨46, true, ((mkRat (18881) 62500))⟩,
    ⟨56, true, ((mkRat (29193) 200000))⟩,
    ⟨136, true, ((mkRat (221537) 1000000))⟩,
    ⟨12, true, ((mkRat (352163) 1000000))⟩,
    ⟨13, true, ((mkRat (55663) 100000))⟩,
    ⟨16, true, ((mkRat (66393) 200000))⟩,
    ⟨123, true, ((mkRat (407537) 1000000))⟩,
    ⟨25, true, ((mkRat (166933) 1000000))⟩,
    ⟨35, true, ((mkRat (322313) 1000000))⟩,
    ⟨56, true, ((mkRat (36633) 250000))⟩,
    ⟨136, true, ((mkRat (11141) 50000))⟩,
    ⟨12, true, ((mkRat (352933) 1000000))⟩,
    ⟨13, true, ((mkRat (556991) 1000000))⟩,
    ⟨16, true, ((mkRat (83133) 250000))⟩,
    ⟨123, true, ((mkRat (20441) 50000))⟩,
    ⟨24, true, ((mkRat (373619) 1000000))⟩,
    ⟨25, true, ((mkRat (167907) 1000000))⟩,
    ⟨35, true, ((mkRat (322397) 1000000))⟩,
    ⟨46, true, ((mkRat (304627) 1000000))⟩,
    ⟨56, true, ((mkRat (9203) 62500))⟩,
    ⟨136, true, ((mkRat (279) 1250))⟩,
    ⟨12, true, ((mkRat (353907) 1000000))⟩,
    ⟨13, true, ((mkRat (22283) 40000))⟩,
    ⟨16, true, ((mkRat (5207) 15625))⟩,
    ⟨123, true, ((mkRat (1023) 2500))⟩,
    ⟨25, true, ((mkRat (42033) 250000))⟩,
    ⟨35, true, ((mkRat (20151) 62500))⟩,
    ⟨56, true, ((mkRat (147413) 1000000))⟩,
    ⟨136, true, ((mkRat (223307) 1000000))⟩,
    ⟨12, true, ((mkRat (88533) 250000))⟩,
    ⟨13, true, ((mkRat (278547) 500000))⟩,
    ⟨16, true, ((mkRat (333413) 1000000))⟩,
    ⟨123, true, ((mkRat (409307) 1000000))⟩,
    ⟨24, true, ((mkRat (374623) 1000000))⟩,
    ⟨25, true, ((mkRat (5263) 31250))⟩,
    ⟨35, true, ((mkRat (322421) 1000000))⟩,
    ⟨46, true, ((mkRat (152683) 500000))⟩,
    ⟨56, true, ((mkRat (73811) 500000))⟩,
    ⟨136, true, ((mkRat (27917) 125000))⟩,
    ⟨12, true, ((mkRat (22151) 62500))⟩,
    ⟨13, true, ((mkRat (557099) 1000000))⟩,
    ⟨16, true, ((mkRat (166811) 500000))⟩,
    ⟨123, true, ((mkRat (51167) 125000))⟩,
    ⟨25, true, ((mkRat (168481) 1000000))⟩,
    ⟨35, true, ((mkRat (161211) 500000))⟩,
    ⟨56, true, ((mkRat (14767) 100000))⟩,
    ⟨136, true, ((mkRat (13959) 62500))⟩,
    ⟨12, true, ((mkRat (354481) 1000000))⟩,
    ⟨13, true, ((mkRat (5571) 10000))⟩,
    ⟨16, true, ((mkRat (33367) 100000))⟩,
    ⟨123, true, ((mkRat (6396) 15625))⟩,
    ⟨24, true, ((mkRat (93729) 250000))⟩,
    ⟨25, true, ((mkRat (42141) 250000))⟩,
    ⟨46, true, ((mkRat (305581) 1000000))⟩,
    ⟨56, true, ((mkRat (147731) 1000000))⟩,
    ⟨136, true, ((mkRat (111673) 500000))⟩,
    ⟨12, true, ((mkRat (88641) 250000))⟩,
    ⟨16, true, ((mkRat (333731) 1000000))⟩,
    ⟨123, true, ((mkRat (204673) 500000))⟩,
    ⟨25, true, ((mkRat (168583) 1000000))⟩,
    ⟨56, true, ((mkRat (29549) 200000))⟩,
    ⟨12, true, ((mkRat (354583) 1000000))⟩,
    ⟨16, true, ((mkRat (66749) 200000))⟩,
    ⟨24, true, ((mkRat (375001) 1000000))⟩,
    ⟨25, true, ((mkRat (168607) 1000000))⟩,
    ⟨46, true, ((mkRat (76411) 250000))⟩,
    ⟨56, true, ((mkRat (147763) 1000000))⟩,
    ⟨12, true, ((mkRat (354607) 1000000))⟩,
    ⟨16, true, ((mkRat (333763) 1000000))⟩,
    ⟨25, true, ((mkRat (168613) 1000000))⟩,
    ⟨56, true, ((mkRat (147767) 1000000))⟩,
    ⟨12, true, ((mkRat (354613) 1000000))⟩,
    ⟨16, true, ((mkRat (333767) 1000000))⟩,
    ⟨24, true, ((mkRat (187513) 500000))⟩,
    ⟨25, true, ((mkRat (8431) 50000))⟩,
    ⟨46, true, ((mkRat (152831) 500000))⟩,
    ⟨56, true, ((mkRat (36943) 250000))⟩,
    ⟨12, true, ((mkRat (17731) 50000))⟩,
    ⟨16, true, ((mkRat (83443) 250000))⟩,
    ⟨25, true, ((mkRat (84311) 500000))⟩,
    ⟨56, true, ((mkRat (147773) 1000000))⟩,
    ⟨12, true, ((mkRat (177311) 500000))⟩,
    ⟨16, true, ((mkRat (333773) 1000000))⟩,
    ⟨24, true, ((mkRat (187517) 500000))⟩,
    ⟨25, true, ((mkRat (10539) 62500))⟩,
    ⟨46, true, ((mkRat (305667) 1000000))⟩,
    ⟨56, true, ((mkRat (5911) 40000))⟩,
    ⟨12, true, ((mkRat (5541) 15625))⟩,
    ⟨16, true, ((mkRat (13351) 40000))⟩,
    ⟨24, true, ((mkRat (93759) 250000))⟩,
    ⟨25, true, ((mkRat (1349) 8000))⟩,
    ⟨46, true, ((mkRat (305669) 1000000))⟩,
    ⟨56, true, ((mkRat (2309) 15625))⟩,
    ⟨12, true, ((mkRat (2837) 8000))⟩,
    ⟨16, true, ((mkRat (20861) 62500))⟩]
theorem bittt_node_rmppmpStage0Records_eq : bittt_node_rmppmpStage0Records = bittt_node_rmppmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmppmpStage0Area0_checked :
    bittt_node_rmppmpStage0.area.checkSlice .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Area1_checked :
    bittt_node_rmppmpStage0.area.checkSlice .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Area2_checked :
    bittt_node_rmppmpStage0.area.checkSlice .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Area3_checked :
    bittt_node_rmppmpStage0.area.checkSlice .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Area4_checked :
    bittt_node_rmppmpStage0.area.checkSlice .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Area5_checked :
    bittt_node_rmppmpStage0.area.checkSlice .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Area6_checked :
    bittt_node_rmppmpStage0.area.checkSlice .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Area7_checked :
    bittt_node_rmppmpStage0.area.checkSlice .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Area8_checked :
    bittt_node_rmppmpStage0.area.checkSlice .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Area9_checked :
    bittt_node_rmppmpStage0.area.checkSlice .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Area10_checked :
    bittt_node_rmppmpStage0.area.checkSlice .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Area11_checked :
    bittt_node_rmppmpStage0.area.checkSlice .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Area12_checked :
    bittt_node_rmppmpStage0.area.checkSlice .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records (144,1) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Area_checked :
    bittt_node_rmppmpStage0.area.check .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmppmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 1)] bittt_node_rmppmpStage0Records_eq (by decide +kernel) bittt_node_rmppmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppmpStage0Area0_checked, bittt_node_rmppmpStage0Area1_checked, bittt_node_rmppmpStage0Area2_checked, bittt_node_rmppmpStage0Area3_checked, bittt_node_rmppmpStage0Area4_checked, bittt_node_rmppmpStage0Area5_checked, bittt_node_rmppmpStage0Area6_checked, bittt_node_rmppmpStage0Area7_checked, bittt_node_rmppmpStage0Area8_checked, bittt_node_rmppmpStage0Area9_checked, bittt_node_rmppmpStage0Area10_checked, bittt_node_rmppmpStage0Area11_checked, bittt_node_rmppmpStage0Area12_checked]

theorem bittt_node_rmppmpStage0Factors0_checked :
    (listSlice bittt_node_rmppmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Factors1_checked :
    (listSlice bittt_node_rmppmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Factors2_checked :
    (listSlice bittt_node_rmppmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Factors3_checked :
    (listSlice bittt_node_rmppmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Factors4_checked :
    (listSlice bittt_node_rmppmpStage0.coordinate.factors (32,1)).all (CoordinateFactor.check .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppmpStage0Factors_checked : bittt_node_rmppmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppmpStage0Factors0_checked, bittt_node_rmppmpStage0Factors1_checked, bittt_node_rmppmpStage0Factors2_checked, bittt_node_rmppmpStage0Factors3_checked, bittt_node_rmppmpStage0Factors4_checked]

def bittt_node_rmppmpStage0CutData1 : List Cut := (bittt_node_rmppmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmppmpStage0CutBox1 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmppmpStage0Cut1_checked : fastRefineBox (bittt_node_rmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0CutData1 = some bittt_node_rmppmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmppmpStage0CutData2 : List Cut := (bittt_node_rmppmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmppmpStage0CutBox2 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (693303) 1000000), (mkRat (247103) 250000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (224191) 500000), (mkRat (11027) 12500)), ((mkRat (450947) 1000000), (mkRat (845813) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmppmpStage0Cut2_checked : fastRefineBox (bittt_node_rmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmpStage0CutBox1 bittt_node_rmppmpStage0CutData2 = some bittt_node_rmppmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmppmpStage0CutData3 : List Cut := (bittt_node_rmppmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmppmpStage0CutBox3 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (693303) 1000000), (mkRat (247103) 250000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (391901) 500000), 1), ((mkRat (332981) 500000), (mkRat (33437) 40000)), ((mkRat (332981) 500000), (mkRat (845813) 1000000)), ((mkRat (820149) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmppmpStage0Cut3_checked : fastRefineBox (bittt_node_rmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmpStage0CutBox2 bittt_node_rmppmpStage0CutData3 = some bittt_node_rmppmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmppmpStage0CutData4 : List Cut := (bittt_node_rmppmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmppmpStage0CutBox4 : Box := [((mkRat (693303) 1000000), (mkRat (476743) 500000)), ((mkRat (693303) 1000000), (mkRat (247103) 250000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (1524) 15625), (mkRat (312161) 1000000)), ((mkRat (170601) 1000000), (mkRat (765307) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (391901) 500000), 1), ((mkRat (332981) 500000), (mkRat (33437) 40000)), ((mkRat (332981) 500000), (mkRat (845813) 1000000)), ((mkRat (820149) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmppmpStage0Cut4_checked : fastRefineBox (bittt_node_rmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmpStage0CutBox3 bittt_node_rmppmpStage0CutData4 = some bittt_node_rmppmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmppmpStage0CutData5 : List Cut := (bittt_node_rmppmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmppmpStage0CutBox5 : Box := [((mkRat (693303) 1000000), (mkRat (476743) 500000)), ((mkRat (693303) 1000000), (mkRat (247103) 250000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (1524) 15625), (mkRat (312161) 1000000)), ((mkRat (170601) 1000000), (mkRat (758467) 1000000)), ((mkRat (175029) 500000), (mkRat (907) 1000)), ((mkRat (9409) 100000), (mkRat (312161) 1000000)), ((mkRat (391901) 500000), 1), ((mkRat (332981) 500000), (mkRat (33437) 40000)), ((mkRat (332981) 500000), (mkRat (845813) 1000000)), ((mkRat (820149) 1000000), 1), ((mkRat (14511) 50000), (mkRat (420709) 500000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmppmpStage0Cut5_checked : fastRefineBox (bittt_node_rmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmpStage0CutBox4 bittt_node_rmppmpStage0CutData5 = some bittt_node_rmppmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmppmpStage0CutData6 : List Cut := (bittt_node_rmppmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmppmpStage0CutBox6 : Box := [((mkRat (693303) 1000000), (mkRat (476743) 500000)), ((mkRat (693303) 1000000), (mkRat (247103) 250000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (1524) 15625), (mkRat (312161) 1000000)), ((mkRat (170601) 1000000), (mkRat (758467) 1000000)), ((mkRat (175029) 500000), (mkRat (907) 1000)), ((mkRat (9409) 100000), (mkRat (312161) 1000000)), ((mkRat (391901) 500000), 1), ((mkRat (332981) 500000), (mkRat (33437) 40000)), ((mkRat (332981) 500000), (mkRat (845813) 1000000)), ((mkRat (820149) 1000000), 1), ((mkRat (286031) 500000), (mkRat (202379) 250000)), ((mkRat (566569) 1000000), (mkRat (402161) 500000))]
theorem bittt_node_rmppmpStage0Cut6_checked : fastRefineBox (bittt_node_rmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmpStage0CutBox5 bittt_node_rmppmpStage0CutData6 = some bittt_node_rmppmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmppmpStage0CutData7 : List Cut := (bittt_node_rmppmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmppmpStage0CutBox7 : Box := [((mkRat (693303) 1000000), (mkRat (476743) 500000)), ((mkRat (693303) 1000000), (mkRat (247103) 250000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (1524) 15625), (mkRat (3316) 15625)), ((mkRat (174817) 500000), (mkRat (758467) 1000000)), ((mkRat (46491) 100000), (mkRat (907) 1000)), ((mkRat (9409) 100000), (mkRat (67999) 250000)), ((mkRat (391901) 500000), 1), ((mkRat (332981) 500000), (mkRat (33437) 40000)), ((mkRat (332981) 500000), (mkRat (845813) 1000000)), ((mkRat (820149) 1000000), 1), ((mkRat (286031) 500000), (mkRat (202379) 250000)), ((mkRat (566569) 1000000), (mkRat (402161) 500000))]
theorem bittt_node_rmppmpStage0Cut7_checked : fastRefineBox (bittt_node_rmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmpStage0CutBox6 bittt_node_rmppmpStage0CutData7 = some bittt_node_rmppmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmppmpStage0CutData8 : List Cut := (bittt_node_rmppmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmppmpStage0CutBox8 : Box := [((mkRat (693303) 1000000), (mkRat (476743) 500000)), ((mkRat (693303) 1000000), (mkRat (476743) 500000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (1524) 15625), (mkRat (3316) 15625)), ((mkRat (236737) 500000), (mkRat (37903) 50000)), ((mkRat (547473) 1000000), (mkRat (438179) 500000)), ((mkRat (9409) 100000), (mkRat (67999) 250000)), ((mkRat (391901) 500000), 1), ((mkRat (332981) 500000), (mkRat (33437) 40000)), ((mkRat (332981) 500000), (mkRat (845813) 1000000)), ((mkRat (820149) 1000000), 1), ((mkRat (286031) 500000), (mkRat (202379) 250000)), ((mkRat (566569) 1000000), (mkRat (402161) 500000))]
theorem bittt_node_rmppmpStage0Cut8_checked : fastRefineBox (bittt_node_rmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmpStage0CutBox7 bittt_node_rmppmpStage0CutData8 = some bittt_node_rmppmpStage0CutBox8 := by
  decide +kernel

theorem bittt_node_rmppmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0.coordinate.updates = some bittt_node_rmppmpStage0.coordinate.final := by
  let chunks := bittt_node_rmppmpStage0CutData1 ++ (bittt_node_rmppmpStage0CutData2 ++ (bittt_node_rmppmpStage0CutData3 ++ (bittt_node_rmppmpStage0CutData4 ++ (bittt_node_rmppmpStage0CutData5 ++ (bittt_node_rmppmpStage0CutData6 ++ (bittt_node_rmppmpStage0CutData7 ++ (bittt_node_rmppmpStage0CutData8)))))))
  have hUpdates : chunks = bittt_node_rmppmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmppmpStage0CutBox8 = bittt_node_rmppmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmpStage0Input updates = some bittt_node_rmppmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmppmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmppmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmppmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmppmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmppmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmppmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmppmpStage0Cut7_checked (bittt_node_rmppmpStage0Cut8_checked)))))))))

theorem bittt_node_rmppmpStage0Coordinate_checked :
    bittt_node_rmppmpStage0.coordinate.check .bittt bittt_node_rmppmpStage0Input bittt_node_rmppmpStage0Facts5 bittt_node_rmppmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmppmpStage0Factors_checked bittt_node_rmppmpStage0Cuts_checked

theorem bittt_node_rmppmpStage0_checked : bittt_node_rmppmpStage0.check .bittt bittt_node_rmppmpStage0Input (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rmppmpStage0Signs_checked bittt_node_rmppmpStage0Area_checked (bittt_node_rmppmpStage0Records_eq ▸ bittt_node_rmppmpStage0Coordinate_checked)

theorem bittt_node_rmppmpEnd_checked : bittt_node_rmppmpEnd.check .bittt [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))] (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rmppmpStage0_checked
  decide +kernel

def bittt_node_rmppmp : Branch :=
  .coordinateEnd bittt_node_rmppmpEnd

theorem bittt_node_rmppmp_checked : bittt_node_rmppmp.check .bittt [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))] (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  change bittt_node_rmppmpEnd.check .bittt [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))] (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true
  rw [bittt_node_rmppmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
