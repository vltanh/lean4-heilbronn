module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpppp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmppppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (21499) 250000)),
    .box (0, 3, 9) true ((mkRat (-28595917557) 226750000000)),
    .box (0, 4, 5) false ((mkRat (6413152847) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-20410765609) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 5, 7) true ((mkRat (114231157) 1250000000)),
    .box (1, 5, 8) true ((mkRat (42769540927) 500000000000)),
    .box (4, 5, 7) true ((mkRat (3945174672519) 181400000000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (79764347) 125000000)),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((0, 5, 7), true),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((0, 5, 8), true),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((0, 5, 9), true),
    .plucker ⟨5, 0, 6, 7, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 3, 5, 7⟩ ((0, 6, 7), true),
    .plucker ⟨6, 0, 3, 5, 8⟩ ((0, 6, 8), true),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), true)],
    ⟨[(.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (5631180741) 22675000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (39084279) 62500000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (3464047247) 4535000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (79764347) 125000000)))], #[⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [3, 7, 1, 8, 25], ⟨areaIndex (0, 5, 7), true, ((mkRat (1463) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [10, 2, 9, 3, 24], ⟨areaIndex (3, 6, 7), true, ((mkRat (1149) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [11, 2, 9, 4, 24], ⟨areaIndex (3, 6, 8), true, ((mkRat (1149) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [11, 3, 14, 0, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (141037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [14, 5, 15, 3, 27], ⟨areaIndex (3, 7, 9), true, ((mkRat (134079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [14, 6, 18, 3, 29], ⟨areaIndex (0, 7, 8), true, ((mkRat (61219) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 34, 20, 0, 31, 9, 28], ⟨areaIndex (0, 6, 7), true, ((mkRat (37657) 250000))⟩⟩,
    ⟨.relation (.six 5 7 0 3 4 6), [0, 20, 9, 31, 2, 16, 30], ⟨areaIndex (0, 4, 6), true, ((mkRat (261183) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 3 6 8), [2, 21, 33, 31, 4, 20, 30], ⟨areaIndex (0, 6, 8), true, ((mkRat (168149) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [34, 0, 26], ⟨areaIndex (0, 4, 7), true, ((mkRat (147041) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [32, 26, 37], ⟨areaIndex (0, 3, 6), false, ((mkRat (531797) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [12, 35, 19], ⟨areaIndex (3, 4, 7), true, ((mkRat (320079) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [13, 32, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (2637) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [24, 9, 38, 2, 3, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (77593) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [41, 13, 7, 1, 0, 38], ⟨areaIndex (0, 4, 5), true, ((mkRat (192233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 7, true⟩, [41, 13, 7, 1, 3, 37], ⟨areaIndex (0, 5, 7), true, ((mkRat (147707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 8, true⟩, [41, 13, 7, 1, 4, 39], ⟨areaIndex (0, 5, 8), true, ((mkRat (150771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [26, 43, 46, 1, 24, 42], ⟨areaIndex (3, 4, 5), false, ((mkRat (16661) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 7, true⟩, [26, 43, 46, 1, 26], ⟨areaIndex (3, 5, 7), false, ((mkRat (585343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [26, 44, 37, 2, 26], ⟨areaIndex (0, 3, 6), false, ((mkRat (130059) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 7, false⟩, [26, 44, 37, 2, 26], ⟨areaIndex (0, 6, 7), false, ((mkRat (48983) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [49, 20, 44, 13, 0, 45, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (19439) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 8, true⟩, [49, 20, 44, 13, 4, 47, 36], ⟨areaIndex (0, 6, 8), true, ((mkRat (5519) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [3, 7, 1, 37, 50], ⟨areaIndex (0, 5, 7), true, ((mkRat (150989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [44, 7, 2, 20, 51], ⟨areaIndex (3, 5, 6), true, ((mkRat (25761) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [14, 40, 18, 3, 29], ⟨areaIndex (0, 7, 8), true, ((mkRat (128381) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 42, 20, 0, 54, 9, 48], ⟨areaIndex (0, 6, 7), true, ((mkRat (36537) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [42, 0, 26], ⟨areaIndex (0, 4, 7), true, ((mkRat (332087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [55, 1, 7], ⟨areaIndex (0, 3, 6), true, ((mkRat (72261) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [44, 26, 57], ⟨areaIndex (0, 3, 6), false, ((mkRat (488179) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [55, 44, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (35123) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 4, false⟩, [24, 9, 52, 59, 24], ⟨areaIndex (0, 4, 6), false, ((mkRat (609307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [24, 9, 52, 59, 3, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (158429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [60, 55, 7, 1, 0, 52], ⟨areaIndex (0, 4, 5), true, ((mkRat (27363) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 7, true⟩, [60, 55, 7, 1, 3, 57], ⟨areaIndex (0, 5, 7), true, ((mkRat (167011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 8, true⟩, [60, 55, 7, 1, 4, 53], ⟨areaIndex (0, 5, 8), true, ((mkRat (34853) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [26, 61, 65, 1, 24, 42], ⟨areaIndex (3, 4, 5), false, ((mkRat (321637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 7, true⟩, [26, 61, 65, 1, 26], ⟨areaIndex (3, 5, 7), false, ((mkRat (566039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [26, 63, 57, 59, 26], ⟨areaIndex (0, 3, 6), false, ((mkRat (60617) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 7, false⟩, [26, 63, 57, 59, 26], ⟨areaIndex (0, 6, 7), false, ((mkRat (378577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [68, 20, 63, 55, 0, 64, 58], ⟨areaIndex (0, 4, 6), true, ((mkRat (170617) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 8, true⟩, [68, 20, 63, 55, 4, 66, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (117077) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [3, 7, 1, 57, 69], ⟨areaIndex (0, 5, 7), true, ((mkRat (2627) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [9, 57, 17, 59, 62], ⟨areaIndex (3, 6, 7), true, ((mkRat (40059) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [74, 7, 59, 20, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (3449) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [14, 58, 18, 3, 29], ⟨areaIndex (0, 7, 8), true, ((mkRat (133319) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 42, 20, 0, 73, 9, 67], ⟨areaIndex (0, 6, 7), true, ((mkRat (191741) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [75, 1, 7], ⟨areaIndex (0, 3, 6), true, ((mkRat (18523) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [74, 26, 77], ⟨areaIndex (0, 3, 6), false, ((mkRat (474073) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [75, 74, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (90901) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 4, false⟩, [24, 9, 71, 78, 24], ⟨areaIndex (0, 4, 6), false, ((mkRat (601983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [24, 9, 71, 78, 3, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (160793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [79, 75, 7, 1, 0, 71], ⟨areaIndex (0, 4, 5), true, ((mkRat (14459) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 7, true⟩, [79, 75, 7, 1, 3, 77], ⟨areaIndex (0, 5, 7), true, ((mkRat (173757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 8, true⟩, [79, 75, 7, 1, 4, 72], ⟨areaIndex (0, 5, 8), true, ((mkRat (91039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [26, 80, 84, 1, 24, 42], ⟨areaIndex (3, 4, 5), false, ((mkRat (317589) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 7, true⟩, [26, 80, 84, 1, 26], ⟨areaIndex (3, 5, 7), false, ((mkRat (559293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [26, 82, 77, 78, 26], ⟨areaIndex (0, 3, 6), false, ((mkRat (118379) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 7, false⟩, [26, 82, 77, 78, 26], ⟨areaIndex (0, 6, 7), false, ((mkRat (368889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [87, 20, 82, 75, 0, 83, 58], ⟨areaIndex (0, 4, 6), true, ((mkRat (352109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 8, true⟩, [87, 20, 82, 75, 4, 85, 76], ⟨areaIndex (0, 6, 8), true, ((mkRat (240567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [3, 7, 1, 77, 88], ⟨areaIndex (0, 5, 7), true, ((mkRat (86981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [9, 77, 17, 78, 81], ⟨areaIndex (3, 6, 7), true, ((mkRat (166979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [93, 7, 78, 20, 89], ⟨areaIndex (3, 5, 6), true, ((mkRat (116813) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 42, 20, 0, 92, 9, 86], ⟨areaIndex (0, 6, 7), true, ((mkRat (1219) 6250))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [94, 1, 7], ⟨areaIndex (0, 3, 6), true, ((mkRat (302813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [93, 26, 95], ⟨areaIndex (0, 3, 6), false, ((mkRat (464031) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [93, 26, 96], ⟨areaIndex (0, 6, 7), false, ((mkRat (178129) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [94, 93, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (47099) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 4, false⟩, [24, 9, 90, 96, 24], ⟨areaIndex (0, 4, 6), false, ((mkRat (297769) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [24, 9, 90, 96, 4, 11], ⟨areaIndex (3, 6, 8), true, ((mkRat (150327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [97, 94, 7, 1, 0, 90], ⟨areaIndex (0, 4, 5), true, ((mkRat (23853) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 7, true⟩, [97, 94, 7, 1, 3, 95], ⟨areaIndex (0, 5, 7), true, ((mkRat (178179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 8, true⟩, [97, 94, 7, 1, 4, 91], ⟨areaIndex (0, 5, 8), true, ((mkRat (187303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [26, 99, 103, 1, 24, 42], ⟨areaIndex (3, 4, 5), false, ((mkRat (629871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 7, true⟩, [26, 99, 103, 1, 26], ⟨areaIndex (3, 5, 7), false, ((mkRat (554871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [106, 20, 93, 94, 0, 102, 58], ⟨areaIndex (0, 4, 6), true, ((mkRat (35871) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 8, true⟩, [106, 20, 93, 94, 4, 104, 76], ⟨areaIndex (0, 6, 8), true, ((mkRat (121769) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [101, 96, 108], ⟨areaIndex (0, 3, 8), true, ((mkRat (348339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [11, 96, 9, 109, 24], ⟨areaIndex (3, 6, 8), true, ((mkRat (75289) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [9, 95, 17, 96, 100], ⟨areaIndex (3, 6, 7), true, ((mkRat (1077) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [111, 7, 96, 20, 98], ⟨areaIndex (3, 5, 6), true, ((mkRat (124031) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 42, 20, 0, 103, 9, 105], ⟨areaIndex (0, 6, 7), true, ((mkRat (39461) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [112, 1, 7], ⟨areaIndex (0, 3, 6), true, ((mkRat (310031) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [111, 26, 113], ⟨areaIndex (0, 3, 6), false, ((mkRat (18257) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [111, 26, 114], ⟨areaIndex (0, 6, 7), false, ((mkRat (343699) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [110, 114, 108], ⟨areaIndex (0, 3, 8), true, ((mkRat (704147) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [112, 111, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (389351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 4, false⟩, [24, 9, 107, 114, 24], ⟨areaIndex (0, 4, 6), false, ((mkRat (3677) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [24, 9, 107, 114, 117, 11], ⟨areaIndex (3, 6, 8), true, ((mkRat (15331) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [24, 9, 107, 114, 5, 12], ⟨areaIndex (3, 6, 9), true, ((mkRat (94189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [115, 112, 7, 1, 0, 107], ⟨areaIndex (0, 4, 5), true, ((mkRat (4877) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 7, true⟩, [115, 112, 7, 1, 3, 113], ⟨areaIndex (0, 5, 7), true, ((mkRat (18161) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 8, true⟩, [115, 112, 7, 1, 117, 108], ⟨areaIndex (0, 5, 8), true, ((mkRat (193097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [26, 118, 123, 1, 24, 42], ⟨areaIndex (3, 4, 5), false, ((mkRat (625753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 7, true⟩, [26, 118, 123, 1, 26], ⟨areaIndex (3, 5, 7), false, ((mkRat (6893) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [126, 20, 111, 112, 0, 122, 58], ⟨areaIndex (0, 4, 6), true, ((mkRat (363909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 8, true⟩, [126, 20, 111, 112, 117, 124, 76], ⟨areaIndex (0, 6, 8), true, ((mkRat (62067) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [120, 114, 128], ⟨areaIndex (0, 3, 8), true, ((mkRat (711609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [11, 114, 9, 129, 24], ⟨areaIndex (3, 6, 8), true, ((mkRat (15401) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [9, 113, 17, 114, 119], ⟨areaIndex (3, 6, 7), true, ((mkRat (35643) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [131, 7, 114, 20, 116], ⟨areaIndex (3, 5, 6), true, ((mkRat (8257) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 42, 20, 0, 123, 9, 125], ⟨areaIndex (0, 6, 7), true, ((mkRat (99557) 500000))⟩⟩,
    ⟨.relation (.six 5 7 0 3 6 9), [114, 22, 121, 123, 5, 20, 126], ⟨areaIndex (0, 6, 9), true, ((mkRat (200349) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [132, 1, 7], ⟨areaIndex (0, 3, 6), true, ((mkRat (9941) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [131, 26, 133], ⟨areaIndex (0, 3, 6), false, ((mkRat (448721) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [131, 26, 135], ⟨areaIndex (0, 6, 7), false, ((mkRat (329723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [131, 135, 133], ⟨areaIndex (0, 3, 7), true, ((mkRat (695441) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [26, 135, 133], ⟨areaIndex (3, 6, 7), false, ((mkRat (38603) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [130, 135, 128], ⟨areaIndex (0, 3, 8), true, ((mkRat (72039) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [132, 131, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (403327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 4, false⟩, [24, 9, 127, 135, 24], ⟨areaIndex (0, 4, 6), false, ((mkRat (580239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [24, 9, 127, 135, 140, 11], ⟨areaIndex (3, 6, 8), true, ((mkRat (39277) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [136, 132, 7, 1, 0, 127], ⟨areaIndex (0, 4, 5), true, ((mkRat (124557) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 7, true⟩, [136, 132, 7, 1, 138, 133], ⟨areaIndex (0, 5, 7), true, ((mkRat (185401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [136, 132, 7, 1, 26, 139], ⟨areaIndex (3, 5, 7), false, ((mkRat (8557) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [26, 141, 145, 1, 24, 42], ⟨areaIndex (3, 4, 5), false, ((mkRat (621203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 8, false⟩, [27, 143, 128, 135, 27], ⟨areaIndex (0, 6, 8), false, ((mkRat (121881) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [146, 20, 131, 132, 0, 144, 58], ⟨areaIndex (0, 4, 6), true, ((mkRat (184571) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [9, 133, 17, 135, 142], ⟨areaIndex (3, 6, 7), true, ((mkRat (184873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [150, 7, 135, 20, 137], ⟨areaIndex (3, 5, 6), true, ((mkRat (141869) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 7 8 9), [14, 134, 23, 135, 15, 133, 148], ⟨areaIndex (3, 7, 9), true, ((mkRat (34221) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 42, 20, 0, 145, 9, 147], ⟨areaIndex (0, 6, 7), true, ((mkRat (10057) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [151, 1, 7], ⟨areaIndex (0, 3, 6), true, ((mkRat (327869) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [150, 26, 153], ⟨areaIndex (0, 3, 6), false, ((mkRat (440037) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [150, 26, 154], ⟨areaIndex (0, 6, 7), false, ((mkRat (78327) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [150, 154, 153], ⟨areaIndex (0, 3, 7), true, ((mkRat (356941) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [26, 154, 153], ⟨areaIndex (3, 6, 7), false, ((mkRat (297041) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [17, 149, 156], ⟨areaIndex (0, 4, 7), true, ((mkRat (167417) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [12, 152, 19], ⟨areaIndex (3, 4, 7), true, ((mkRat (80721) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [151, 150, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (209871) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 4, false⟩, [24, 9, 149, 154, 24], ⟨areaIndex (0, 4, 6), false, ((mkRat (285241) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [155, 151, 7, 1, 0, 149], ⟨areaIndex (0, 4, 5), true, ((mkRat (7973) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 7, true⟩, [155, 151, 7, 1, 157, 153], ⟨areaIndex (0, 5, 7), true, ((mkRat (96693) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [155, 151, 7, 1, 26, 158], ⟨areaIndex (3, 5, 7), false, ((mkRat (33729) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [26, 161, 164, 1, 24, 160], ⟨areaIndex (3, 4, 5), false, ((mkRat (122261) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [165, 20, 150, 151, 0, 163, 159], ⟨areaIndex (0, 4, 6), true, ((mkRat (376541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [9, 153, 17, 154, 162], ⟨areaIndex (3, 6, 7), true, ((mkRat (193137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [168, 7, 154, 20, 156], ⟨areaIndex (3, 5, 6), true, ((mkRat (154651) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 160, 20, 0, 164, 9, 166], ⟨areaIndex (0, 6, 7), true, ((mkRat (103019) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [169, 1, 7], ⟨areaIndex (0, 3, 6), true, ((mkRat (340651) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [168, 26, 170], ⟨areaIndex (0, 3, 6), false, ((mkRat (683) 1600))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [168, 26, 171], ⟨areaIndex (0, 6, 7), false, ((mkRat (146131) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [168, 171, 170], ⟨areaIndex (0, 3, 7), true, ((mkRat (369913) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [26, 171, 170], ⟨areaIndex (3, 6, 7), false, ((mkRat (279361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 4, false⟩, [24, 9, 167, 171, 24], ⟨areaIndex (0, 4, 6), false, ((mkRat (5577) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 7, true⟩, [172, 169, 7, 1, 174, 170], ⟨areaIndex (0, 5, 7), true, ((mkRat (51517) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [172, 169, 7, 1, 26, 175], ⟨areaIndex (3, 5, 7), false, ((mkRat (263491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [172, 169, 7, 1, 176, 9], ⟨areaIndex (4, 5, 6), false, ((mkRat (73609) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 7, true⟩, [178, 20, 168, 169, 174, 177], ⟨areaIndex (0, 6, 7), true, ((mkRat (41217) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [26, 171, 180], ⟨areaIndex (3, 6, 7), false, ((mkRat (139657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [9, 180, 17, 171, 176], ⟨areaIndex (3, 6, 7), true, ((mkRat (204783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [9, 180, 17, 171, 181], ⟨areaIndex (0, 4, 6), true, ((mkRat (81777) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [182, 7, 171, 20, 173], ⟨areaIndex (3, 5, 6), true, ((mkRat (173561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [17, 7, 183, 20, 179], ⟨areaIndex (0, 6, 7), true, ((mkRat (108637) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [184, 1, 7], ⟨areaIndex (0, 3, 6), true, ((mkRat (359561) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [182, 26, 185], ⟨areaIndex (0, 3, 6), false, ((mkRat (403993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [182, 186, 185], ⟨areaIndex (0, 3, 7), true, ((mkRat (390809) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [26, 186, 185], ⟨areaIndex (3, 6, 7), false, ((mkRat (49843) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [184, 182, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (29459) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 7, true⟩, [187, 184, 7, 1, 188, 185], ⟨areaIndex (0, 5, 7), true, ((mkRat (114973) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [187, 184, 7, 1, 26, 189], ⟨areaIndex (3, 5, 7), false, ((mkRat (503103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 7, false⟩, [26, 190, 191, 1, 26], ⟨areaIndex (0, 5, 7), false, ((mkRat (130853) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 5, true⟩, [192, 20, 182, 184, 1, 193], ⟨areaIndex (0, 5, 6), false, ((mkRat (89613) 1000000))⟩⟩]⟩, .interval 7 194⟩

def bittt_node_rpmppppEndInput : Box := [((mkRat (21189) 50000), 1), ((mkRat (21189) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]

def bittt_node_rpmppppEndFacts0 : List SFact := (Bracket.fact (0, 3, 5) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))

def bittt_node_rpmppppEndSignData1 : List SignStep := (bittt_node_rpmppppEnd.signs.drop 0).take 8
def bittt_node_rpmppppEndFacts1 : List SFact := bittt_node_rpmppppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppppEndFacts0
theorem bittt_node_rpmppppEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts0 bittt_node_rpmppppEndSignData1 = some bittt_node_rpmppppEndFacts1 := by
  decide +kernel

def bittt_node_rpmppppEndSignData2 : List SignStep := (bittt_node_rpmppppEnd.signs.drop 8).take 8
def bittt_node_rpmppppEndFacts2 : List SFact := bittt_node_rpmppppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppppEndFacts1
theorem bittt_node_rpmppppEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts1 bittt_node_rpmppppEndSignData2 = some bittt_node_rpmppppEndFacts2 := by
  decide +kernel

def bittt_node_rpmppppEndSignData3 : List SignStep := (bittt_node_rpmppppEnd.signs.drop 16).take 8
def bittt_node_rpmppppEndFacts3 : List SFact := bittt_node_rpmppppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppppEndFacts2
theorem bittt_node_rpmppppEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts2 bittt_node_rpmppppEndSignData3 = some bittt_node_rpmppppEndFacts3 := by
  decide +kernel

def bittt_node_rpmppppEndSignData4 : List SignStep := (bittt_node_rpmppppEnd.signs.drop 24).take 8
def bittt_node_rpmppppEndFacts4 : List SFact := bittt_node_rpmppppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppppEndFacts3
theorem bittt_node_rpmppppEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts3 bittt_node_rpmppppEndSignData4 = some bittt_node_rpmppppEndFacts4 := by
  decide +kernel

def bittt_node_rpmppppEndSignData5 : List SignStep := (bittt_node_rpmppppEnd.signs.drop 32).take 8
def bittt_node_rpmppppEndFacts5 : List SFact := bittt_node_rpmppppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppppEndFacts4
theorem bittt_node_rpmppppEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts4 bittt_node_rpmppppEndSignData5 = some bittt_node_rpmppppEndFacts5 := by
  decide +kernel

theorem bittt_node_rpmppppEndSigns_checked :
    replaySigns .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts0 bittt_node_rpmppppEnd.signs = some bittt_node_rpmppppEndFacts5 := by
  let chunks := bittt_node_rpmppppEndSignData1 ++ (bittt_node_rpmppppEndSignData2 ++ (bittt_node_rpmppppEndSignData3 ++ (bittt_node_rpmppppEndSignData4 ++ (bittt_node_rpmppppEndSignData5))))
  have hSteps : chunks = bittt_node_rpmppppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts0 steps = some bittt_node_rpmppppEndFacts5)
    hSteps (replaySigns_compose bittt_node_rpmppppEndSigns1_checked (replaySigns_compose bittt_node_rpmppppEndSigns2_checked (replaySigns_compose bittt_node_rpmppppEndSigns3_checked (replaySigns_compose bittt_node_rpmppppEndSigns4_checked (bittt_node_rpmppppEndSigns5_checked)))))

theorem bittt_node_rpmppppEndSeeds0_checked :
    (listSlice bittt_node_rpmppppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndSeeds1_checked :
    (listSlice bittt_node_rpmppppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndSeeds2_checked :
    (listSlice bittt_node_rpmppppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndSeeds3_checked :
    (listSlice bittt_node_rpmppppEnd.area.seeds (24,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndSeeds_checked : bittt_node_rpmppppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppppEndSeeds0_checked, bittt_node_rpmppppEndSeeds1_checked, bittt_node_rpmppppEndSeeds2_checked, bittt_node_rpmppppEndSeeds3_checked]

def bittt_node_rpmppppEndRecords : Array Endpoint := #[⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (5631180741) 22675000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨36, false, ((mkRat (39084279) 62500000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨345, false, ((mkRat (3464047247) 4535000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨357, false, ((mkRat (79764347) 125000000))⟩,
    ⟨57, true, ((mkRat (1463) 12500))⟩,
    ⟨367, true, ((mkRat (1149) 8000))⟩,
    ⟨368, true, ((mkRat (1149) 8000))⟩,
    ⟨347, true, ((mkRat (141037) 500000))⟩,
    ⟨379, true, ((mkRat (134079) 1000000))⟩,
    ⟨78, true, ((mkRat (61219) 500000))⟩,
    ⟨67, true, ((mkRat (37657) 250000))⟩,
    ⟨46, true, ((mkRat (261183) 1000000))⟩,
    ⟨68, true, ((mkRat (168149) 1000000))⟩,
    ⟨47, true, ((mkRat (147041) 500000))⟩,
    ⟨36, false, ((mkRat (531797) 1000000))⟩,
    ⟨347, true, ((mkRat (320079) 1000000))⟩,
    ⟨357, true, ((mkRat (2637) 8000))⟩,
    ⟨367, true, ((mkRat (77593) 500000))⟩,
    ⟨45, true, ((mkRat (192233) 1000000))⟩,
    ⟨57, true, ((mkRat (147707) 1000000))⟩,
    ⟨58, true, ((mkRat (150771) 1000000))⟩,
    ⟨345, false, ((mkRat (16661) 25000))⟩,
    ⟨357, false, ((mkRat (585343) 1000000))⟩,
    ⟨36, false, ((mkRat (130059) 250000))⟩,
    ⟨67, false, ((mkRat (48983) 125000))⟩,
    ⟨46, true, ((mkRat (19439) 62500))⟩,
    ⟨68, true, ((mkRat (5519) 25000))⟩,
    ⟨57, true, ((mkRat (150989) 1000000))⟩,
    ⟨356, true, ((mkRat (25761) 250000))⟩,
    ⟨78, true, ((mkRat (128381) 1000000))⟩,
    ⟨67, true, ((mkRat (36537) 200000))⟩,
    ⟨47, true, ((mkRat (332087) 1000000))⟩,
    ⟨36, true, ((mkRat (72261) 250000))⟩,
    ⟨36, false, ((mkRat (488179) 1000000))⟩,
    ⟨357, true, ((mkRat (35123) 100000))⟩,
    ⟨46, false, ((mkRat (609307) 1000000))⟩,
    ⟨367, true, ((mkRat (158429) 1000000))⟩,
    ⟨45, true, ((mkRat (27363) 125000))⟩,
    ⟨57, true, ((mkRat (167011) 1000000))⟩,
    ⟨58, true, ((mkRat (34853) 200000))⟩,
    ⟨345, false, ((mkRat (321637) 500000))⟩,
    ⟨357, false, ((mkRat (566039) 1000000))⟩,
    ⟨36, false, ((mkRat (60617) 125000))⟩,
    ⟨67, false, ((mkRat (378577) 1000000))⟩,
    ⟨46, true, ((mkRat (170617) 500000))⟩,
    ⟨68, true, ((mkRat (117077) 500000))⟩,
    ⟨57, true, ((mkRat (2627) 15625))⟩,
    ⟨367, true, ((mkRat (40059) 250000))⟩,
    ⟨356, true, ((mkRat (3449) 31250))⟩,
    ⟨78, true, ((mkRat (133319) 1000000))⟩,
    ⟨67, true, ((mkRat (191741) 1000000))⟩,
    ⟨36, true, ((mkRat (18523) 62500))⟩,
    ⟨36, false, ((mkRat (474073) 1000000))⟩,
    ⟨357, true, ((mkRat (90901) 250000))⟩,
    ⟨46, false, ((mkRat (601983) 1000000))⟩,
    ⟨367, true, ((mkRat (160793) 1000000))⟩,
    ⟨45, true, ((mkRat (14459) 62500))⟩,
    ⟨57, true, ((mkRat (173757) 1000000))⟩,
    ⟨58, true, ((mkRat (91039) 500000))⟩,
    ⟨345, false, ((mkRat (317589) 500000))⟩,
    ⟨357, false, ((mkRat (559293) 1000000))⟩,
    ⟨36, false, ((mkRat (118379) 250000))⟩,
    ⟨67, false, ((mkRat (368889) 1000000))⟩,
    ⟨46, true, ((mkRat (352109) 1000000))⟩,
    ⟨68, true, ((mkRat (240567) 1000000))⟩,
    ⟨57, true, ((mkRat (86981) 500000))⟩,
    ⟨367, true, ((mkRat (166979) 1000000))⟩,
    ⟨356, true, ((mkRat (116813) 1000000))⟩,
    ⟨67, true, ((mkRat (1219) 6250))⟩,
    ⟨36, true, ((mkRat (302813) 1000000))⟩,
    ⟨36, false, ((mkRat (464031) 1000000))⟩,
    ⟨67, false, ((mkRat (178129) 500000))⟩,
    ⟨357, true, ((mkRat (47099) 125000))⟩,
    ⟨46, false, ((mkRat (297769) 500000))⟩,
    ⟨368, true, ((mkRat (150327) 1000000))⟩,
    ⟨45, true, ((mkRat (23853) 100000))⟩,
    ⟨57, true, ((mkRat (178179) 1000000))⟩,
    ⟨58, true, ((mkRat (187303) 1000000))⟩,
    ⟨345, false, ((mkRat (629871) 1000000))⟩,
    ⟨357, false, ((mkRat (554871) 1000000))⟩,
    ⟨46, true, ((mkRat (35871) 100000))⟩,
    ⟨68, true, ((mkRat (121769) 500000))⟩,
    ⟨38, true, ((mkRat (348339) 500000))⟩,
    ⟨368, true, ((mkRat (75289) 500000))⟩,
    ⟨367, true, ((mkRat (1077) 6250))⟩,
    ⟨356, true, ((mkRat (124031) 1000000))⟩,
    ⟨67, true, ((mkRat (39461) 200000))⟩,
    ⟨36, true, ((mkRat (310031) 1000000))⟩,
    ⟨36, false, ((mkRat (18257) 40000))⟩,
    ⟨67, false, ((mkRat (343699) 1000000))⟩,
    ⟨38, true, ((mkRat (704147) 1000000))⟩,
    ⟨357, true, ((mkRat (389351) 1000000))⟩,
    ⟨46, false, ((mkRat (3677) 6250))⟩,
    ⟨368, true, ((mkRat (15331) 100000))⟩,
    ⟨369, true, ((mkRat (94189) 1000000))⟩,
    ⟨45, true, ((mkRat (4877) 20000))⟩,
    ⟨57, true, ((mkRat (18161) 100000))⟩,
    ⟨58, true, ((mkRat (193097) 1000000))⟩,
    ⟨345, false, ((mkRat (625753) 1000000))⟩,
    ⟨357, false, ((mkRat (6893) 12500))⟩,
    ⟨46, true, ((mkRat (363909) 1000000))⟩,
    ⟨68, true, ((mkRat (62067) 250000))⟩,
    ⟨38, true, ((mkRat (711609) 1000000))⟩,
    ⟨368, true, ((mkRat (15401) 100000))⟩,
    ⟨367, true, ((mkRat (35643) 200000))⟩,
    ⟨356, true, ((mkRat (8257) 62500))⟩,
    ⟨67, true, ((mkRat (99557) 500000))⟩,
    ⟨69, true, ((mkRat (200349) 1000000))⟩,
    ⟨36, true, ((mkRat (9941) 31250))⟩,
    ⟨36, false, ((mkRat (448721) 1000000))⟩,
    ⟨67, false, ((mkRat (329723) 1000000))⟩,
    ⟨37, true, ((mkRat (695441) 1000000))⟩,
    ⟨367, false, ((mkRat (38603) 125000))⟩,
    ⟨38, true, ((mkRat (72039) 100000))⟩,
    ⟨357, true, ((mkRat (403327) 1000000))⟩,
    ⟨46, false, ((mkRat (580239) 1000000))⟩,
    ⟨368, true, ((mkRat (39277) 250000))⟩,
    ⟨45, true, ((mkRat (124557) 500000))⟩,
    ⟨57, true, ((mkRat (185401) 1000000))⟩,
    ⟨357, false, ((mkRat (8557) 15625))⟩,
    ⟨345, false, ((mkRat (621203) 1000000))⟩,
    ⟨68, false, ((mkRat (121881) 250000))⟩,
    ⟨46, true, ((mkRat (184571) 500000))⟩,
    ⟨367, true, ((mkRat (184873) 1000000))⟩,
    ⟨356, true, ((mkRat (141869) 1000000))⟩,
    ⟨379, true, ((mkRat (34221) 250000))⟩,
    ⟨67, true, ((mkRat (10057) 50000))⟩,
    ⟨36, true, ((mkRat (327869) 1000000))⟩,
    ⟨36, false, ((mkRat (440037) 1000000))⟩,
    ⟨67, false, ((mkRat (78327) 250000))⟩,
    ⟨37, true, ((mkRat (356941) 500000))⟩,
    ⟨367, false, ((mkRat (297041) 1000000))⟩,
    ⟨47, true, ((mkRat (167417) 500000))⟩,
    ⟨347, true, ((mkRat (80721) 250000))⟩,
    ⟨357, true, ((mkRat (209871) 500000))⟩,
    ⟨46, false, ((mkRat (285241) 500000))⟩,
    ⟨45, true, ((mkRat (7973) 31250))⟩,
    ⟨57, true, ((mkRat (96693) 500000))⟩,
    ⟨357, false, ((mkRat (33729) 62500))⟩,
    ⟨345, false, ((mkRat (122261) 200000))⟩,
    ⟨46, true, ((mkRat (376541) 1000000))⟩,
    ⟨367, true, ((mkRat (193137) 1000000))⟩,
    ⟨356, true, ((mkRat (154651) 1000000))⟩,
    ⟨67, true, ((mkRat (103019) 500000))⟩,
    ⟨36, true, ((mkRat (340651) 1000000))⟩,
    ⟨36, false, ((mkRat (683) 1600))⟩,
    ⟨67, false, ((mkRat (146131) 500000))⟩,
    ⟨37, true, ((mkRat (369913) 500000))⟩,
    ⟨367, false, ((mkRat (279361) 1000000))⟩,
    ⟨46, false, ((mkRat (5577) 10000))⟩,
    ⟨57, true, ((mkRat (51517) 250000))⟩,
    ⟨357, false, ((mkRat (263491) 500000))⟩,
    ⟨456, false, ((mkRat (73609) 250000))⟩,
    ⟨67, true, ((mkRat (41217) 200000))⟩,
    ⟨367, false, ((mkRat (139657) 500000))⟩,
    ⟨367, true, ((mkRat (204783) 1000000))⟩,
    ⟨46, true, ((mkRat (81777) 200000))⟩,
    ⟨356, true, ((mkRat (173561) 1000000))⟩,
    ⟨67, true, ((mkRat (108637) 500000))⟩,
    ⟨36, true, ((mkRat (359561) 1000000))⟩,
    ⟨36, false, ((mkRat (403993) 1000000))⟩,
    ⟨37, true, ((mkRat (390809) 500000))⟩,
    ⟨367, false, ((mkRat (49843) 200000))⟩,
    ⟨357, true, ((mkRat (29459) 62500))⟩,
    ⟨57, true, ((mkRat (114973) 500000))⟩,
    ⟨357, false, ((mkRat (503103) 1000000))⟩,
    ⟨57, false, ((mkRat (130853) 500000))⟩,
    ⟨56, false, ((mkRat (89613) 1000000))⟩]
theorem bittt_node_rpmppppEndRecords_eq : bittt_node_rpmppppEndRecords = bittt_node_rpmppppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmppppEndArea0_checked :
    bittt_node_rpmppppEnd.area.checkSlice .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 bittt_node_rpmppppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndArea1_checked :
    bittt_node_rpmppppEnd.area.checkSlice .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 bittt_node_rpmppppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndArea2_checked :
    bittt_node_rpmppppEnd.area.checkSlice .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 bittt_node_rpmppppEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndArea3_checked :
    bittt_node_rpmppppEnd.area.checkSlice .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 bittt_node_rpmppppEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndArea4_checked :
    bittt_node_rpmppppEnd.area.checkSlice .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 bittt_node_rpmppppEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndArea5_checked :
    bittt_node_rpmppppEnd.area.checkSlice .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 bittt_node_rpmppppEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndArea6_checked :
    bittt_node_rpmppppEnd.area.checkSlice .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 bittt_node_rpmppppEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndArea7_checked :
    bittt_node_rpmppppEnd.area.checkSlice .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 bittt_node_rpmppppEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndArea8_checked :
    bittt_node_rpmppppEnd.area.checkSlice .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 bittt_node_rpmppppEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndArea9_checked :
    bittt_node_rpmppppEnd.area.checkSlice .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 bittt_node_rpmppppEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndArea10_checked :
    bittt_node_rpmppppEnd.area.checkSlice .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 bittt_node_rpmppppEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndArea11_checked :
    bittt_node_rpmppppEnd.area.checkSlice .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 bittt_node_rpmppppEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndArea12_checked :
    bittt_node_rpmppppEnd.area.checkSlice .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 bittt_node_rpmppppEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndArea13_checked :
    bittt_node_rpmppppEnd.area.checkSlice .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 bittt_node_rpmppppEndRecords (156,8) = true := by
  decide +kernel

theorem bittt_node_rpmppppEndArea_checked :
    bittt_node_rpmppppEnd.area.check .bittt bittt_node_rpmppppEndInput bittt_node_rpmppppEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmppppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 8)] bittt_node_rpmppppEndRecords_eq (by decide +kernel) bittt_node_rpmppppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppppEndArea0_checked, bittt_node_rpmppppEndArea1_checked, bittt_node_rpmppppEndArea2_checked, bittt_node_rpmppppEndArea3_checked, bittt_node_rpmppppEndArea4_checked, bittt_node_rpmppppEndArea5_checked, bittt_node_rpmppppEndArea6_checked, bittt_node_rpmppppEndArea7_checked, bittt_node_rpmppppEndArea8_checked, bittt_node_rpmppppEndArea9_checked, bittt_node_rpmppppEndArea10_checked, bittt_node_rpmppppEndArea11_checked, bittt_node_rpmppppEndArea12_checked, bittt_node_rpmppppEndArea13_checked]

theorem bittt_node_rpmppppEnd_checked : bittt_node_rpmppppEnd.check .bittt bittt_node_rpmppppEndInput (Bracket.fact (0, 3, 5) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmppppEndSigns_checked bittt_node_rpmppppEndArea_checked
  rw [← bittt_node_rpmppppEndRecords_eq]
  decide +kernel

def bittt_node_rpmpppp : Branch :=
  .area bittt_node_rpmppppEnd

theorem bittt_node_rpmpppp_checked : bittt_node_rpmpppp.check .bittt [((mkRat (21189) 50000), 1), ((mkRat (21189) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))] (Bracket.fact (0, 3, 5) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))) = true := by
  change bittt_node_rpmppppEnd.check .bittt bittt_node_rpmppppEndInput (Bracket.fact (0, 3, 5) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))) = true
  rw [bittt_node_rpmppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
