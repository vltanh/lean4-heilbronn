module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmppppmpm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmppppmpmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-102288927451) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-64421060427) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-207632957701) 1000000000000)),
    .box (0, 5, 7) false ((mkRat (-200772183313) 1000000000000)),
    .box (0, 5, 8) false ((mkRat (-34254815201) 500000000000)),
    .box (0, 5, 9) false ((mkRat (-78675459143) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-36936937) 5000000000)),
    .box (1, 5, 8) true ((mkRat (11754194111) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-24356581061) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-18444208001) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-265151104383) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-28266794083) 125000000000)),
    .box (2, 5, 9) false ((mkRat (-1253575407) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-222054106253) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-188158176963) 1000000000000)),
    .box (4, 5, 6) true ((mkRat (-12270868463) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-124737619857) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-65902988697) 1000000000000)),
    .box (5, 6, 8) true ((mkRat (1083229993) 20000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (243808167083) 1000000000000)),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((5, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (705843) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (74921) 200000))),
    (.floor (0, 2, 5) true, ((mkRat (17627487801) 100000000000))),
    (.floor (0, 2, 9) true, ((mkRat (155910601) 1000000000))),
    (.floor (0, 3, 4) true, ((mkRat (901885514973) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (418607675747) 1000000000000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 9) true, ((mkRat (102288927451) 500000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (468451471091) 1000000000000))),
    (.floor (0, 4, 8) false, ((mkRat (97557) 500000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (395207) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (874319) 1000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (426209) 500000))),
    (.cap (0, 2, 4) true .box, ((mkRat (895777) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (48551711) 50000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (37753187) 50000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (46935643689) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (431535911) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (166002479) 250000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (3681491) 5000000))),
    (.cap (0, 5, 9) false .box, ((mkRat (306576820271) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (143678962381) 200000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (532080703761) 1000000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (54816297791) 100000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (26675649071) 50000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [21, 8, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (181137) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [46, 27, 19], ⟨areaIndex (0, 1, 6), false, ((mkRat (333209) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [50, 40, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (566713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 9⟩), [13, 3, 0, 19, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (143967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [10, 18, 62, 16, 50], ⟨areaIndex (0, 4, 6), true, ((mkRat (4771) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [10, 19, 13, 63, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (29411) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [23, 2, 26, 0, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (2787) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 8, 9⟩), [25, 5, 28, 1, 45], ⟨areaIndex (1, 4, 9), true, ((mkRat (12937) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [30, 10, 34, 6, 61], ⟨areaIndex (2, 3, 4), true, ((mkRat (2551) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [34, 12, 40, 10, 58], ⟨areaIndex (0, 3, 9), true, ((mkRat (69547) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [33, 1, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (48709) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [33, 1, 25, 10, 56], ⟨areaIndex (0, 4, 8), true, ((mkRat (75983) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [41, 1, 25, 15, 52], ⟨areaIndex (1, 4, 7), true, ((mkRat (52343) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [33, 20, 40, 70, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (56517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 5, 66, 68, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (3169) 25000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 8), [69, 20, 33, 5, 25, 68, 53], ⟨areaIndex (1, 3, 8), true, ((mkRat (195197) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [65, 19, 35, 5, 26, 68, 54], ⟨areaIndex (1, 3, 6), true, ((mkRat (32873) 200000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 5 6), [29, 19, 35, 9, 31, 68, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (108159) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [11, 22, 35, 59, 64, 21, 55], ⟨areaIndex (0, 5, 6), true, ((mkRat (60063) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [18, 73, 20, 75, 19, 74, 43], ⟨areaIndex (6, 8, 9), true, ((mkRat (93953) 1000000))⟩⟩,
    ⟨.relation (.six 1 4 0 3 8 9), [40, 1, 20, 69, 68, 25, 50], ⟨areaIndex (1, 4, 9), true, ((mkRat (63793) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 24, 67, 2, 10, 21, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (120239) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 1 6 9), [3, 36, 19, 80, 5, 35, 49], ⟨areaIndex (1, 6, 9), true, ((mkRat (33663) 250000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 39, 71, 68, 4, 34, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (138587) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [69, 77, 10, 26, 1, 35, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (69539) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 9), [82, 77, 68, 26, 5, 35, 43], ⟨areaIndex (5, 6, 9), true, ((mkRat (107061) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [33, 77, 70, 35, 12, 83, 48], ⟨areaIndex (5, 6, 8), true, ((mkRat (163023) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 72, 69, 20, 1, 40, 48], ⟨areaIndex (1, 8, 9), true, ((mkRat (178861) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 2, 77], ⟨areaIndex (0, 1, 6), true, ((mkRat (153063) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [81, 46, 19], ⟨areaIndex (0, 1, 6), false, ((mkRat (312383) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [32, 10, 51], ⟨areaIndex (0, 3, 7), true, ((mkRat (317813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 10, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (107043) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 19, 78], ⟨areaIndex (0, 8, 9), true, ((mkRat (279953) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 82, 86], ⟨areaIndex (1, 3, 8), true, ((mkRat (25653) 62500))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [76, 31, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (294159) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 40, 72], ⟨areaIndex (3, 4, 8), true, ((mkRat (149517) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [87, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (93931) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 9, true⟩, [43, 75, 64, 87, 5, 82], ⟨areaIndex (1, 6, 9), true, ((mkRat (78247) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [43, 75, 64, 87, 90, 79, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (19147) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [44, 24, 14, 2, 12, 92, 94], ⟨areaIndex (3, 5, 8), true, ((mkRat (83639) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [44, 24, 14, 2, 68, 82, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (29461) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [88, 26, 77, 2, 5, 96], ⟨areaIndex (1, 5, 9), true, ((mkRat (633) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [88, 26, 77, 2, 90, 79, 97], ⟨areaIndex (4, 5, 9), true, ((mkRat (176139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 3, false⟩, [46, 96, 19, 87, 0, 68], ⟨areaIndex (0, 3, 6), true, ((mkRat (176913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [49, 35, 77, 102, 5, 82, 100], ⟨areaIndex (1, 6, 9), true, ((mkRat (24799) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [49, 35, 77, 102, 90, 34, 101], ⟨areaIndex (4, 6, 9), true, ((mkRat (76881) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [50, 40, 91, 68, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (1768) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [50, 40, 91, 68, 1, 69, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (39081) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [50, 40, 91, 68, 70, 94], ⟨areaIndex (4, 8, 9), true, ((mkRat (29823) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [53, 104, 19, 95, 10, 68], ⟨areaIndex (0, 3, 6), true, ((mkRat (46223) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [54, 84, 19, 77, 6, 93, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (12351) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [57, 35, 31, 109, 6, 49], ⟨areaIndex (0, 3, 6), false, ((mkRat (241541) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [58, 107, 40, 34, 35, 83, 85], ⟨areaIndex (5, 6, 9), true, ((mkRat (56619) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 9, 8, 4, 1), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 8, 9) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 8, 9) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 9) false [5, 6]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (0, 4, 9) false .box), ((mkRat (3681491) 5000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 9) false .box), ((mkRat (365213662727) 1000000000000))⟩⟩) ⟨areaIndex (0, 1, 9), areaIndex (0, 1, 4), areaIndex (0, 4, 9), (mkRat (20164) 15625)⟩, [5, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (240733) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [46, 103, 19], ⟨areaIndex (0, 1, 6), false, ((mkRat (280513) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [109, 31, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (30951) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 40, 107], ⟨areaIndex (3, 4, 8), true, ((mkRat (76323) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [75, 2, 26, 0, 113], ⟨areaIndex (1, 3, 5), true, ((mkRat (36063) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [26, 5, 103, 2, 113], ⟨areaIndex (1, 5, 9), true, ((mkRat (147929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [115, 1, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (3978) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [115, 1, 25, 10, 56], ⟨areaIndex (0, 4, 8), true, ((mkRat (158859) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 5, 106, 68, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (146719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [34, 91, 40, 112, 105], ⟨areaIndex (4, 8, 9), true, ((mkRat (62581) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [116, 19, 35, 5, 26, 68, 54], ⟨areaIndex (1, 3, 6), true, ((mkRat (33867) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [11, 22, 35, 59, 108, 21, 55], ⟨areaIndex (0, 5, 6), true, ((mkRat (3907) 31250))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [18, 99, 91, 35, 19, 98, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (104133) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [118, 123, 10, 26, 1, 35, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (35413) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [115, 123, 119, 35, 12, 125, 48], ⟨areaIndex (5, 6, 8), true, ((mkRat (6839) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 121, 118, 91, 1, 40, 48], ⟨areaIndex (1, 8, 9), true, ((mkRat (1911) 10000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 2, 123], ⟨areaIndex (0, 1, 6), true, ((mkRat (19439) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [117, 46, 2], ⟨areaIndex (0, 5, 9), false, ((mkRat (611489) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 19, 124], ⟨areaIndex (0, 8, 9), true, ((mkRat (290133) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 120, 127], ⟨areaIndex (1, 3, 8), true, ((mkRat (430819) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 40, 121], ⟨areaIndex (3, 4, 8), true, ((mkRat (155581) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [128, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (47717) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [43, 122, 108, 128, 112, 106, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (21311) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [44, 24, 14, 2, 12, 131, 132], ⟨areaIndex (3, 5, 8), true, ((mkRat (13419) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [44, 24, 14, 2, 68, 120, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (149219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [113, 26, 123, 2, 43, 110], ⟨areaIndex (0, 3, 5), false, ((mkRat (11696) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [113, 26, 123, 2, 112, 106, 134], ⟨areaIndex (4, 5, 9), true, ((mkRat (212569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [137, 35, 123, 108, 5, 120, 117], ⟨areaIndex (1, 6, 9), true, ((mkRat (53753) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [137, 35, 123, 108, 112, 34, 138], ⟨areaIndex (4, 6, 9), true, ((mkRat (170797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [50, 40, 130, 68, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (27779) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [50, 40, 130, 68, 1, 118, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (161371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [50, 40, 130, 68, 119, 132], ⟨areaIndex (4, 8, 9), true, ((mkRat (127649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [53, 140, 19, 133, 10, 68], ⟨areaIndex (0, 3, 6), true, ((mkRat (46507) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [129, 111, 19, 123, 6, 114, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (15741) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [57, 35, 31, 145, 6, 137], ⟨areaIndex (0, 3, 6), false, ((mkRat (239387) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [58, 143, 40, 34, 35, 125, 126], ⟨areaIndex (5, 6, 9), true, ((mkRat (115073) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [46, 139, 19], ⟨areaIndex (0, 1, 6), false, ((mkRat (272203) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [145, 31, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (38991) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 40, 143], ⟨areaIndex (3, 4, 8), true, ((mkRat (313649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [122, 2, 26, 0, 148], ⟨areaIndex (1, 3, 5), true, ((mkRat (29901) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [26, 5, 139, 2, 148], ⟨areaIndex (1, 5, 9), true, ((mkRat (31057) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [150, 1, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (258103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [150, 1, 25, 10, 56], ⟨areaIndex (0, 4, 8), true, ((mkRat (3221) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 5, 142, 68, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (74313) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [34, 130, 40, 112, 141], ⟨areaIndex (4, 8, 9), true, ((mkRat (129159) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [151, 19, 35, 5, 26, 68, 129], ⟨areaIndex (1, 3, 6), true, ((mkRat (34119) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [11, 22, 35, 59, 144, 21, 55], ⟨areaIndex (0, 5, 6), true, ((mkRat (125171) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [18, 136, 130, 35, 19, 135, 137], ⟨areaIndex (6, 8, 9), true, ((mkRat (21587) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [153, 158, 10, 26, 1, 35, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (142129) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [150, 158, 154, 35, 12, 160, 48], ⟨areaIndex (5, 6, 8), true, ((mkRat (172859) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 156, 153, 130, 1, 40, 48], ⟨areaIndex (1, 8, 9), true, ((mkRat (49431) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 2, 158], ⟨areaIndex (0, 1, 6), true, ((mkRat (311171) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [152, 46, 2], ⟨areaIndex (0, 5, 9), false, ((mkRat (604133) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 19, 159], ⟨areaIndex (0, 8, 9), true, ((mkRat (58787) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 155, 162], ⟨areaIndex (1, 3, 8), true, ((mkRat (8787) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 40, 156], ⟨areaIndex (3, 4, 8), true, ((mkRat (315159) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [163, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (95479) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [43, 157, 144, 163, 112, 142, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (171989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [44, 24, 14, 2, 12, 166, 167], ⟨areaIndex (3, 5, 8), true, ((mkRat (108383) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [44, 24, 14, 2, 68, 155, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (37417) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [148, 26, 158, 2, 43, 146], ⟨areaIndex (0, 3, 5), false, ((mkRat (185033) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [148, 26, 158, 2, 112, 142, 169], ⟨areaIndex (4, 5, 9), true, ((mkRat (108933) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [172, 35, 158, 144, 5, 155, 152], ⟨areaIndex (1, 6, 9), true, ((mkRat (218827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [172, 35, 158, 144, 112, 34, 173], ⟨areaIndex (4, 6, 9), true, ((mkRat (43299) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [50, 40, 165, 68, 1, 153, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (261) 1600))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [50, 40, 165, 68, 154, 167], ⟨areaIndex (4, 8, 9), true, ((mkRat (26119) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [53, 175, 19, 168, 10, 68], ⟨areaIndex (0, 3, 6), true, ((mkRat (93031) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [164, 147, 19, 158, 6, 149, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (126701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [57, 35, 31, 179, 6, 172], ⟨areaIndex (0, 3, 6), false, ((mkRat (7394) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [58, 177, 40, 34, 35, 160, 161], ⟨areaIndex (5, 6, 9), true, ((mkRat (28871) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [46, 174, 19], ⟨areaIndex (0, 1, 6), false, ((mkRat (540591) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [179, 31, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (312701) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 40, 177], ⟨areaIndex (3, 4, 8), true, ((mkRat (63319) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [157, 2, 26, 0, 182], ⟨areaIndex (1, 3, 5), true, ((mkRat (150777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [26, 5, 174, 2, 182], ⟨areaIndex (1, 5, 9), true, ((mkRat (157037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [184, 1, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (259341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [184, 1, 25, 10, 56], ⟨areaIndex (0, 4, 8), true, ((mkRat (64729) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [184, 165, 40, 188, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (65599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 5, 176, 68, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (149289) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [185, 19, 35, 5, 26, 68, 164], ⟨areaIndex (1, 3, 6), true, ((mkRat (43217) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [11, 22, 35, 59, 178, 21, 55], ⟨areaIndex (0, 5, 6), true, ((mkRat (5007) 40000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [18, 171, 165, 35, 19, 170, 172], ⟨areaIndex (6, 8, 9), true, ((mkRat (55107) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [187, 192, 10, 26, 1, 35, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (28457) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [184, 192, 188, 35, 12, 194, 48], ⟨areaIndex (5, 6, 8), true, ((mkRat (347) 2000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 189, 187, 165, 1, 40, 48], ⟨areaIndex (1, 8, 9), true, ((mkRat (200591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 2, 192], ⟨areaIndex (0, 1, 6), true, ((mkRat (12447) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [186, 46, 2], ⟨areaIndex (0, 5, 9), false, ((mkRat (602381) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 19, 193], ⟨areaIndex (0, 8, 9), true, ((mkRat (148107) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 190, 196], ⟨areaIndex (1, 3, 8), true, ((mkRat (1384) 3125))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 40, 189], ⟨areaIndex (3, 4, 8), true, ((mkRat (158599) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [197, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (190961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [43, 191, 178, 197, 112, 176, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (433) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [44, 24, 14, 2, 12, 200, 201], ⟨areaIndex (3, 5, 8), true, ((mkRat (217721) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [44, 24, 14, 2, 68, 190, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (2341) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [182, 26, 192, 2, 43, 180], ⟨areaIndex (0, 3, 5), false, ((mkRat (368671) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [182, 26, 192, 2, 112, 176, 203], ⟨areaIndex (4, 5, 9), true, ((mkRat (219623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [206, 35, 192, 178, 5, 190, 186], ⟨areaIndex (1, 6, 9), true, ((mkRat (219947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [206, 35, 192, 178, 112, 34, 207], ⟨areaIndex (4, 6, 9), true, ((mkRat (43487) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [50, 40, 199, 68, 1, 187, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (40979) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [50, 40, 199, 68, 188, 201], ⟨areaIndex (4, 8, 9), true, ((mkRat (33039) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [53, 209, 19, 202, 10, 68], ⟨areaIndex (0, 3, 6), true, ((mkRat (186063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [198, 181, 19, 192, 6, 183, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (126919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [57, 35, 31, 213, 6, 206], ⟨areaIndex (0, 3, 6), false, ((mkRat (471373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [58, 211, 40, 34, 35, 194, 195], ⟨areaIndex (5, 6, 9), true, ((mkRat (115623) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [46, 208, 19], ⟨areaIndex (0, 1, 6), false, ((mkRat (539471) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [213, 31, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (312919) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 40, 211], ⟨areaIndex (3, 4, 8), true, ((mkRat (79539) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [191, 2, 26, 0, 216], ⟨areaIndex (1, 3, 5), true, ((mkRat (151481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [26, 5, 208, 2, 216], ⟨areaIndex (1, 5, 9), true, ((mkRat (39389) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [218, 1, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (259997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [218, 1, 25, 10, 56], ⟨areaIndex (0, 4, 8), true, ((mkRat (324463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [218, 199, 40, 222, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (6627) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 5, 210, 68, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (37397) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [219, 19, 35, 5, 26, 68, 198], ⟨areaIndex (1, 3, 6), true, ((mkRat (4337) 25000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [11, 22, 35, 59, 212, 21, 55], ⟨areaIndex (0, 5, 6), true, ((mkRat (15647) 125000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [18, 205, 199, 35, 19, 204, 206], ⟨areaIndex (6, 8, 9), true, ((mkRat (111179) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [221, 226, 10, 26, 1, 35, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (142367) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [218, 226, 222, 35, 12, 228, 48], ⟨areaIndex (5, 6, 8), true, ((mkRat (86919) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 223, 221, 199, 1, 40, 48], ⟨areaIndex (1, 8, 9), true, ((mkRat (25297) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 2, 226], ⟨areaIndex (0, 1, 6), true, ((mkRat (38897) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [220, 46, 2], ⟨areaIndex (0, 5, 9), false, ((mkRat (300931) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 19, 227], ⟨areaIndex (0, 8, 9), true, ((mkRat (297179) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 224, 230], ⟨areaIndex (1, 3, 8), true, ((mkRat (111241) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 40, 223], ⟨areaIndex (3, 4, 8), true, ((mkRat (15927) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [44, 24, 14, 2, 12, 234, 235], ⟨areaIndex (3, 5, 8), true, ((mkRat (436643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [44, 24, 14, 2, 68, 224, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (74947) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [216, 26, 226, 2, 43, 214], ⟨areaIndex (0, 3, 5), false, ((mkRat (736479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [238, 35, 226, 212, 5, 224, 220], ⟨areaIndex (1, 6, 9), true, ((mkRat (220347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [50, 40, 233, 68, 1, 221, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (32859) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [50, 40, 233, 68, 222, 235], ⟨areaIndex (4, 8, 9), true, ((mkRat (33247) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [232, 215, 19, 226, 6, 217, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (126981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [57, 35, 31, 242, 6, 238], ⟨areaIndex (0, 3, 6), false, ((mkRat (470803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [58, 241, 40, 34, 35, 228, 229], ⟨areaIndex (5, 6, 9), true, ((mkRat (7231) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [46, 239, 19], ⟨areaIndex (0, 1, 6), false, ((mkRat (539071) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [242, 31, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (312981) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 40, 241], ⟨areaIndex (3, 4, 8), true, ((mkRat (79747) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [225, 2, 26, 0, 245], ⟨areaIndex (1, 3, 5), true, ((mkRat (151699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [26, 5, 239, 2, 245], ⟨areaIndex (1, 5, 9), true, ((mkRat (78871) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [247, 1, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (260347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [247, 1, 25, 10, 56], ⟨areaIndex (0, 4, 8), true, ((mkRat (324899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [247, 233, 40, 251, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (133173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 5, 240, 68, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (149731) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [248, 19, 35, 5, 26, 68, 232], ⟨areaIndex (1, 3, 6), true, ((mkRat (173663) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [18, 237, 233, 35, 19, 236, 238], ⟨areaIndex (6, 8, 9), true, ((mkRat (13949) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [250, 226, 10, 26, 1, 35, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (142411) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [247, 226, 251, 35, 12, 256, 48], ⟨areaIndex (5, 6, 8), true, ((mkRat (174019) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 252, 250, 233, 1, 40, 48], ⟨areaIndex (1, 8, 9), true, ((mkRat (203201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [249, 46, 2], ⟨areaIndex (0, 5, 9), false, ((mkRat (150419) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 19, 255], ⟨areaIndex (0, 8, 9), true, ((mkRat (37199) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 253, 258], ⟨areaIndex (1, 3, 8), true, ((mkRat (111483) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 40, 252], ⟨areaIndex (3, 4, 8), true, ((mkRat (319173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [44, 24, 14, 2, 12, 261, 262], ⟨areaIndex (3, 5, 8), true, ((mkRat (218603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [44, 24, 14, 2, 68, 253, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (18741) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [245, 26, 226, 2, 43, 243], ⟨areaIndex (0, 3, 5), false, ((mkRat (147237) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [265, 35, 226, 212, 5, 253, 249], ⟨areaIndex (1, 6, 9), true, ((mkRat (220511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [50, 40, 260, 68, 1, 250, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (164479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [50, 40, 260, 68, 251, 262], ⟨areaIndex (4, 8, 9), true, ((mkRat (33343) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [259, 244, 19, 226, 6, 246, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (63501) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [57, 35, 31, 269, 6, 265], ⟨areaIndex (0, 3, 6), false, ((mkRat (470609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [58, 268, 40, 34, 35, 256, 257], ⟨areaIndex (5, 6, 9), true, ((mkRat (14467) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [46, 266, 19], ⟨areaIndex (0, 1, 6), false, ((mkRat (538907) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [269, 31, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (156501) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 40, 268], ⟨areaIndex (3, 4, 8), true, ((mkRat (79843) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [254, 2, 26, 0, 272], ⟨areaIndex (1, 3, 5), true, ((mkRat (151777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [26, 5, 266, 2, 272], ⟨areaIndex (1, 5, 9), true, ((mkRat (78909) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [274, 1, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (65127) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [274, 1, 25, 10, 56], ⟨areaIndex (0, 4, 8), true, ((mkRat (325101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [274, 260, 40, 278, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (8341) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 5, 267, 68, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (749) 5000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [275, 19, 35, 5, 26, 68, 259], ⟨areaIndex (1, 3, 6), true, ((mkRat (173729) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [18, 264, 260, 35, 19, 263, 265], ⟨areaIndex (6, 8, 9), true, ((mkRat (27941) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [277, 226, 10, 26, 1, 35, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (142431) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [274, 226, 278, 35, 12, 283, 48], ⟨areaIndex (5, 6, 8), true, ((mkRat (87051) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 279, 277, 260, 1, 40, 48], ⟨areaIndex (1, 8, 9), true, ((mkRat (203567) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [276, 46, 2], ⟨areaIndex (0, 5, 9), false, ((mkRat (376) 625))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 19, 282], ⟨areaIndex (0, 8, 9), true, ((mkRat (74441) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 280, 285], ⟨areaIndex (1, 3, 8), true, ((mkRat (446367) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 40, 279], ⟨areaIndex (3, 4, 8), true, ((mkRat (9983) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [44, 24, 14, 2, 12, 288, 289], ⟨areaIndex (3, 5, 8), true, ((mkRat (218729) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [44, 24, 14, 2, 68, 280, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (18743) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [272, 26, 226, 2, 43, 270], ⟨areaIndex (0, 3, 5), false, ((mkRat (736071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [292, 35, 226, 212, 5, 280, 276], ⟨areaIndex (1, 6, 9), true, ((mkRat (27573) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [50, 40, 287, 68, 1, 277, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (164561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [50, 40, 287, 68, 278, 289], ⟨areaIndex (4, 8, 9), true, ((mkRat (133541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [286, 271, 19, 226, 6, 273, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (127009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [57, 35, 31, 296, 6, 292], ⟨areaIndex (0, 3, 6), false, ((mkRat (470533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [58, 295, 40, 34, 35, 283, 284], ⟨areaIndex (5, 6, 9), true, ((mkRat (57877) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [46, 293, 19], ⟨areaIndex (0, 1, 6), false, ((mkRat (269417) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [296, 31, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (313009) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 40, 295], ⟨areaIndex (3, 4, 8), true, ((mkRat (319541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [6, 278, 7, 12, 48], ⟨areaIndex (0, 2, 8), true, ((mkRat (298867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [281, 2, 26, 0, 299], ⟨areaIndex (1, 3, 5), true, ((mkRat (151809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [26, 5, 293, 2, 299], ⟨areaIndex (1, 5, 9), true, ((mkRat (39463) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [301, 1, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (260579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [301, 1, 25, 10, 56], ⟨areaIndex (0, 4, 8), true, ((mkRat (325189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [301, 287, 40, 306, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (16697) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 5, 294, 68, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (149831) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [303, 19, 35, 5, 26, 68, 286], ⟨areaIndex (1, 3, 6), true, ((mkRat (43439) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [18, 291, 287, 35, 19, 290, 292], ⟨areaIndex (6, 8, 9), true, ((mkRat (111837) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [305, 226, 10, 26, 1, 35, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (3561) 25000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [301, 226, 306, 35, 12, 311, 48], ⟨areaIndex (5, 6, 8), true, ((mkRat (87069) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 307, 305, 287, 1, 40, 48], ⟨areaIndex (1, 8, 9), true, ((mkRat (101861) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [304, 46, 2], ⟨areaIndex (0, 5, 9), false, ((mkRat (300783) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 19, 310], ⟨areaIndex (0, 8, 9), true, ((mkRat (297837) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 308, 313], ⟨areaIndex (1, 3, 8), true, ((mkRat (446553) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 40, 307], ⟨areaIndex (3, 4, 8), true, ((mkRat (39947) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [44, 24, 14, 2, 12, 316, 317], ⟨areaIndex (3, 5, 8), true, ((mkRat (87513) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [44, 24, 14, 2, 68, 308, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (149951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [299, 26, 226, 2, 43, 297], ⟨areaIndex (0, 3, 5), false, ((mkRat (368011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [320, 35, 226, 212, 5, 308, 304], ⟨areaIndex (1, 6, 9), true, ((mkRat (220617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [50, 40, 315, 68, 1, 305, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (164597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [50, 40, 315, 68, 306, 317], ⟨areaIndex (4, 8, 9), true, ((mkRat (33403) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [314, 298, 19, 226, 6, 300, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (31753) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [57, 35, 31, 324, 6, 320], ⟨areaIndex (0, 3, 6), false, ((mkRat (470501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [58, 323, 40, 34, 6, 7, 302], ⟨areaIndex (0, 2, 9), true, ((mkRat (88987) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [58, 323, 40, 34, 35, 311, 312], ⟨areaIndex (5, 6, 9), true, ((mkRat (115761) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [46, 321, 19], ⟨areaIndex (0, 1, 6), false, ((mkRat (538801) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [324, 31, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (78253) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 40, 323], ⟨areaIndex (3, 4, 8), true, ((mkRat (79903) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 6, 9⟩), [326, 231, 59, 19, 46], ⟨areaIndex (0, 2, 6), true, ((mkRat (52247) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [309, 2, 26, 0, 328], ⟨areaIndex (1, 3, 5), true, ((mkRat (151823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [26, 5, 321, 2, 328], ⟨areaIndex (1, 5, 9), true, ((mkRat (157867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [330, 1, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (260609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [330, 1, 25, 10, 56], ⟨areaIndex (0, 4, 8), true, ((mkRat (325227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [330, 315, 40, 335, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (33407) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 5, 322, 68, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (29969) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [332, 19, 35, 5, 26, 68, 314], ⟨areaIndex (1, 3, 6), true, ((mkRat (21721) 125000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [18, 319, 315, 35, 19, 318, 320], ⟨areaIndex (6, 8, 9), true, ((mkRat (27967) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 336, 334, 315, 1, 40, 48], ⟨areaIndex (1, 8, 9), true, ((mkRat (203789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [333, 46, 2], ⟨areaIndex (0, 5, 9), false, ((mkRat (601551) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 19, 339], ⟨areaIndex (0, 8, 9), true, ((mkRat (74467) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 337, 340], ⟨areaIndex (1, 3, 8), true, ((mkRat (223317) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 40, 336], ⟨areaIndex (3, 4, 8), true, ((mkRat (79907) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [44, 24, 14, 2, 12, 343, 344], ⟨areaIndex (3, 5, 8), true, ((mkRat (109403) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [44, 24, 14, 2, 68, 337, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (29991) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [328, 26, 226, 2, 43, 325], ⟨areaIndex (0, 3, 5), false, ((mkRat (736001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [347, 35, 226, 212, 5, 337, 333], ⟨areaIndex (1, 6, 9), true, ((mkRat (220631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [50, 40, 342, 68, 335, 344], ⟨areaIndex (4, 8, 9), true, ((mkRat (133643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [341, 327, 19, 226, 6, 329, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (127013) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [46, 348, 19], ⟨areaIndex (0, 1, 6), false, ((mkRat (538787) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 40, 349], ⟨areaIndex (3, 4, 8), true, ((mkRat (319643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [338, 2, 26, 0, 351], ⟨areaIndex (1, 3, 5), true, ((mkRat (151829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [32, 0, 334, 89, 48], ⟨areaIndex (1, 3, 7), true, ((mkRat (2881) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [352, 1, 25, 10, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (130311) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [352, 1, 25, 10, 56], ⟨areaIndex (0, 4, 8), true, ((mkRat (325243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [352, 342, 40, 356, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (2673) 20000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [353, 19, 35, 5, 26, 68, 341], ⟨areaIndex (1, 3, 6), true, ((mkRat (173773) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [18, 346, 342, 35, 19, 345, 347], ⟨areaIndex (6, 8, 9), true, ((mkRat (55941) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 19, 359], ⟨areaIndex (0, 8, 9), true, ((mkRat (148941) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [350, 22, 358], ⟨areaIndex (1, 2, 3), true, ((mkRat (196893) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 40, 357], ⟨areaIndex (3, 4, 8), true, ((mkRat (6393) 20000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 37, 359], ⟨areaIndex (3, 6, 8), true, ((mkRat (148941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 358, 212, 231, 10, 355], ⟨areaIndex (3, 4, 6), true, ((mkRat (41043) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 4, false⟩, [46, 348, 19, 231, 1, 53], ⟨areaIndex (0, 4, 6), false, ((mkRat (54369) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [46, 348, 19, 231, 89, 354, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (172473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [50, 40, 360, 68, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (547831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [50, 40, 360, 68, 356, 362], ⟨areaIndex (4, 8, 9), true, ((mkRat (133657) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 12 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 361 (1, 2, 3) true, [((mkRat (-196893) 500000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 362 (3, 4, 8) false, [((mkRat (-26393) 20000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 24 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 364 (3, 4, 6) true, [((mkRat (158957) 200000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 331 (0, 2, 6) true, [((mkRat (-52247) 500000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 366 (3, 6, 7) false, [((mkRat (-172473) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 231 (0, 1, 6) false, [((mkRat (-38897) 125000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 351 (0, 1, 6) false, [((mkRat (538787) 1000000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 368 (4, 8, 9) false, [((mkRat (-133657) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 34 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 5 (0, 1, 9) false, [((mkRat (-347) 500), []), (1, [0, 12])]⟩,
    ⟨.endpoint 35 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 212 (0, 3, 6) true, [((mkRat (-186063) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 14 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 17 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 19 (0, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 367 (0, 3, 9) true, [((mkRat (547831) 1000000), []), (1, [2, 12]), (-1, [13])]⟩,
    ⟨.endpoint 365 (0, 4, 6) false, [((mkRat (54369) 125000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 363 (3, 6, 8) false, [((mkRat (-148941) 500000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 38 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 32 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 41 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 25 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 42 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 40 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.endpoint 21 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩],
    [⟨0, 11, true, ((mkRat (755287) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (705959) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (50401) 62500))⟩,
    ⟨3, 10, true, ((mkRat (3973) 6250))⟩,
    ⟨4, 5, false, ((mkRat (764681) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (846311) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (64789) 500000))⟩,
    ⟨7, 6, false, ((mkRat (383459) 500000))⟩,
    ⟨8, 6, true, ((mkRat (38897) 125000))⟩,
    ⟨9, 6, false, ((mkRat (763199) 1000000))⟩,
    ⟨10, 13, false, ((mkRat (775487) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (2817) 5000))⟩,
    ⟨11, 13, true, ((mkRat (416247) 1000000))⟩,
    ⟨12, 0, true, ((mkRat (407077) 500000))⟩,
    ⟨12, 12, true, ((mkRat (347) 500))⟩,
    ⟨13, 7, false, ((mkRat (145129) 250000))⟩,
    ⟨14, 7, true, ((mkRat (218369) 1000000))⟩,
    ⟨15, 4, false, ((mkRat (26151) 125000))⟩,
    ⟨15, 5, true, ((mkRat (470639) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (245719) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (65263) 250000))⟩,
    ⟨18, 13, false, ((mkRat (379727) 500000))⟩,
    ⟨19, 6, false, ((mkRat (83047) 125000))⟩,
    ⟨20, 6, false, ((mkRat (645559) 1000000))⟩,
    ⟨21, 2, true, ((mkRat (4613) 40000))⟩,
    ⟨0, 11, true, ((mkRat (767309) 1000000))⟩,
    ⟨22, 10, false, ((mkRat (436167) 500000))⟩,
    ⟨23, 9, true, ((mkRat (502287) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (640319) 1000000))⟩,
    ⟨24, 9, false, ((mkRat (843259) 1000000))⟩,
    ⟨25, 0, false, ((mkRat (997823) 1000000))⟩,
    ⟨26, 4, true, ((mkRat (46601) 500000))⟩,
    ⟨4, 5, false, ((mkRat (95457) 125000))⟩,
    ⟨8, 6, true, ((mkRat (155927) 500000))⟩,
    ⟨27, 8, true, ((mkRat (407023) 500000))⟩,
    ⟨11, 13, true, ((mkRat (425397) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (347757) 500000))⟩,
    ⟨28, 12, false, ((mkRat (850131) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (289577) 500000))⟩,
    ⟨15, 4, false, ((mkRat (208803) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (9423) 20000))⟩,
    ⟨17, 7, true, ((mkRat (265443) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (379443) 500000))⟩,
    ⟨20, 6, false, ((mkRat (80203) 125000))⟩,
    ⟨29, 3, false, ((mkRat (193671) 500000))⟩,
    ⟨0, 11, true, ((mkRat (191961) 250000))⟩,
    ⟨1, 3, true, ((mkRat (34951) 125000))⟩,
    ⟨2, 1, false, ((mkRat (402927) 500000))⟩,
    ⟨22, 10, false, ((mkRat (436121) 500000))⟩,
    ⟨23, 9, true, ((mkRat (251307) 500000))⟩,
    ⟨3, 10, true, ((mkRat (640927) 1000000))⟩,
    ⟨24, 9, false, ((mkRat (421537) 500000))⟩,
    ⟨25, 0, false, ((mkRat (124207) 125000))⟩,
    ⟨26, 4, true, ((mkRat (93593) 1000000))⟩,
    ⟨30, 5, false, ((mkRat (381423) 500000))⟩,
    ⟨4, 5, false, ((mkRat (378489) 500000))⟩,
    ⟨8, 6, true, ((mkRat (156581) 500000))⟩,
    ⟨27, 8, true, ((mkRat (163537) 200000))⟩,
    ⟨11, 13, true, ((mkRat (428467) 1000000))⟩,
    ⟨12, 0, true, ((mkRat (102043) 125000))⟩,
    ⟨12, 12, true, ((mkRat (69843) 100000))⟩,
    ⟨28, 12, false, ((mkRat (106207) 125000))⟩,
    ⟨13, 7, false, ((mkRat (114467) 200000))⟩,
    ⟨15, 4, false, ((mkRat (20021) 100000))⟩,
    ⟨15, 5, true, ((mkRat (240863) 500000))⟩,
    ⟨17, 7, true, ((mkRat (133689) 500000))⟩,
    ⟨18, 13, false, ((mkRat (47423) 62500))⟩,
    ⟨20, 6, false, ((mkRat (641329) 1000000))⟩,
    ⟨29, 2, false, ((mkRat (247627) 1000000))⟩],
    [((mkRat (102043) 125000), (mkRat (124207) 125000)), ((mkRat (74921) 200000), (mkRat (402927) 500000)), ((mkRat (4613) 40000), (mkRat (247627) 1000000)), ((mkRat (34951) 125000), (mkRat (193671) 500000)), ((mkRat (93593) 1000000), (mkRat (20021) 100000)), ((mkRat (240863) 500000), (mkRat (378489) 500000)), ((mkRat (156581) 500000), (mkRat (641329) 1000000)), ((mkRat (133689) 500000), (mkRat (114467) 200000)), ((mkRat (163537) 200000), 1), ((mkRat (251307) 500000), (mkRat (421537) 500000)), ((mkRat (640927) 1000000), (mkRat (436121) 500000)), ((mkRat (191961) 250000), 1), ((mkRat (69843) 100000), (mkRat (106207) 125000)), ((mkRat (428467) 1000000), (mkRat (47423) 62500))]⟩⟩

def bittt_node_rmppppmpmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-27258654211) 125000000000)),
    .box (0, 4, 6) false ((mkRat (-9147261643) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-12641477667) 31250000000)),
    .box (0, 5, 7) false ((mkRat (-22510827877) 100000000000)),
    .box (0, 5, 8) false ((mkRat (-54270600001) 500000000000)),
    .box (0, 5, 9) false ((mkRat (-1845389489) 10000000000)),
    .box (1, 2, 9) true ((mkRat (-119269671837) 500000000000)),
    .box (1, 3, 5) false ((mkRat (8098501399) 100000000000)),
    .box (1, 3, 9) true ((mkRat (4413996553) 100000000000)),
    .box (1, 5, 6) true ((mkRat (5707331723) 62500000000)),
    .box (1, 5, 7) true ((mkRat (1426919559) 100000000000)),
    .box (1, 5, 8) true ((mkRat (-14169543641) 500000000000)),
    .box (1, 5, 9) true ((mkRat (3619385879) 100000000000)),
    .box (1, 6, 7) true ((mkRat (336329601) 200000000000)),
    .box (1, 6, 8) true ((mkRat (-125216220419) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (78333562663) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (5164557437) 125000000000)),
    .box (2, 4, 5) true ((mkRat (-51242180467) 500000000000)),
    .box (2, 4, 9) false ((mkRat (-4493411319) 62500000000)),
    .box (2, 5, 7) false ((mkRat (-30109652461) 100000000000)),
    .box (2, 5, 8) false ((mkRat (-32775298269) 125000000000)),
    .box (2, 5, 9) false ((mkRat (-44545215769) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-117404008039) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-233170162807) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (897095747) 100000000000)),
    .box (3, 6, 8) false ((mkRat (-69939690519) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (413251599) 12500000000)),
    .box (4, 5, 6) true ((mkRat (-2079212073) 50000000000)),
    .box (4, 5, 7) true ((mkRat (-66974346389) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-754646591) 6250000000)),
    .box (4, 6, 7) true ((mkRat (-50201738899) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (27619977663) 1000000000000)),
    .box (5, 6, 7) true ((mkRat (77542274591) 1000000000000)),
    .box (5, 6, 8) true ((mkRat (1785909197) 62500000000)),
    .box (5, 8, 9) false ((mkRat (5453922423) 125000000000)),
    .box (6, 8, 9) false ((mkRat (21222807501) 250000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(1, 5, 6), [], 3, ((1, 3, 6), false)⟩ 2 3 true,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .capacity ⟨(0, 7, 8), [6], 9, ((0, 7, 9), false)⟩ true ((mkRat (338930558411) 500000000000)),
    .plucker ⟨7, 0, 1, 3, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((5, 7, 9), false),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (102043) 125000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (65402113861) 125000000000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (18045696823) 100000000000))),
    (.floor (0, 3, 4) true, ((mkRat (452041831283) 500000000000))),
    (.floor (0, 3, 5) true, ((mkRat (43214859833) 100000000000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 9) true, ((mkRat (27258654211) 125000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (122781757673) 250000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (606027241) 2500000000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (124207) 125000))),
    (.cap (0, 1, 4) false .box, ((mkRat (24055293897) 62500000000))),
    (.cap (0, 1, 6) false .box, ((mkRat (79657551103) 125000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (124207) 125000))),
    (.cap (0, 1, 9) false .box, ((mkRat (13191652849) 15625000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (402927) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (4838771037) 5000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (29847375491) 40000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (5990195819) 8000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (37043403749) 40000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (53716569043) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (20548333589) 31250000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (91231649883) 125000000000))),
    (.cap (0, 5, 7) false .box, ((mkRat (354968423949) 500000000000))),
    (.cap (0, 5, 9) false .box, ((mkRat (603069387637) 1000000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (142837961291) 200000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (227595050749) 500000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (397557107299) 500000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (271498207417) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (10485769679) 20000000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (249922833831) 500000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [21, 8, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (45807) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [38, 12, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (404069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 4, 65, 64, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (53493) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [65, 3, 0, 15, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (189859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [23, 2, 26, 0, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (132707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 11, 39, 9, 62], ⟨areaIndex (0, 3, 9), true, ((mkRat (283473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 1, 25, 9, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (246249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 1, 25, 9, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (355721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [40, 1, 25, 14, 54], ⟨areaIndex (1, 4, 7), true, ((mkRat (54461) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [40, 5, 25, 18, 54], ⟨areaIndex (1, 7, 8), true, ((mkRat (113461) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [28, 15, 34, 66, 30, 65, 56], ⟨areaIndex (2, 3, 6), true, ((mkRat (11751) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [32, 19, 39, 14, 33, 18, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (2036) 15625))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 7), [70, 19, 31, 6, 72, 69, 55], ⟨areaIndex (1, 3, 7), true, ((mkRat (338977) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 8), [70, 20, 32, 6, 25, 69, 55], ⟨areaIndex (1, 3, 8), true, ((mkRat (98887) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [68, 17, 34, 6, 26, 69, 57], ⟨areaIndex (1, 3, 6), true, ((mkRat (85601) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [10, 22, 34, 64, 67, 21, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (25743) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [15, 77, 18, 78, 16, 76, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (116817) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [7, 24, 27, 2, 9, 21, 48], ⟨areaIndex (1, 3, 5), true, ((mkRat (35761) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [4, 39, 19, 77, 6, 37, 52], ⟨areaIndex (1, 7, 9), true, ((mkRat (44777) 250000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 39, 25, 69, 5, 33, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (76777) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [70, 79, 9, 26, 1, 34, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (142627) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 9), [83, 79, 69, 26, 6, 34, 43], ⟨areaIndex (5, 6, 9), true, ((mkRat (6961) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [32, 79, 71, 34, 11, 84, 49], ⟨areaIndex (5, 6, 8), true, ((mkRat (173573) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 5), [0, 85, 81, 17, 2, 36, 50], ⟨areaIndex (1, 6, 9), true, ((mkRat (151267) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [73, 17, 18, 87, 5, 41, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (51031) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 42, 32, 19, 71, 38, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (15453) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 75, 70, 20, 1, 39, 49], ⟨areaIndex (1, 8, 9), true, ((mkRat (207721) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 2, 79], ⟨areaIndex (0, 1, 6), true, ((mkRat (62943) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [87, 47, 17], ⟨areaIndex (0, 1, 6), false, ((mkRat (599999) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [38, 69, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (469473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 16, 80], ⟨areaIndex (0, 7, 8), true, ((mkRat (302817) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [38, 83, 82], ⟨areaIndex (1, 3, 7), true, ((mkRat (212831) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [39, 83, 90], ⟨areaIndex (1, 3, 8), true, ((mkRat (18171) 40000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [74, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (30351) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 38, 89], ⟨areaIndex (3, 4, 7), true, ((mkRat (34053) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 39, 75], ⟨areaIndex (3, 4, 8), true, ((mkRat (19769) 62500))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [39, 36, 88], ⟨areaIndex (3, 6, 8), true, ((mkRat (144031) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [91, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (196309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 7, true⟩, [43, 78, 67, 91, 4, 95], ⟨areaIndex (1, 6, 7), true, ((mkRat (25439) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 9, true⟩, [43, 78, 67, 91, 6, 83], ⟨areaIndex (1, 6, 9), true, ((mkRat (168207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [43, 78, 67, 91, 14, 72, 98], ⟨areaIndex (4, 6, 7), true, ((mkRat (248129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [43, 78, 67, 91, 71, 25, 99], ⟨areaIndex (4, 6, 8), true, ((mkRat (208991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [44, 24, 13, 2, 93, 95, 98], ⟨areaIndex (3, 5, 7), true, ((mkRat (392257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [44, 24, 13, 2, 11, 96, 99], ⟨areaIndex (3, 5, 8), true, ((mkRat (88181) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [44, 24, 13, 2, 69, 83, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (30731) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [44, 24, 13, 2, 94, 73, 40], ⟨areaIndex (5, 7, 8), true, ((mkRat (74321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [92, 26, 79, 2, 6, 103], ⟨areaIndex (1, 5, 9), true, ((mkRat (66821) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [92, 26, 79, 2, 14, 72, 104], ⟨areaIndex (4, 5, 7), true, ((mkRat (9487) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [46, 102, 15, 91, 0, 93], ⟨areaIndex (0, 3, 6), true, ((mkRat (112549) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 9, false⟩, [46, 102, 15, 91, 6, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (94409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [50, 34, 79, 112, 6, 83, 110], ⟨areaIndex (1, 6, 9), true, ((mkRat (51729) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [50, 34, 79, 112, 14, 98, 111], ⟨areaIndex (4, 6, 7), true, ((mkRat (126657) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [52, 100, 16, 112, 1, 70, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (33249) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [57, 85, 113, 79, 7, 97, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (62977) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 7, 8, false⟩, [57, 85, 113, 79, 94, 109, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (7023) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [61, 34, 30, 117, 7, 50], ⟨areaIndex (0, 3, 6), false, ((mkRat (14833) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [63, 41, 38, 36, 99, 105, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (4879) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 5, 8, true⟩, [63, 41, 38, 36, 107, 86, 109], ⟨areaIndex (5, 8, 9), true, ((mkRat (103829) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [47, 114, 113], ⟨areaIndex (0, 1, 6), false, ((mkRat (542941) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 112, 79], ⟨areaIndex (0, 3, 5), true, ((mkRat (446813) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [115, 101, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (542623) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 16, 118], ⟨areaIndex (0, 7, 8), true, ((mkRat (16323) 50000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [16, 113, 88], ⟨areaIndex (0, 8, 9), true, ((mkRat (289471) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [117, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (155977) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 39, 120], ⟨areaIndex (3, 4, 8), true, ((mkRat (21383) 62500))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [39, 108, 121], ⟨areaIndex (3, 5, 8), true, ((mkRat (454313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 4, 93, 64, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (238093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [78, 2, 26, 0, 122], ⟨areaIndex (1, 3, 5), true, ((mkRat (42289) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [26, 6, 114, 2, 122], ⟨areaIndex (1, 5, 9), true, ((mkRat (154317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [128, 1, 25, 9, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (54607) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [128, 1, 25, 9, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (197207) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [40, 1, 25, 124, 54], ⟨areaIndex (1, 4, 7), true, ((mkRat (58103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [40, 5, 25, 125, 54], ⟨areaIndex (1, 7, 8), true, ((mkRat (120173) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [127, 15, 34, 130, 30, 93, 56], ⟨areaIndex (2, 3, 6), true, ((mkRat (66777) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 8), [133, 126, 128, 6, 25, 69, 55], ⟨areaIndex (1, 3, 8), true, ((mkRat (117433) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [131, 113, 34, 6, 26, 69, 57], ⟨areaIndex (1, 3, 6), true, ((mkRat (88609) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [123, 22, 34, 64, 112, 21, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (135213) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 6 7), [35, 2, 15, 131, 93, 26, 119], ⟨areaIndex (1, 5, 7), true, ((mkRat (11237) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [98, 91, 124, 139, 93, 116, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (58151) 200000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [15, 129, 125, 34, 16, 106, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (146199) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [4, 39, 19, 138, 6, 37, 52], ⟨areaIndex (1, 7, 9), true, ((mkRat (93279) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [136, 113, 125, 114, 5, 41, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (8023) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 42, 128, 19, 134, 38, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (41189) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [131, 43, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (1463) 2000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 2, 140], ⟨areaIndex (0, 1, 6), true, ((mkRat (321213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [142, 148, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (88121) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 112, 140], ⟨areaIndex (0, 3, 5), true, ((mkRat (453311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 16, 143], ⟨areaIndex (0, 7, 8), true, ((mkRat (332199) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [38, 83, 144], ⟨areaIndex (1, 3, 7), true, ((mkRat (54139) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [137, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (159777) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 38, 146], ⟨areaIndex (3, 4, 7), true, ((mkRat (87689) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [39, 36, 145], ⟨areaIndex (3, 6, 8), true, ((mkRat (4912) 15625))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [148, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (100181) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 7, true⟩, [43, 131, 150, 2, 46, 93], ⟨areaIndex (0, 5, 7), false, ((mkRat (687561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 139, 112, 148, 9, 133], ⟨areaIndex (3, 4, 6), true, ((mkRat (111547) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [43, 139, 112, 148, 124, 135, 154], ⟨areaIndex (4, 6, 7), true, ((mkRat (134039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [43, 139, 112, 148, 134, 25, 128], ⟨areaIndex (4, 6, 8), true, ((mkRat (227291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 3, true⟩, [122, 26, 140, 2, 0, 139], ⟨areaIndex (1, 3, 5), true, ((mkRat (85093) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [122, 26, 140, 2, 9, 133, 158], ⟨areaIndex (3, 4, 5), true, ((mkRat (352177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [122, 26, 140, 2, 124, 135, 159], ⟨areaIndex (4, 5, 7), true, ((mkRat (10763) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [122, 26, 140, 2, 134, 25, 160], ⟨areaIndex (4, 5, 8), true, ((mkRat (167631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [46, 142, 15, 148, 0, 93], ⟨areaIndex (0, 3, 6), true, ((mkRat (28521) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 9, false⟩, [46, 142, 15, 148, 6, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (95017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [47, 114, 166, 148, 151, 136, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (154681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [147, 34, 140, 165, 149, 152, 141], ⟨areaIndex (1, 6, 7), true, ((mkRat (58677) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [147, 34, 140, 165, 6, 83, 132], ⟨areaIndex (1, 6, 9), true, ((mkRat (111251) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [147, 34, 140, 165, 9, 162], ⟨areaIndex (3, 4, 6), true, ((mkRat (224791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [147, 34, 140, 165, 124, 154, 163], ⟨areaIndex (4, 6, 7), true, ((mkRat (11277) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [147, 34, 140, 165, 134, 128, 164], ⟨areaIndex (4, 6, 8), true, ((mkRat (228717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 38, 19, 69, 134, 128, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (80689) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [52, 155, 16, 165, 1, 133, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (87109) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [61, 34, 30, 137, 7, 147], ⟨areaIndex (0, 3, 6), false, ((mkRat (232501) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 6, true⟩, [62, 173, 39, 33, 170, 155], ⟨areaIndex (3, 6, 9), true, ((mkRat (95637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [63, 41, 38, 176, 128, 172, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (164603) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [43, 161, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (73047) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [168, 148, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (353799) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [47, 169, 166], ⟨areaIndex (0, 1, 6), false, ((mkRat (526747) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 165, 140], ⟨areaIndex (0, 3, 5), true, ((mkRat (456381) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [171, 156, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (575287) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 16, 167], ⟨areaIndex (0, 7, 8), true, ((mkRat (340681) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 39, 177], ⟨areaIndex (3, 4, 8), true, ((mkRat (350603) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [39, 176, 145], ⟨areaIndex (3, 6, 8), true, ((mkRat (63401) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 179, 93, 64, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (119683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [11, 1, 134, 0, 49], ⟨areaIndex (0, 1, 8), true, ((mkRat (532783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [139, 2, 26, 0, 180], ⟨areaIndex (1, 3, 5), true, ((mkRat (87709) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [26, 6, 169, 2, 180], ⟨areaIndex (1, 5, 9), true, ((mkRat (161813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 133, 69, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (79213) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [162, 165, 34, 9, 178], ⟨areaIndex (3, 4, 6), true, ((mkRat (56277) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 8, 9⟩), [33, 185, 191, 39, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (96161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [184, 1, 25, 9, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (276631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [184, 1, 25, 9, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (49951) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [40, 1, 25, 182, 54], ⟨areaIndex (1, 4, 7), true, ((mkRat (4833) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [40, 179, 195, 183, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (6223) 50000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 8), [193, 16, 184, 148, 25, 165, 60], ⟨areaIndex (0, 4, 6), true, ((mkRat (200681) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [188, 15, 34, 179, 26, 93, 157], ⟨areaIndex (1, 3, 6), true, ((mkRat (91469) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [153, 15, 34, 186, 30, 93, 157], ⟨areaIndex (2, 3, 6), true, ((mkRat (139101) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [181, 22, 34, 64, 165, 21, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (136859) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [154, 148, 182, 198, 93, 174, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (61937) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [196, 166, 183, 169, 187, 41, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (34513) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 42, 184, 19, 194, 38, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (10383) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 2, 200], ⟨areaIndex (0, 1, 6), true, ((mkRat (322859) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [201, 204, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (90693) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 165, 200], ⟨areaIndex (0, 3, 5), true, ((mkRat (458027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [171, 197, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (287803) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [16, 166, 202], ⟨areaIndex (0, 8, 9), true, ((mkRat (326069) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [199, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (325101) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 38, 203], ⟨areaIndex (3, 4, 7), true, ((mkRat (5502) 15625))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [39, 192, 202], ⟨areaIndex (3, 6, 8), true, ((mkRat (327213) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [204, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (201389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 7, true⟩, [43, 188, 206, 2, 46, 93], ⟨areaIndex (0, 5, 7), false, ((mkRat (681299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 198, 165, 204, 9, 193], ⟨areaIndex (3, 4, 6), true, ((mkRat (14373) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [43, 198, 165, 204, 194, 25, 184], ⟨areaIndex (4, 6, 8), true, ((mkRat (58287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [180, 26, 200, 2, 43, 175], ⟨areaIndex (0, 3, 5), false, ((mkRat (144977) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 3, true⟩, [180, 26, 200, 2, 0, 198], ⟨areaIndex (1, 3, 5), true, ((mkRat (44107) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [180, 26, 200, 2, 9, 193, 214], ⟨areaIndex (3, 4, 5), true, ((mkRat (36111) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [180, 26, 200, 2, 207, 195, 171], ⟨areaIndex (4, 5, 7), true, ((mkRat (114781) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [180, 26, 200, 2, 194, 25, 215], ⟨areaIndex (4, 5, 8), true, ((mkRat (171877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [46, 201, 15, 204, 0, 93], ⟨areaIndex (0, 3, 6), true, ((mkRat (114473) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 9, false⟩, [46, 201, 15, 204, 6, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (95171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [47, 169, 222, 204, 183, 196, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (161821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [216, 34, 200, 221, 6, 190, 189], ⟨areaIndex (1, 6, 9), true, ((mkRat (228207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [216, 34, 200, 221, 9, 218], ⟨areaIndex (3, 4, 6), true, ((mkRat (115021) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [216, 34, 200, 221, 207, 210, 219], ⟨areaIndex (4, 6, 7), true, ((mkRat (148549) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [216, 34, 200, 221, 194, 184, 220], ⟨areaIndex (4, 6, 8), true, ((mkRat (234837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [52, 211, 16, 221, 1, 193, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (177159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [61, 34, 30, 199, 7, 216], ⟨areaIndex (0, 3, 6), false, ((mkRat (115163) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 6, true⟩, [62, 177, 39, 33, 225, 211], ⟨areaIndex (3, 6, 9), true, ((mkRat (98847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [63, 41, 38, 230, 184, 227, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (83659) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [43, 217, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (181057) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [47, 224, 222], ⟨areaIndex (0, 1, 6), false, ((mkRat (65111) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 221, 200], ⟨areaIndex (0, 3, 5), true, ((mkRat (91761) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [39, 69, 208], ⟨areaIndex (0, 3, 8), true, ((mkRat (351271) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [226, 212, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (591487) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 16, 223], ⟨areaIndex (0, 7, 8), true, ((mkRat (347821) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [16, 222, 202], ⟨areaIndex (0, 8, 9), true, ((mkRat (326223) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 39, 231], ⟨areaIndex (3, 4, 8), true, ((mkRat (176659) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [39, 230, 202], ⟨areaIndex (3, 6, 8), true, ((mkRat (329899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 205, 93, 64, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (48209) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [235, 1, 194, 0, 49], ⟨areaIndex (0, 1, 8), true, ((mkRat (539627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [198, 2, 26, 0, 233], ⟨areaIndex (1, 3, 5), true, ((mkRat (178413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [26, 6, 224, 2, 233], ⟨areaIndex (1, 5, 9), true, ((mkRat (41163) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 193, 69, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (159479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [218, 221, 34, 9, 232], ⟨areaIndex (3, 4, 6), true, ((mkRat (230251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 235, 39, 9, 62], ⟨areaIndex (0, 3, 9), true, ((mkRat (71247) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 8, 9⟩), [33, 240, 246, 39, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (99361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [239, 1, 25, 9, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (277783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [239, 1, 25, 9, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (401273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [40, 1, 25, 236, 54], ⟨areaIndex (1, 4, 7), true, ((mkRat (123117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [40, 205, 251, 237, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (128333) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 8), [249, 16, 239, 204, 25, 221, 60], ⟨areaIndex (0, 4, 6), true, ((mkRat (40547) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [243, 15, 34, 205, 26, 93, 213], ⟨areaIndex (1, 3, 6), true, ((mkRat (93739) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [209, 15, 34, 241, 30, 93, 213], ⟨areaIndex (2, 3, 6), true, ((mkRat (70683) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [234, 22, 34, 64, 221, 21, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (34319) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [210, 204, 236, 254, 93, 228, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (79501) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [252, 222, 237, 224, 242, 41, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (142679) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 42, 239, 19, 250, 38, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (20821) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 2, 256], ⟨areaIndex (0, 1, 6), true, ((mkRat (80819) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [257, 260, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (18357) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 221, 256], ⟨areaIndex (0, 3, 5), true, ((mkRat (229611) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [38, 247, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (117747) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [39, 247, 238], ⟨areaIndex (0, 3, 8), true, ((mkRat (704211) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [226, 253, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (592833) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [16, 222, 258], ⟨areaIndex (0, 8, 9), true, ((mkRat (6617) 20000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [255, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (163683) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 38, 259], ⟨areaIndex (3, 4, 7), true, ((mkRat (44071) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [39, 248, 258], ⟨areaIndex (3, 6, 8), true, ((mkRat (1047) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 7, true⟩, [43, 243, 262, 2, 46, 263], ⟨areaIndex (0, 5, 7), false, ((mkRat (339081) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 254, 221, 260, 9, 249], ⟨areaIndex (3, 4, 6), true, ((mkRat (234581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [43, 254, 221, 260, 250, 25, 239], ⟨areaIndex (4, 6, 8), true, ((mkRat (47171) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [233, 26, 256, 2, 43, 229], ⟨areaIndex (0, 3, 5), false, ((mkRat (144217) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [233, 26, 256, 2, 265, 251, 226], ⟨areaIndex (4, 5, 7), true, ((mkRat (238043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [233, 26, 256, 2, 250, 25, 272], ⟨areaIndex (4, 5, 8), true, ((mkRat (21693) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [46, 257, 15, 260, 0, 263], ⟨areaIndex (0, 3, 6), true, ((mkRat (45927) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 9, false⟩, [46, 257, 15, 260, 6, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (9521) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [47, 224, 277, 260, 237, 252, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (165863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [273, 34, 256, 276, 6, 245, 244], ⟨areaIndex (1, 6, 9), true, ((mkRat (14379) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [273, 34, 256, 276, 265, 268, 274], ⟨areaIndex (4, 6, 7), true, ((mkRat (305603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [273, 34, 256, 276, 250, 239, 275], ⟨areaIndex (4, 6, 8), true, ((mkRat (237139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [52, 269, 16, 276, 1, 249, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (178847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [61, 34, 30, 255, 7, 273], ⟨areaIndex (0, 3, 6), false, ((mkRat (229077) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [62, 231, 39, 33, 9, 264], ⟨areaIndex (0, 3, 9), true, ((mkRat (71321) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 6, true⟩, [62, 231, 39, 33, 271, 269], ⟨areaIndex (3, 6, 9), true, ((mkRat (101041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [63, 41, 38, 285, 239, 281, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (42063) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [47, 279, 277], ⟨areaIndex (0, 1, 6), false, ((mkRat (32437) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 276, 256], ⟨areaIndex (0, 3, 5), true, ((mkRat (459911) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [38, 284, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (117821) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [39, 284, 266], ⟨areaIndex (0, 3, 8), true, ((mkRat (354567) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [280, 253, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (300669) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 16, 278], ⟨areaIndex (0, 7, 8), true, ((mkRat (351863) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [16, 277, 258], ⟨areaIndex (0, 8, 9), true, ((mkRat (330889) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 39, 286], ⟨areaIndex (3, 4, 8), true, ((mkRat (88563) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [39, 285, 258], ⟨areaIndex (3, 6, 8), true, ((mkRat (4209) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 261, 289, 64, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (242531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [290, 1, 250, 0, 49], ⟨areaIndex (0, 1, 8), true, ((mkRat (135733) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [289, 260, 0, 15, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (57433) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [254, 2, 26, 0, 287], ⟨areaIndex (1, 3, 5), true, ((mkRat (89939) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [26, 6, 279, 2, 287], ⟨areaIndex (1, 5, 9), true, ((mkRat (82793) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [249, 298, 254, 9, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (234801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 249, 284, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (160337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 290, 39, 9, 62], ⟨areaIndex (0, 3, 9), true, ((mkRat (286157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 8, 9⟩), [33, 295, 301, 39, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (50689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [294, 1, 25, 9, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (278179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [294, 1, 25, 9, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (80369) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [40, 1, 25, 291, 54], ⟨areaIndex (1, 4, 7), true, ((mkRat (12451) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [40, 261, 307, 292, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (32607) 250000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 8), [305, 16, 294, 260, 25, 298, 60], ⟨areaIndex (0, 4, 6), true, ((mkRat (101719) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [299, 15, 34, 261, 26, 289, 270], ⟨areaIndex (1, 3, 6), true, ((mkRat (189993) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [267, 15, 34, 296, 30, 289, 270], ⟨areaIndex (2, 3, 6), true, ((mkRat (71391) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [288, 22, 34, 64, 298, 21, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (68761) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [268, 260, 291, 310, 289, 282, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (322927) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [308, 277, 292, 279, 297, 41, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (7239) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 42, 294, 19, 306, 38, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (166719) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 2, 312], ⟨areaIndex (0, 1, 6), true, ((mkRat (161761) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [313, 316, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (739449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 298, 312], ⟨areaIndex (0, 3, 5), true, ((mkRat (230127) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [38, 303, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (472157) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [39, 303, 293], ⟨areaIndex (0, 3, 8), true, ((mkRat (355023) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [280, 309, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (602041) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [16, 277, 314], ⟨areaIndex (0, 8, 9), true, ((mkRat (33299) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [311, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (164391) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 38, 315], ⟨areaIndex (3, 4, 7), true, ((mkRat (352719) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [39, 304, 314], ⟨areaIndex (3, 6, 8), true, ((mkRat (169579) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 7, true⟩, [43, 299, 318, 2, 46, 319], ⟨areaIndex (0, 5, 7), false, ((mkRat (169147) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 310, 298, 316, 9, 305], ⟨areaIndex (3, 4, 6), true, ((mkRat (11859) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [287, 26, 312, 2, 43, 283], ⟨areaIndex (0, 3, 5), false, ((mkRat (719641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [287, 26, 312, 2, 321, 307, 280], ⟨areaIndex (4, 5, 7), true, ((mkRat (242531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [287, 26, 312, 2, 306, 25, 281], ⟨areaIndex (4, 5, 8), true, ((mkRat (174171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [46, 313, 15, 316, 0, 319], ⟨areaIndex (0, 3, 6), true, ((mkRat (230133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 9, false⟩, [46, 313, 15, 316, 6, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (95233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [47, 279, 332, 316, 292, 308, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (83881) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [328, 34, 312, 331, 6, 302, 300], ⟨areaIndex (1, 6, 9), true, ((mkRat (230981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [328, 34, 312, 331, 321, 324, 329], ⟨areaIndex (4, 6, 7), true, ((mkRat (310047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [328, 34, 312, 331, 306, 294, 330], ⟨areaIndex (4, 6, 8), true, ((mkRat (119003) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [52, 325, 16, 331, 1, 305, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (89857) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [61, 34, 30, 311, 7, 328], ⟨areaIndex (0, 3, 6), false, ((mkRat (91441) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [62, 286, 39, 33, 9, 320], ⟨areaIndex (0, 3, 9), true, ((mkRat (286319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 6, true⟩, [62, 286, 39, 33, 327, 325], ⟨areaIndex (3, 6, 9), true, ((mkRat (12779) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [63, 41, 38, 340, 294, 336, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (168587) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [47, 334, 332], ⟨areaIndex (0, 1, 6), false, ((mkRat (129513) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 331, 312], ⟨areaIndex (0, 3, 5), true, ((mkRat (92131) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [38, 339, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (472319) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [39, 339, 322], ⟨areaIndex (0, 3, 8), true, ((mkRat (712309) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [335, 309, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (121297) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 16, 333], ⟨areaIndex (0, 7, 8), true, ((mkRat (176881) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [16, 332, 314], ⟨areaIndex (0, 8, 9), true, ((mkRat (333013) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 39, 341], ⟨areaIndex (3, 4, 8), true, ((mkRat (354587) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [39, 340, 314], ⟨areaIndex (3, 6, 8), true, ((mkRat (85003) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 317, 344, 64, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (60849) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [345, 1, 306, 0, 49], ⟨areaIndex (0, 1, 8), true, ((mkRat (54433) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [344, 316, 0, 15, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (46037) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [310, 2, 26, 0, 342], ⟨areaIndex (1, 3, 5), true, ((mkRat (11291) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [26, 6, 334, 2, 342], ⟨areaIndex (1, 5, 9), true, ((mkRat (166051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [305, 353, 310, 9, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (237307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 305, 339, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (160751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 345, 39, 9, 62], ⟨areaIndex (0, 3, 9), true, ((mkRat (896) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 8, 9⟩), [33, 350, 356, 39, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (51203) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [349, 1, 25, 9, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (278321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [349, 1, 25, 9, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (8041) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [40, 1, 25, 346, 54], ⟨areaIndex (1, 4, 7), true, ((mkRat (62619) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [40, 317, 362, 347, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (65781) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 8), [360, 16, 349, 316, 25, 353, 60], ⟨areaIndex (0, 4, 6), true, ((mkRat (101877) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [354, 15, 34, 317, 26, 344, 326], ⟨areaIndex (1, 3, 6), true, ((mkRat (95697) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [323, 15, 34, 351, 30, 344, 326], ⟨areaIndex (2, 3, 6), true, ((mkRat (14357) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [343, 22, 34, 64, 353, 21, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (68839) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [324, 316, 346, 365, 344, 337, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (32557) 100000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [363, 332, 347, 334, 352, 41, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (36447) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 42, 349, 19, 361, 38, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (83387) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 2, 367], ⟨areaIndex (0, 1, 6), true, ((mkRat (161839) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [368, 371, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (92781) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 353, 367], ⟨areaIndex (0, 3, 5), true, ((mkRat (460863) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [38, 358, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (5909) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [39, 358, 348], ⟨areaIndex (0, 3, 8), true, ((mkRat (712733) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [335, 364, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (606801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [16, 332, 369], ⟨areaIndex (0, 8, 9), true, ((mkRat (334021) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [366, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (32957) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 38, 370], ⟨areaIndex (3, 4, 7), true, ((mkRat (176387) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [39, 359, 369], ⟨areaIndex (3, 6, 8), true, ((mkRat (170597) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 7, true⟩, [43, 354, 373, 2, 46, 374], ⟨areaIndex (0, 5, 7), false, ((mkRat (675757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 365, 353, 371, 9, 360], ⟨areaIndex (3, 4, 6), true, ((mkRat (47723) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [342, 26, 367, 2, 43, 338], ⟨areaIndex (0, 3, 5), false, ((mkRat (359487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [342, 26, 367, 2, 376, 362, 335], ⟨areaIndex (4, 5, 7), true, ((mkRat (3826) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [342, 26, 367, 2, 361, 25, 336], ⟨areaIndex (4, 5, 8), true, ((mkRat (174511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [46, 368, 15, 371, 0, 374], ⟨areaIndex (0, 3, 6), true, ((mkRat (23039) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 9, false⟩, [46, 368, 15, 371, 6, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (5953) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [47, 334, 387, 371, 347, 363, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (168691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [383, 34, 367, 386, 6, 357, 355], ⟨areaIndex (1, 6, 9), true, ((mkRat (9257) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [383, 34, 367, 386, 376, 379, 384], ⟨areaIndex (4, 6, 7), true, ((mkRat (39043) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [383, 34, 367, 386, 361, 349, 385], ⟨areaIndex (4, 6, 8), true, ((mkRat (119213) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [52, 380, 16, 386, 1, 360, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (180137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [61, 34, 30, 366, 7, 383], ⟨areaIndex (0, 3, 6), false, ((mkRat (228383) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [62, 341, 39, 33, 9, 375], ⟨areaIndex (0, 3, 9), true, ((mkRat (71699) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 6, true⟩, [62, 341, 39, 33, 382, 380], ⟨areaIndex (3, 6, 9), true, ((mkRat (1607) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [63, 41, 38, 395, 349, 391, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (168727) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [47, 389, 387], ⟨areaIndex (0, 1, 6), false, ((mkRat (517593) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 386, 367], ⟨areaIndex (0, 3, 5), true, ((mkRat (115267) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [38, 394, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (118199) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [39, 394, 377], ⟨areaIndex (0, 3, 8), true, ((mkRat (713817) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [390, 364, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (304549) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 16, 388], ⟨areaIndex (0, 7, 8), true, ((mkRat (354691) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [16, 387, 369], ⟨areaIndex (0, 8, 9), true, ((mkRat (83509) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 39, 396], ⟨areaIndex (3, 4, 8), true, ((mkRat (354727) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [39, 395, 369], ⟨areaIndex (3, 6, 8), true, ((mkRat (85409) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 372, 399, 64, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (121917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [400, 1, 361, 0, 49], ⟨areaIndex (0, 1, 8), true, ((mkRat (272469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [399, 371, 0, 15, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (46083) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [365, 2, 26, 0, 397], ⟨areaIndex (1, 3, 5), true, ((mkRat (45267) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [26, 6, 389, 2, 397], ⟨areaIndex (1, 5, 9), true, ((mkRat (83139) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [360, 408, 365, 9, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (238679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 360, 394, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (16093) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 400, 39, 9, 62], ⟨areaIndex (0, 3, 9), true, ((mkRat (71747) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 8, 9⟩), [33, 405, 411, 39, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (51469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [404, 1, 25, 9, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (278381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [404, 1, 25, 9, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (50267) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [40, 1, 25, 401, 54], ⟨areaIndex (1, 4, 7), true, ((mkRat (125607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [40, 372, 417, 402, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (16519) 125000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 8), [415, 16, 404, 371, 25, 408, 60], ⟨areaIndex (0, 4, 6), true, ((mkRat (101957) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [409, 15, 34, 372, 26, 399, 381], ⟨areaIndex (1, 3, 6), true, ((mkRat (192137) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [378, 15, 34, 406, 30, 399, 381], ⟨areaIndex (2, 3, 6), true, ((mkRat (143981) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [398, 22, 34, 64, 408, 21, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (68881) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [379, 371, 401, 420, 399, 392, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (13077) 40000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [418, 387, 402, 389, 407, 41, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (73139) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 42, 404, 19, 416, 38, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (41699) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 2, 422], ⟨areaIndex (0, 1, 6), true, ((mkRat (161881) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [423, 426, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (743687) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 408, 422], ⟨areaIndex (0, 3, 5), true, ((mkRat (461177) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [38, 413, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (118247) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [39, 413, 403], ⟨areaIndex (0, 3, 8), true, ((mkRat (89253) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [390, 419, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (304629) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [16, 387, 424], ⟨areaIndex (0, 8, 9), true, ((mkRat (167263) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [421, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (329981) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 38, 425], ⟨areaIndex (3, 4, 7), true, ((mkRat (88199) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [39, 414, 424], ⟨areaIndex (3, 6, 8), true, ((mkRat (42777) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 7, true⟩, [43, 409, 428, 2, 46, 429], ⟨areaIndex (0, 5, 7), false, ((mkRat (16883) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 420, 408, 426, 9, 415], ⟨areaIndex (3, 4, 6), true, ((mkRat (239369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [397, 26, 422, 2, 43, 393], ⟨areaIndex (0, 3, 5), false, ((mkRat (718651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [397, 26, 422, 2, 431, 417, 390], ⟨areaIndex (4, 5, 7), true, ((mkRat (12303) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [397, 26, 422, 2, 416, 25, 391], ⟨areaIndex (4, 5, 8), true, ((mkRat (87337) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [46, 423, 15, 426, 0, 429], ⟨areaIndex (0, 3, 6), true, ((mkRat (230517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 9, false⟩, [46, 423, 15, 426, 6, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (11907) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [47, 389, 442, 426, 402, 418, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (3383) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [438, 34, 422, 441, 6, 412, 410], ⟨areaIndex (1, 6, 9), true, ((mkRat (231629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [438, 34, 422, 441, 431, 434, 439], ⟨areaIndex (4, 6, 7), true, ((mkRat (313521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [438, 34, 422, 441, 416, 404, 440], ⟨areaIndex (4, 6, 8), true, ((mkRat (7457) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [52, 435, 16, 441, 1, 415, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (180349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [61, 34, 30, 421, 7, 438], ⟨areaIndex (0, 3, 6), false, ((mkRat (228277) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [62, 396, 39, 33, 9, 430], ⟨areaIndex (0, 3, 9), true, ((mkRat (11481) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 6, true⟩, [62, 396, 39, 33, 437, 435], ⟨areaIndex (3, 6, 9), true, ((mkRat (103163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [63, 41, 38, 450, 404, 446, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (16879) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [47, 444, 442], ⟨areaIndex (0, 1, 6), false, ((mkRat (517381) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 441, 422], ⟨areaIndex (0, 3, 5), true, ((mkRat (461279) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [38, 449, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (18921) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [39, 449, 432], ⟨areaIndex (0, 3, 8), true, ((mkRat (714551) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [445, 419, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (122087) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 16, 443], ⟨areaIndex (0, 7, 8), true, ((mkRat (7103) 20000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [16, 442, 424], ⟨areaIndex (0, 8, 9), true, ((mkRat (167267) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 39, 451], ⟨areaIndex (3, 4, 8), true, ((mkRat (35479) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [39, 450, 424], ⟨areaIndex (3, 6, 8), true, ((mkRat (342441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 427, 454, 64, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (122027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [455, 1, 416, 0, 49], ⟨areaIndex (0, 1, 8), true, ((mkRat (272611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [454, 426, 0, 15, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (230529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [420, 2, 26, 0, 452], ⟨areaIndex (1, 3, 5), true, ((mkRat (7251) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [26, 6, 444, 2, 452], ⟨areaIndex (1, 5, 9), true, ((mkRat (166383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [415, 463, 420, 9, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (239401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 415, 449, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (80507) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 455, 39, 9, 62], ⟨areaIndex (0, 3, 9), true, ((mkRat (143559) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 8, 9⟩), [33, 460, 466, 39, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (103209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [459, 1, 25, 9, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (278407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [459, 1, 25, 9, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (16087) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [40, 1, 25, 456, 54], ⟨areaIndex (1, 4, 7), true, ((mkRat (125797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [40, 427, 472, 457, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (66227) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 8), [470, 16, 459, 426, 25, 463, 60], ⟨areaIndex (0, 4, 6), true, ((mkRat (101997) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [464, 15, 34, 427, 26, 454, 436], ⟨areaIndex (1, 3, 6), true, ((mkRat (4813) 25000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [433, 15, 34, 461, 30, 454, 436], ⟨areaIndex (2, 3, 6), true, ((mkRat (144193) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [453, 22, 34, 64, 463, 21, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (34451) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [434, 426, 456, 475, 454, 447, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (5119) 15625))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [473, 442, 457, 444, 462, 41, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (29303) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 42, 459, 19, 471, 38, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (166807) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 2, 477], ⟨areaIndex (0, 1, 6), true, ((mkRat (80951) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [478, 481, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (37221) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 463, 477], ⟨areaIndex (0, 3, 5), true, ((mkRat (461333) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [38, 468, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (236559) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [39, 468, 458], ⟨areaIndex (0, 3, 8), true, ((mkRat (178663) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [445, 474, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (122103) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [16, 442, 479], ⟨areaIndex (0, 8, 9), true, ((mkRat (334771) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [476, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (330193) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 38, 480], ⟨areaIndex (3, 4, 7), true, ((mkRat (352807) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [39, 469, 479], ⟨areaIndex (3, 6, 8), true, ((mkRat (85681) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 7, true⟩, [43, 464, 483, 2, 46, 484], ⟨areaIndex (0, 5, 7), false, ((mkRat (675101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 475, 463, 481, 9, 470], ⟨areaIndex (3, 4, 6), true, ((mkRat (59939) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [452, 26, 477, 2, 43, 448], ⟨areaIndex (0, 3, 5), false, ((mkRat (1437) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [452, 26, 477, 2, 486, 472, 445], ⟨areaIndex (4, 5, 7), true, ((mkRat (246669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [452, 26, 477, 2, 471, 25, 446], ⟨areaIndex (4, 5, 8), true, ((mkRat (699) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [46, 478, 15, 481, 0, 484], ⟨areaIndex (0, 3, 6), true, ((mkRat (11529) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 9, false⟩, [46, 478, 15, 481, 6, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (4763) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [47, 444, 497, 481, 457, 473, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (169373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [493, 34, 477, 496, 6, 467, 465], ⟨areaIndex (1, 6, 9), true, ((mkRat (57931) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [493, 34, 477, 496, 486, 489, 494], ⟨areaIndex (4, 6, 7), true, ((mkRat (7853) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [493, 34, 477, 496, 471, 459, 495], ⟨areaIndex (4, 6, 8), true, ((mkRat (238717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [52, 490, 16, 496, 1, 470, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (180453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [61, 34, 30, 476, 7, 493], ⟨areaIndex (0, 3, 6), false, ((mkRat (91291) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [62, 451, 39, 33, 9, 485], ⟨areaIndex (0, 3, 9), true, ((mkRat (8973) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 6, true⟩, [62, 451, 39, 33, 492, 490], ⟨areaIndex (3, 6, 9), true, ((mkRat (51661) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [63, 41, 38, 505, 459, 501, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (168819) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [47, 499, 497], ⟨areaIndex (0, 1, 6), false, ((mkRat (258641) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 496, 477], ⟨areaIndex (0, 3, 5), true, ((mkRat (57673) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [38, 504, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (29571) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [39, 504, 487], ⟨areaIndex (0, 3, 8), true, ((mkRat (714907) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [500, 474, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (305557) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 16, 498], ⟨areaIndex (0, 7, 8), true, ((mkRat (355373) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [16, 497, 479], ⟨areaIndex (0, 8, 9), true, ((mkRat (13391) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 39, 506], ⟨areaIndex (3, 4, 8), true, ((mkRat (354819) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [39, 505, 479], ⟨areaIndex (3, 6, 8), true, ((mkRat (342837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 482, 509, 64, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (244163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [510, 1, 471, 0, 49], ⟨areaIndex (0, 1, 8), true, ((mkRat (545357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [509, 481, 0, 15, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (115293) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [475, 2, 26, 0, 507], ⟨areaIndex (1, 3, 5), true, ((mkRat (181379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [26, 6, 499, 2, 507], ⟨areaIndex (1, 5, 9), true, ((mkRat (5201) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [470, 518, 475, 9, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (59943) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 470, 504, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (161053) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 510, 39, 9, 62], ⟨areaIndex (0, 3, 9), true, ((mkRat (287181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 8, 9⟩), [33, 515, 521, 39, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (20669) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [514, 1, 25, 9, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (13921) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [514, 1, 25, 9, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (402193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [40, 1, 25, 511, 54], ⟨areaIndex (1, 4, 7), true, ((mkRat (125893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [40, 482, 527, 512, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (26521) 200000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 8), [525, 16, 514, 481, 25, 518, 60], ⟨areaIndex (0, 4, 6), true, ((mkRat (3188) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [519, 15, 34, 482, 26, 509, 491], ⟨areaIndex (1, 3, 6), true, ((mkRat (192713) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [488, 15, 34, 516, 30, 509, 491], ⟨areaIndex (2, 3, 6), true, ((mkRat (144299) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [508, 22, 34, 64, 518, 21, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (5513) 40000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [489, 481, 511, 530, 509, 502, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (81991) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [528, 497, 512, 499, 517, 41, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (36657) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 42, 514, 19, 526, 38, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (166811) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 506, 525, 513, 1, 39, 49], ⟨areaIndex (1, 8, 9), true, ((mkRat (265531) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 2, 532], ⟨areaIndex (0, 1, 6), true, ((mkRat (12953) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [533, 537, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (744789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 518, 532], ⟨areaIndex (0, 3, 5), true, ((mkRat (461411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [38, 523, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (473181) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [39, 523, 513], ⟨areaIndex (0, 3, 8), true, ((mkRat (178739) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [500, 529, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (38197) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [16, 497, 534], ⟨areaIndex (0, 8, 9), true, ((mkRat (41861) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [39, 522, 536], ⟨areaIndex (1, 3, 8), true, ((mkRat (16237) 31250))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [531, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (330299) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 38, 535], ⟨areaIndex (3, 4, 7), true, ((mkRat (352811) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [39, 524, 534], ⟨areaIndex (3, 6, 8), true, ((mkRat (342973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 7, true⟩, [43, 519, 539, 2, 46, 540], ⟨areaIndex (0, 5, 7), false, ((mkRat (674991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 530, 518, 537, 9, 525], ⟨areaIndex (3, 4, 6), true, ((mkRat (4799) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [507, 26, 532, 2, 43, 503], ⟨areaIndex (0, 3, 5), false, ((mkRat (71843) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [507, 26, 532, 2, 542, 527, 500], ⟨areaIndex (4, 5, 7), true, ((mkRat (3859) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [507, 26, 532, 2, 526, 25, 501], ⟨areaIndex (4, 5, 8), true, ((mkRat (87393) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [46, 533, 15, 537, 0, 540], ⟨areaIndex (0, 3, 6), true, ((mkRat (23061) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 9, false⟩, [46, 533, 15, 537, 6, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (47631) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [47, 499, 554, 537, 512, 528, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (169481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [550, 34, 532, 553, 6, 522, 520], ⟨areaIndex (1, 6, 9), true, ((mkRat (231769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [550, 34, 532, 553, 542, 546, 551], ⟨areaIndex (4, 6, 7), true, ((mkRat (314421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [550, 34, 532, 553, 526, 514, 552], ⟨areaIndex (4, 6, 8), true, ((mkRat (238761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [52, 547, 16, 553, 1, 525, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (22563) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [61, 34, 30, 531, 7, 550], ⟨areaIndex (0, 3, 6), false, ((mkRat (456409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [62, 506, 39, 33, 9, 541], ⟨areaIndex (0, 3, 9), true, ((mkRat (28719) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 6, true⟩, [62, 506, 39, 33, 549, 547], ⟨areaIndex (3, 6, 9), true, ((mkRat (517) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [63, 41, 38, 562, 514, 558, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (168833) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [47, 556, 554], ⟨areaIndex (0, 1, 6), false, ((mkRat (103447) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 553, 532], ⟨areaIndex (0, 3, 5), true, ((mkRat (92287) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [38, 561, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (47319) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [39, 561, 543], ⟨areaIndex (0, 3, 8), true, ((mkRat (357539) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [557, 529, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (611453) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 16, 555], ⟨areaIndex (0, 7, 8), true, ((mkRat (355481) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [16, 554, 534], ⟨areaIndex (0, 8, 9), true, ((mkRat (33489) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 39, 563], ⟨areaIndex (3, 4, 8), true, ((mkRat (354833) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [39, 562, 534], ⟨areaIndex (3, 6, 8), true, ((mkRat (85757) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 538, 566, 64, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (122109) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [567, 1, 526, 0, 49], ⟨areaIndex (0, 1, 8), true, ((mkRat (272711) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [566, 537, 0, 15, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (230613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [530, 2, 26, 0, 564], ⟨areaIndex (1, 3, 5), true, ((mkRat (18143) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [525, 575, 530, 9, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (119979) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 567, 39, 9, 62], ⟨areaIndex (0, 3, 9), true, ((mkRat (71803) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 8, 9⟩), [33, 572, 577, 39, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (103411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [571, 1, 25, 9, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (139213) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [571, 1, 25, 9, 59], ⟨areaIndex (0, 4, 8), true, ((mkRat (402201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [40, 1, 25, 568, 54], ⟨areaIndex (1, 4, 7), true, ((mkRat (125941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [40, 538, 582, 569, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (132681) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [576, 15, 34, 538, 26, 566, 548], ⟨areaIndex (1, 3, 6), true, ((mkRat (19281) 100000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [545, 15, 34, 573, 30, 566, 548], ⟨areaIndex (2, 3, 6), true, ((mkRat (4511) 31250))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [565, 22, 34, 64, 575, 21, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (27567) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [546, 537, 568, 584, 566, 559, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (328137) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [538, 39, 19, 544, 6, 37, 52], ⟨areaIndex (1, 7, 9), true, ((mkRat (39333) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [583, 554, 569, 556, 574, 41, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (146683) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 42, 571, 19, 581, 38, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (166813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 2, 586], ⟨areaIndex (0, 1, 6), true, ((mkRat (64767) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [38, 578, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (118303) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [39, 578, 570], ⟨areaIndex (0, 3, 8), true, ((mkRat (357551) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [585, 22, 584], ⟨areaIndex (1, 2, 3), true, ((mkRat (215081) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 38, 590], ⟨areaIndex (3, 4, 7), true, ((mkRat (352813) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [38, 579, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (289411) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [39, 579, 589], ⟨areaIndex (3, 6, 8), true, ((mkRat (171547) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 584, 575, 591, 9, 580], ⟨areaIndex (3, 4, 6), true, ((mkRat (240047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 9, true⟩, [44, 24, 13, 2, 19, 588, 590], ⟨areaIndex (5, 7, 9), true, ((mkRat (33971) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [564, 26, 586, 2, 43, 560], ⟨areaIndex (0, 3, 5), false, ((mkRat (718397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 3, true⟩, [564, 26, 586, 2, 0, 584], ⟨areaIndex (1, 3, 5), true, ((mkRat (22681) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [564, 26, 586, 2, 581, 25, 558], ⟨areaIndex (4, 5, 8), true, ((mkRat (174803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [46, 587, 15, 591, 0, 592], ⟨areaIndex (0, 3, 6), true, ((mkRat (369) 1600))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [600, 34, 586, 603, 581, 571, 602], ⟨areaIndex (4, 6, 8), true, ((mkRat (119391) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 6, true⟩, [62, 563, 39, 33, 598, 597], ⟨areaIndex (3, 6, 9), true, ((mkRat (103439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [63, 41, 38, 605, 571, 604, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (168839) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 7 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 592 (0, 3, 7) true, [((mkRat (-118303) 250000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 593 (0, 3, 8) true, [((mkRat (-357551) 500000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 594 (1, 2, 3) true, [((mkRat (-215081) 500000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 37 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 595 (3, 4, 7) false, [((mkRat (-1352813) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 571 (3, 4, 8) false, [((mkRat (-1354833) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 40 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 25 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 21 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 596 (3, 6, 7) false, [((mkRat (-289411) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 591 (0, 1, 6) false, [((mkRat (-64767) 200000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 42 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 606 (4, 8, 9) false, [((mkRat (-168839) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 33 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 6 (0, 1, 9) false, [((mkRat (-347) 500), []), (1, [0, 12])]⟩,
    ⟨.endpoint 590 (4, 7, 9) false, [((mkRat (-166813) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 39 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 34 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 603 (0, 3, 6) true, [((mkRat (-369) 1600), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 13 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 15 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 601 (1, 3, 5) false, [((mkRat (-22681) 125000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 597 (3, 6, 8) false, [((mkRat (-171547) 500000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 599 (5, 7, 9) false, [((mkRat (-33971) 250000), []), (-1, [4, 9]), (1, [4, 13]), (1, [5, 8]), (-1, [5, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 41 (6, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [6, 13]), (1, [7, 8]), (-1, [7, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (93891) 250000))⟩,
    ⟨0, 2, true, ((mkRat (23081) 200000))⟩,
    ⟨1, 9, true, ((mkRat (70947) 125000))⟩,
    ⟨2, 11, true, ((mkRat (197267) 250000))⟩,
    ⟨3, 3, true, ((mkRat (280781) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (30213) 40000))⟩,
    ⟨5, 10, false, ((mkRat (174439) 200000))⟩,
    ⟨6, 9, true, ((mkRat (121191) 200000))⟩,
    ⟨7, 10, true, ((mkRat (136381) 200000))⟩,
    ⟨8, 9, false, ((mkRat (3371) 4000))⟩,
    ⟨9, 0, false, ((mkRat (9767) 10000))⟩,
    ⟨10, 4, true, ((mkRat (47609) 500000))⟩,
    ⟨11, 1, true, ((mkRat (11743) 31250))⟩,
    ⟨11, 5, false, ((mkRat (14609) 20000))⟩,
    ⟨12, 6, false, ((mkRat (6021) 10000))⟩,
    ⟨13, 6, true, ((mkRat (8289) 25000))⟩,
    ⟨14, 8, true, ((mkRat (849171) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (714517) 1000000))⟩,
    ⟨16, 13, true, ((mkRat (3437) 8000))⟩,
    ⟨17, 0, true, ((mkRat (816801) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (142111) 200000))⟩,
    ⟨18, 13, false, ((mkRat (337049) 500000))⟩,
    ⟨19, 12, false, ((mkRat (84947) 100000))⟩,
    ⟨20, 7, false, ((mkRat (133719) 250000))⟩,
    ⟨21, 7, true, ((mkRat (33611) 125000))⟩,
    ⟨22, 4, false, ((mkRat (94967) 500000))⟩,
    ⟨22, 5, true, ((mkRat (242961) 500000))⟩,
    ⟨23, 7, true, ((mkRat (29391) 100000))⟩,
    ⟨24, 5, false, ((mkRat (90729) 125000))⟩,
    ⟨25, 6, false, ((mkRat (146589) 250000))⟩,
    ⟨26, 13, false, ((mkRat (336557) 500000))⟩,
    ⟨27, 13, false, ((mkRat (165849) 250000))⟩,
    ⟨28, 2, false, ((mkRat (154) 625))⟩,
    ⟨28, 3, false, ((mkRat (193643) 500000))⟩,
    ⟨0, 1, true, ((mkRat (75487) 200000))⟩,
    ⟨0, 2, true, ((mkRat (197) 1600))⟩,
    ⟨2, 11, true, ((mkRat (799061) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (57131) 200000))⟩,
    ⟨4, 1, false, ((mkRat (5987) 8000))⟩,
    ⟨5, 10, false, ((mkRat (870767) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (308511) 500000))⟩,
    ⟨7, 10, true, ((mkRat (690311) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (841057) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (193721) 200000))⟩,
    ⟨10, 4, true, ((mkRat (48007) 500000))⟩,
    ⟨11, 1, true, ((mkRat (77069) 200000))⟩,
    ⟨11, 5, false, ((mkRat (720067) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (334331) 1000000))⟩,
    ⟨14, 8, true, ((mkRat (429501) 500000))⟩,
    ⟨16, 13, true, ((mkRat (438093) 1000000))⟩,
    ⟨17, 0, true, ((mkRat (816979) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (358247) 500000))⟩,
    ⟨19, 12, false, ((mkRat (423761) 500000))⟩,
    ⟨20, 7, false, ((mkRat (520829) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (11617) 62500))⟩,
    ⟨22, 5, true, ((mkRat (488047) 1000000))⟩,
    ⟨23, 7, true, ((mkRat (299289) 1000000))⟩,
    ⟨24, 5, false, ((mkRat (89727) 125000))⟩,
    ⟨25, 6, false, ((mkRat (582769) 1000000))⟩,
    ⟨27, 13, false, ((mkRat (656797) 1000000))⟩,
    ⟨28, 2, false, ((mkRat (120629) 500000))⟩,
    ⟨28, 3, false, ((mkRat (95473) 250000))⟩,
    ⟨0, 1, true, ((mkRat (385479) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (124269) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (400443) 500000))⟩,
    ⟨3, 3, true, ((mkRat (288043) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (185071) 250000))⟩,
    ⟨5, 10, false, ((mkRat (174051) 200000))⟩,
    ⟨6, 9, true, ((mkRat (309911) 500000))⟩,
    ⟨7, 10, true, ((mkRat (693227) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (168053) 200000))⟩,
    ⟨9, 0, false, ((mkRat (120659) 125000))⟩,
    ⟨10, 4, true, ((mkRat (19269) 200000))⟩,
    ⟨11, 1, true, ((mkRat (389751) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (714019) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (67097) 200000))⟩,
    ⟨14, 8, true, ((mkRat (216337) 250000))⟩,
    ⟨16, 13, true, ((mkRat (442447) 1000000))⟩,
    ⟨17, 0, true, ((mkRat (818857) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (89871) 125000))⟩,
    ⟨19, 12, false, ((mkRat (846663) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (512907) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (179679) 1000000))⟩,
    ⟨22, 5, true, ((mkRat (495807) 1000000))⟩,
    ⟨23, 7, true, ((mkRat (15047) 50000))⟩,
    ⟨25, 6, false, ((mkRat (116409) 200000))⟩,
    ⟨27, 13, false, ((mkRat (130641) 200000))⟩,
    ⟨28, 2, false, ((mkRat (238713) 1000000))⟩,
    ⟨28, 3, false, ((mkRat (95271) 250000))⟩],
    [((mkRat (818857) 1000000), (mkRat (120659) 125000)), ((mkRat (389751) 1000000), (mkRat (185071) 250000)), ((mkRat (124269) 1000000), (mkRat (238713) 1000000)), ((mkRat (288043) 1000000), (mkRat (95271) 250000)), ((mkRat (19269) 200000), (mkRat (179679) 1000000)), ((mkRat (495807) 1000000), (mkRat (714019) 1000000)), ((mkRat (67097) 200000), (mkRat (116409) 200000)), ((mkRat (15047) 50000), (mkRat (512907) 1000000)), ((mkRat (216337) 250000), 1), ((mkRat (309911) 500000), (mkRat (168053) 200000)), ((mkRat (693227) 1000000), (mkRat (174051) 200000)), ((mkRat (400443) 500000), 1), ((mkRat (89871) 125000), (mkRat (846663) 1000000)), ((mkRat (442447) 1000000), (mkRat (130641) 200000))]⟩⟩

def bittt_node_rmppppmpmStage0Input : Box := [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))]

def bittt_node_rmppppmpmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmppppmpmStage0SignData1 : List SignStep := (bittt_node_rmppppmpmStage0.signs.drop 0).take 8
def bittt_node_rmppppmpmStage0Facts1 : List SFact := bittt_node_rmppppmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmStage0Facts0
theorem bittt_node_rmppppmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts0 bittt_node_rmppppmpmStage0SignData1 = some bittt_node_rmppppmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rmppppmpmStage0SignData2 : List SignStep := (bittt_node_rmppppmpmStage0.signs.drop 8).take 8
def bittt_node_rmppppmpmStage0Facts2 : List SFact := bittt_node_rmppppmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmStage0Facts1
theorem bittt_node_rmppppmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts1 bittt_node_rmppppmpmStage0SignData2 = some bittt_node_rmppppmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rmppppmpmStage0SignData3 : List SignStep := (bittt_node_rmppppmpmStage0.signs.drop 16).take 8
def bittt_node_rmppppmpmStage0Facts3 : List SFact := bittt_node_rmppppmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmStage0Facts2
theorem bittt_node_rmppppmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts2 bittt_node_rmppppmpmStage0SignData3 = some bittt_node_rmppppmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rmppppmpmStage0SignData4 : List SignStep := (bittt_node_rmppppmpmStage0.signs.drop 24).take 8
def bittt_node_rmppppmpmStage0Facts4 : List SFact := bittt_node_rmppppmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmStage0Facts3
theorem bittt_node_rmppppmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts3 bittt_node_rmppppmpmStage0SignData4 = some bittt_node_rmppppmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rmppppmpmStage0SignData5 : List SignStep := (bittt_node_rmppppmpmStage0.signs.drop 32).take 8
def bittt_node_rmppppmpmStage0Facts5 : List SFact := bittt_node_rmppppmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmStage0Facts4
theorem bittt_node_rmppppmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts4 bittt_node_rmppppmpmStage0SignData5 = some bittt_node_rmppppmpmStage0Facts5 := by
  decide +kernel

def bittt_node_rmppppmpmStage0SignData6 : List SignStep := (bittt_node_rmppppmpmStage0.signs.drop 40).take 2
def bittt_node_rmppppmpmStage0Facts6 : List SFact := bittt_node_rmppppmpmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmStage0Facts5
theorem bittt_node_rmppppmpmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts5 bittt_node_rmppppmpmStage0SignData6 = some bittt_node_rmppppmpmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts0 bittt_node_rmppppmpmStage0.signs = some bittt_node_rmppppmpmStage0Facts6 := by
  let chunks := bittt_node_rmppppmpmStage0SignData1 ++ (bittt_node_rmppppmpmStage0SignData2 ++ (bittt_node_rmppppmpmStage0SignData3 ++ (bittt_node_rmppppmpmStage0SignData4 ++ (bittt_node_rmppppmpmStage0SignData5 ++ (bittt_node_rmppppmpmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmppppmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts0 steps = some bittt_node_rmppppmpmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmppppmpmStage0Signs1_checked (replaySigns_compose bittt_node_rmppppmpmStage0Signs2_checked (replaySigns_compose bittt_node_rmppppmpmStage0Signs3_checked (replaySigns_compose bittt_node_rmppppmpmStage0Signs4_checked (replaySigns_compose bittt_node_rmppppmpmStage0Signs5_checked (bittt_node_rmppppmpmStage0Signs6_checked))))))

theorem bittt_node_rmppppmpmStage0Seeds0_checked :
    (listSlice bittt_node_rmppppmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Seeds1_checked :
    (listSlice bittt_node_rmppppmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Seeds2_checked :
    (listSlice bittt_node_rmppppmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Seeds3_checked :
    (listSlice bittt_node_rmppppmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Seeds4_checked :
    (listSlice bittt_node_rmppppmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Seeds5_checked :
    (listSlice bittt_node_rmppppmpmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Seeds6_checked :
    (listSlice bittt_node_rmppppmpmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Seeds7_checked :
    (listSlice bittt_node_rmppppmpmStage0.area.seeds (56,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Seeds_checked : bittt_node_rmppppmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmpmStage0Seeds0_checked, bittt_node_rmppppmpmStage0Seeds1_checked, bittt_node_rmppppmpmStage0Seeds2_checked, bittt_node_rmppppmpmStage0Seeds3_checked, bittt_node_rmppppmpmStage0Seeds4_checked, bittt_node_rmppppmpmStage0Seeds5_checked, bittt_node_rmppppmpmStage0Seeds6_checked, bittt_node_rmppppmpmStage0Seeds7_checked]

def bittt_node_rmppppmpmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (705843) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (74921) 200000))⟩,
    ⟨25, true, ((mkRat (17627487801) 100000000000))⟩,
    ⟨29, true, ((mkRat (155910601) 1000000000))⟩,
    ⟨34, true, ((mkRat (901885514973) 1000000000000))⟩,
    ⟨35, true, ((mkRat (418607675747) 1000000000000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (102288927451) 500000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (468451471091) 1000000000000))⟩,
    ⟨48, true, ((mkRat (97557) 500000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (395207) 1000000))⟩,
    ⟨18, false, ((mkRat (874319) 1000000))⟩,
    ⟨19, false, ((mkRat (426209) 500000))⟩,
    ⟨24, false, ((mkRat (895777) 1000000))⟩,
    ⟨34, false, ((mkRat (48551711) 50000000))⟩,
    ⟨35, false, ((mkRat (37753187) 50000000))⟩,
    ⟨38, false, ((mkRat (46935643689) 50000000000))⟩,
    ⟨47, false, ((mkRat (431535911) 500000000))⟩,
    ⟨48, false, ((mkRat (166002479) 250000000))⟩,
    ⟨49, false, ((mkRat (3681491) 5000000))⟩,
    ⟨59, false, ((mkRat (306576820271) 500000000000))⟩,
    ⟨123, false, ((mkRat (143678962381) 200000000000))⟩,
    ⟨134, false, ((mkRat (532080703761) 1000000000000))⟩,
    ⟨235, false, ((mkRat (54816297791) 100000000000))⟩,
    ⟨348, false, ((mkRat (26675649071) 50000000000))⟩,
    ⟨12, true, ((mkRat (181137) 500000))⟩,
    ⟨16, false, ((mkRat (333209) 500000))⟩,
    ⟨39, false, ((mkRat (566713) 1000000))⟩,
    ⟨36, true, ((mkRat (143967) 1000000))⟩,
    ⟨46, true, ((mkRat (4771) 40000))⟩,
    ⟨36, true, ((mkRat (29411) 200000))⟩,
    ⟨135, true, ((mkRat (2787) 25000))⟩,
    ⟨149, true, ((mkRat (12937) 125000))⟩,
    ⟨234, true, ((mkRat (2551) 15625))⟩,
    ⟨39, true, ((mkRat (69547) 250000))⟩,
    ⟨134, true, ((mkRat (48709) 200000))⟩,
    ⟨48, true, ((mkRat (75983) 250000))⟩,
    ⟨147, true, ((mkRat (52343) 500000))⟩,
    ⟨489, true, ((mkRat (56517) 500000))⟩,
    ⟨139, true, ((mkRat (3169) 25000))⟩,
    ⟨138, true, ((mkRat (195197) 500000))⟩,
    ⟨136, true, ((mkRat (32873) 200000))⟩,
    ⟨236, true, ((mkRat (108159) 1000000))⟩,
    ⟨56, true, ((mkRat (60063) 500000))⟩,
    ⟨689, true, ((mkRat (93953) 1000000))⟩,
    ⟨149, true, ((mkRat (63793) 500000))⟩,
    ⟨135, true, ((mkRat (120239) 1000000))⟩,
    ⟨169, true, ((mkRat (33663) 250000))⟩,
    ⟨139, true, ((mkRat (138587) 1000000))⟩,
    ⟨456, true, ((mkRat (69539) 500000))⟩,
    ⟨569, true, ((mkRat (107061) 1000000))⟩,
    ⟨568, true, ((mkRat (163023) 1000000))⟩,
    ⟨189, true, ((mkRat (178861) 1000000))⟩,
    ⟨16, true, ((mkRat (153063) 500000))⟩,
    ⟨16, false, ((mkRat (312383) 500000))⟩,
    ⟨37, true, ((mkRat (317813) 1000000))⟩,
    ⟨49, true, ((mkRat (107043) 250000))⟩,
    ⟨89, true, ((mkRat (279953) 1000000))⟩,
    ⟨138, true, ((mkRat (25653) 62500))⟩,
    ⟨235, true, ((mkRat (294159) 1000000))⟩,
    ⟨348, true, ((mkRat (149517) 500000))⟩,
    ⟨46, true, ((mkRat (93931) 500000))⟩,
    ⟨169, true, ((mkRat (78247) 500000))⟩,
    ⟨469, true, ((mkRat (19147) 125000))⟩,
    ⟨358, true, ((mkRat (83639) 200000))⟩,
    ⟨359, true, ((mkRat (29461) 200000))⟩,
    ⟨159, true, ((mkRat (633) 5000))⟩,
    ⟨459, true, ((mkRat (176139) 1000000))⟩,
    ⟨36, true, ((mkRat (176913) 1000000))⟩,
    ⟨169, true, ((mkRat (24799) 125000))⟩,
    ⟨469, true, ((mkRat (76881) 500000))⟩,
    ⟨39, false, ((mkRat (1768) 3125))⟩,
    ⟨149, true, ((mkRat (39081) 250000))⟩,
    ⟨489, true, ((mkRat (29823) 250000))⟩,
    ⟨36, true, ((mkRat (46223) 250000))⟩,
    ⟨236, true, ((mkRat (12351) 100000))⟩,
    ⟨36, false, ((mkRat (241541) 500000))⟩,
    ⟨569, true, ((mkRat (56619) 500000))⟩,
    ⟨49, true, ((mkRat (240733) 500000))⟩,
    ⟨16, false, ((mkRat (280513) 500000))⟩,
    ⟨235, true, ((mkRat (30951) 100000))⟩,
    ⟨348, true, ((mkRat (76323) 250000))⟩,
    ⟨135, true, ((mkRat (36063) 250000))⟩,
    ⟨159, true, ((mkRat (147929) 1000000))⟩,
    ⟨134, true, ((mkRat (3978) 15625))⟩,
    ⟨48, true, ((mkRat (158859) 500000))⟩,
    ⟨139, true, ((mkRat (146719) 1000000))⟩,
    ⟨489, true, ((mkRat (62581) 500000))⟩,
    ⟨136, true, ((mkRat (33867) 200000))⟩,
    ⟨56, true, ((mkRat (3907) 31250))⟩,
    ⟨689, true, ((mkRat (104133) 1000000))⟩,
    ⟨456, true, ((mkRat (35413) 250000))⟩,
    ⟨568, true, ((mkRat (6839) 40000))⟩,
    ⟨189, true, ((mkRat (1911) 10000))⟩,
    ⟨16, true, ((mkRat (19439) 62500))⟩,
    ⟨59, false, ((mkRat (611489) 1000000))⟩,
    ⟨89, true, ((mkRat (290133) 1000000))⟩,
    ⟨138, true, ((mkRat (430819) 1000000))⟩,
    ⟨348, true, ((mkRat (155581) 500000))⟩,
    ⟨46, true, ((mkRat (47717) 250000))⟩,
    ⟨469, true, ((mkRat (21311) 125000))⟩,
    ⟨358, true, ((mkRat (13419) 31250))⟩,
    ⟨359, true, ((mkRat (149219) 1000000))⟩,
    ⟨35, false, ((mkRat (11696) 15625))⟩,
    ⟨459, true, ((mkRat (212569) 1000000))⟩,
    ⟨169, true, ((mkRat (53753) 250000))⟩,
    ⟨469, true, ((mkRat (170797) 1000000))⟩,
    ⟨39, false, ((mkRat (27779) 50000))⟩,
    ⟨149, true, ((mkRat (161371) 1000000))⟩,
    ⟨489, true, ((mkRat (127649) 1000000))⟩,
    ⟨36, true, ((mkRat (46507) 250000))⟩,
    ⟨236, true, ((mkRat (15741) 125000))⟩,
    ⟨36, false, ((mkRat (239387) 500000))⟩,
    ⟨569, true, ((mkRat (115073) 1000000))⟩,
    ⟨16, false, ((mkRat (272203) 500000))⟩,
    ⟨235, true, ((mkRat (38991) 125000))⟩,
    ⟨348, true, ((mkRat (313649) 1000000))⟩,
    ⟨135, true, ((mkRat (29901) 200000))⟩,
    ⟨159, true, ((mkRat (31057) 200000))⟩,
    ⟨134, true, ((mkRat (258103) 1000000))⟩,
    ⟨48, true, ((mkRat (3221) 10000))⟩,
    ⟨139, true, ((mkRat (74313) 500000))⟩,
    ⟨489, true, ((mkRat (129159) 1000000))⟩,
    ⟨136, true, ((mkRat (34119) 200000))⟩,
    ⟨56, true, ((mkRat (125171) 1000000))⟩,
    ⟨689, true, ((mkRat (21587) 200000))⟩,
    ⟨456, true, ((mkRat (142129) 1000000))⟩,
    ⟨568, true, ((mkRat (172859) 1000000))⟩,
    ⟨189, true, ((mkRat (49431) 250000))⟩,
    ⟨16, true, ((mkRat (311171) 1000000))⟩,
    ⟨59, false, ((mkRat (604133) 1000000))⟩,
    ⟨89, true, ((mkRat (58787) 200000))⟩,
    ⟨138, true, ((mkRat (8787) 20000))⟩,
    ⟨348, true, ((mkRat (315159) 1000000))⟩,
    ⟨46, true, ((mkRat (95479) 500000))⟩,
    ⟨469, true, ((mkRat (171989) 1000000))⟩,
    ⟨358, true, ((mkRat (108383) 250000))⟩,
    ⟨359, true, ((mkRat (37417) 250000))⟩,
    ⟨35, false, ((mkRat (185033) 250000))⟩,
    ⟨459, true, ((mkRat (108933) 500000))⟩,
    ⟨169, true, ((mkRat (218827) 1000000))⟩,
    ⟨469, true, ((mkRat (43299) 250000))⟩,
    ⟨149, true, ((mkRat (261) 1600))⟩,
    ⟨489, true, ((mkRat (26119) 200000))⟩,
    ⟨36, true, ((mkRat (93031) 500000))⟩,
    ⟨236, true, ((mkRat (126701) 1000000))⟩,
    ⟨36, false, ((mkRat (7394) 15625))⟩,
    ⟨569, true, ((mkRat (28871) 250000))⟩,
    ⟨16, false, ((mkRat (540591) 1000000))⟩,
    ⟨235, true, ((mkRat (312701) 1000000))⟩,
    ⟨348, true, ((mkRat (63319) 200000))⟩,
    ⟨135, true, ((mkRat (150777) 1000000))⟩,
    ⟨159, true, ((mkRat (157037) 1000000))⟩,
    ⟨134, true, ((mkRat (259341) 1000000))⟩,
    ⟨48, true, ((mkRat (64729) 200000))⟩,
    ⟨489, true, ((mkRat (65599) 500000))⟩,
    ⟨139, true, ((mkRat (149289) 1000000))⟩,
    ⟨136, true, ((mkRat (43217) 250000))⟩,
    ⟨56, true, ((mkRat (5007) 40000))⟩,
    ⟨689, true, ((mkRat (55107) 500000))⟩,
    ⟨456, true, ((mkRat (28457) 200000))⟩,
    ⟨568, true, ((mkRat (347) 2000))⟩,
    ⟨189, true, ((mkRat (200591) 1000000))⟩,
    ⟨16, true, ((mkRat (12447) 40000))⟩,
    ⟨59, false, ((mkRat (602381) 1000000))⟩,
    ⟨89, true, ((mkRat (148107) 500000))⟩,
    ⟨138, true, ((mkRat (1384) 3125))⟩,
    ⟨348, true, ((mkRat (158599) 500000))⟩,
    ⟨46, true, ((mkRat (190961) 1000000))⟩,
    ⟨469, true, ((mkRat (433) 2500))⟩,
    ⟨358, true, ((mkRat (217721) 500000))⟩,
    ⟨359, true, ((mkRat (2341) 15625))⟩,
    ⟨35, false, ((mkRat (368671) 500000))⟩,
    ⟨459, true, ((mkRat (219623) 1000000))⟩,
    ⟨169, true, ((mkRat (219947) 1000000))⟩,
    ⟨469, true, ((mkRat (43487) 250000))⟩,
    ⟨149, true, ((mkRat (40979) 250000))⟩,
    ⟨489, true, ((mkRat (33039) 250000))⟩,
    ⟨36, true, ((mkRat (186063) 1000000))⟩,
    ⟨236, true, ((mkRat (126919) 1000000))⟩,
    ⟨36, false, ((mkRat (471373) 1000000))⟩,
    ⟨569, true, ((mkRat (115623) 1000000))⟩,
    ⟨16, false, ((mkRat (539471) 1000000))⟩,
    ⟨235, true, ((mkRat (312919) 1000000))⟩,
    ⟨348, true, ((mkRat (79539) 250000))⟩,
    ⟨135, true, ((mkRat (151481) 1000000))⟩,
    ⟨159, true, ((mkRat (39389) 250000))⟩,
    ⟨134, true, ((mkRat (259997) 1000000))⟩,
    ⟨48, true, ((mkRat (324463) 1000000))⟩,
    ⟨489, true, ((mkRat (6627) 50000))⟩,
    ⟨139, true, ((mkRat (37397) 250000))⟩,
    ⟨136, true, ((mkRat (4337) 25000))⟩,
    ⟨56, true, ((mkRat (15647) 125000))⟩,
    ⟨689, true, ((mkRat (111179) 1000000))⟩,
    ⟨456, true, ((mkRat (142367) 1000000))⟩,
    ⟨568, true, ((mkRat (86919) 500000))⟩,
    ⟨189, true, ((mkRat (25297) 125000))⟩,
    ⟨16, true, ((mkRat (38897) 125000))⟩,
    ⟨59, false, ((mkRat (300931) 500000))⟩,
    ⟨89, true, ((mkRat (297179) 1000000))⟩,
    ⟨138, true, ((mkRat (111241) 250000))⟩,
    ⟨348, true, ((mkRat (15927) 50000))⟩,
    ⟨358, true, ((mkRat (436643) 1000000))⟩,
    ⟨359, true, ((mkRat (74947) 500000))⟩,
    ⟨35, false, ((mkRat (736479) 1000000))⟩,
    ⟨169, true, ((mkRat (220347) 1000000))⟩,
    ⟨149, true, ((mkRat (32859) 200000))⟩,
    ⟨489, true, ((mkRat (33247) 250000))⟩,
    ⟨236, true, ((mkRat (126981) 1000000))⟩,
    ⟨36, false, ((mkRat (470803) 1000000))⟩,
    ⟨569, true, ((mkRat (7231) 62500))⟩,
    ⟨16, false, ((mkRat (539071) 1000000))⟩,
    ⟨235, true, ((mkRat (312981) 1000000))⟩,
    ⟨348, true, ((mkRat (79747) 250000))⟩,
    ⟨135, true, ((mkRat (151699) 1000000))⟩,
    ⟨159, true, ((mkRat (78871) 500000))⟩,
    ⟨134, true, ((mkRat (260347) 1000000))⟩,
    ⟨48, true, ((mkRat (324899) 1000000))⟩,
    ⟨489, true, ((mkRat (133173) 1000000))⟩,
    ⟨139, true, ((mkRat (149731) 1000000))⟩,
    ⟨136, true, ((mkRat (173663) 1000000))⟩,
    ⟨689, true, ((mkRat (13949) 125000))⟩,
    ⟨456, true, ((mkRat (142411) 1000000))⟩,
    ⟨568, true, ((mkRat (174019) 1000000))⟩,
    ⟨189, true, ((mkRat (203201) 1000000))⟩,
    ⟨59, false, ((mkRat (150419) 250000))⟩,
    ⟨89, true, ((mkRat (37199) 125000))⟩,
    ⟨138, true, ((mkRat (111483) 250000))⟩,
    ⟨348, true, ((mkRat (319173) 1000000))⟩,
    ⟨358, true, ((mkRat (218603) 500000))⟩,
    ⟨359, true, ((mkRat (18741) 125000))⟩,
    ⟨35, false, ((mkRat (147237) 200000))⟩,
    ⟨169, true, ((mkRat (220511) 1000000))⟩,
    ⟨149, true, ((mkRat (164479) 1000000))⟩,
    ⟨489, true, ((mkRat (33343) 250000))⟩,
    ⟨236, true, ((mkRat (63501) 500000))⟩,
    ⟨36, false, ((mkRat (470609) 1000000))⟩,
    ⟨569, true, ((mkRat (14467) 125000))⟩,
    ⟨16, false, ((mkRat (538907) 1000000))⟩,
    ⟨235, true, ((mkRat (156501) 500000))⟩,
    ⟨348, true, ((mkRat (79843) 250000))⟩,
    ⟨135, true, ((mkRat (151777) 1000000))⟩,
    ⟨159, true, ((mkRat (78909) 500000))⟩,
    ⟨134, true, ((mkRat (65127) 250000))⟩,
    ⟨48, true, ((mkRat (325101) 1000000))⟩,
    ⟨489, true, ((mkRat (8341) 62500))⟩,
    ⟨139, true, ((mkRat (749) 5000))⟩,
    ⟨136, true, ((mkRat (173729) 1000000))⟩,
    ⟨689, true, ((mkRat (27941) 250000))⟩,
    ⟨456, true, ((mkRat (142431) 1000000))⟩,
    ⟨568, true, ((mkRat (87051) 500000))⟩,
    ⟨189, true, ((mkRat (203567) 1000000))⟩,
    ⟨59, false, ((mkRat (376) 625))⟩,
    ⟨89, true, ((mkRat (74441) 250000))⟩,
    ⟨138, true, ((mkRat (446367) 1000000))⟩,
    ⟨348, true, ((mkRat (9983) 31250))⟩,
    ⟨358, true, ((mkRat (218729) 500000))⟩,
    ⟨359, true, ((mkRat (18743) 125000))⟩,
    ⟨35, false, ((mkRat (736071) 1000000))⟩,
    ⟨169, true, ((mkRat (27573) 125000))⟩,
    ⟨149, true, ((mkRat (164561) 1000000))⟩,
    ⟨489, true, ((mkRat (133541) 1000000))⟩,
    ⟨236, true, ((mkRat (127009) 1000000))⟩,
    ⟨36, false, ((mkRat (470533) 1000000))⟩,
    ⟨569, true, ((mkRat (57877) 500000))⟩,
    ⟨16, false, ((mkRat (269417) 500000))⟩,
    ⟨235, true, ((mkRat (313009) 1000000))⟩,
    ⟨348, true, ((mkRat (319541) 1000000))⟩,
    ⟨28, true, ((mkRat (298867) 1000000))⟩,
    ⟨135, true, ((mkRat (151809) 1000000))⟩,
    ⟨159, true, ((mkRat (39463) 250000))⟩,
    ⟨134, true, ((mkRat (260579) 1000000))⟩,
    ⟨48, true, ((mkRat (325189) 1000000))⟩,
    ⟨489, true, ((mkRat (16697) 125000))⟩,
    ⟨139, true, ((mkRat (149831) 1000000))⟩,
    ⟨136, true, ((mkRat (43439) 250000))⟩,
    ⟨689, true, ((mkRat (111837) 1000000))⟩,
    ⟨456, true, ((mkRat (3561) 25000))⟩,
    ⟨568, true, ((mkRat (87069) 500000))⟩,
    ⟨189, true, ((mkRat (101861) 500000))⟩,
    ⟨59, false, ((mkRat (300783) 500000))⟩,
    ⟨89, true, ((mkRat (297837) 1000000))⟩,
    ⟨138, true, ((mkRat (446553) 1000000))⟩,
    ⟨348, true, ((mkRat (39947) 125000))⟩,
    ⟨358, true, ((mkRat (87513) 200000))⟩,
    ⟨359, true, ((mkRat (149951) 1000000))⟩,
    ⟨35, false, ((mkRat (368011) 500000))⟩,
    ⟨169, true, ((mkRat (220617) 1000000))⟩,
    ⟨149, true, ((mkRat (164597) 1000000))⟩,
    ⟨489, true, ((mkRat (33403) 250000))⟩,
    ⟨236, true, ((mkRat (31753) 250000))⟩,
    ⟨36, false, ((mkRat (470501) 1000000))⟩,
    ⟨29, true, ((mkRat (88987) 500000))⟩,
    ⟨569, true, ((mkRat (115761) 1000000))⟩,
    ⟨16, false, ((mkRat (538801) 1000000))⟩,
    ⟨235, true, ((mkRat (78253) 250000))⟩,
    ⟨348, true, ((mkRat (79903) 250000))⟩,
    ⟨26, true, ((mkRat (52247) 500000))⟩,
    ⟨135, true, ((mkRat (151823) 1000000))⟩,
    ⟨159, true, ((mkRat (157867) 1000000))⟩,
    ⟨134, true, ((mkRat (260609) 1000000))⟩,
    ⟨48, true, ((mkRat (325227) 1000000))⟩,
    ⟨489, true, ((mkRat (33407) 250000))⟩,
    ⟨139, true, ((mkRat (29969) 200000))⟩,
    ⟨136, true, ((mkRat (21721) 125000))⟩,
    ⟨689, true, ((mkRat (27967) 250000))⟩,
    ⟨189, true, ((mkRat (203789) 1000000))⟩,
    ⟨59, false, ((mkRat (601551) 1000000))⟩,
    ⟨89, true, ((mkRat (74467) 250000))⟩,
    ⟨138, true, ((mkRat (223317) 500000))⟩,
    ⟨348, true, ((mkRat (79907) 250000))⟩,
    ⟨358, true, ((mkRat (109403) 250000))⟩,
    ⟨359, true, ((mkRat (29991) 200000))⟩,
    ⟨35, false, ((mkRat (736001) 1000000))⟩,
    ⟨169, true, ((mkRat (220631) 1000000))⟩,
    ⟨489, true, ((mkRat (133643) 1000000))⟩,
    ⟨236, true, ((mkRat (127013) 1000000))⟩,
    ⟨16, false, ((mkRat (538787) 1000000))⟩,
    ⟨348, true, ((mkRat (319643) 1000000))⟩,
    ⟨135, true, ((mkRat (151829) 1000000))⟩,
    ⟨137, true, ((mkRat (2881) 10000))⟩,
    ⟨134, true, ((mkRat (130311) 500000))⟩,
    ⟨48, true, ((mkRat (325243) 1000000))⟩,
    ⟨489, true, ((mkRat (2673) 20000))⟩,
    ⟨136, true, ((mkRat (173773) 1000000))⟩,
    ⟨689, true, ((mkRat (55941) 500000))⟩,
    ⟨89, true, ((mkRat (148941) 500000))⟩,
    ⟨123, true, ((mkRat (196893) 500000))⟩,
    ⟨348, true, ((mkRat (6393) 20000))⟩,
    ⟨368, true, ((mkRat (148941) 500000))⟩,
    ⟨346, true, ((mkRat (41043) 200000))⟩,
    ⟨46, false, ((mkRat (54369) 125000))⟩,
    ⟨367, true, ((mkRat (172473) 1000000))⟩,
    ⟨39, false, ((mkRat (547831) 1000000))⟩,
    ⟨489, true, ((mkRat (133657) 1000000))⟩]
theorem bittt_node_rmppppmpmStage0Records_eq : bittt_node_rmppppmpmStage0Records = bittt_node_rmppppmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmppppmpmStage0Area0_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area1_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area2_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area3_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area4_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area5_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area6_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area7_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area8_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area9_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area10_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area11_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area12_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area13_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area14_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area15_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area16_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area17_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area18_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area19_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area20_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area21_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area22_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area23_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area24_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area25_checked :
    bittt_node_rmppppmpmStage0.area.checkSlice .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records (300,10) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Area_checked :
    bittt_node_rmppppmpmStage0.area.check .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmppppmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 10)] bittt_node_rmppppmpmStage0Records_eq (by decide +kernel) bittt_node_rmppppmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmpmStage0Area0_checked, bittt_node_rmppppmpmStage0Area1_checked, bittt_node_rmppppmpmStage0Area2_checked, bittt_node_rmppppmpmStage0Area3_checked, bittt_node_rmppppmpmStage0Area4_checked, bittt_node_rmppppmpmStage0Area5_checked, bittt_node_rmppppmpmStage0Area6_checked, bittt_node_rmppppmpmStage0Area7_checked, bittt_node_rmppppmpmStage0Area8_checked, bittt_node_rmppppmpmStage0Area9_checked, bittt_node_rmppppmpmStage0Area10_checked, bittt_node_rmppppmpmStage0Area11_checked, bittt_node_rmppppmpmStage0Area12_checked, bittt_node_rmppppmpmStage0Area13_checked, bittt_node_rmppppmpmStage0Area14_checked, bittt_node_rmppppmpmStage0Area15_checked, bittt_node_rmppppmpmStage0Area16_checked, bittt_node_rmppppmpmStage0Area17_checked, bittt_node_rmppppmpmStage0Area18_checked, bittt_node_rmppppmpmStage0Area19_checked, bittt_node_rmppppmpmStage0Area20_checked, bittt_node_rmppppmpmStage0Area21_checked, bittt_node_rmppppmpmStage0Area22_checked, bittt_node_rmppppmpmStage0Area23_checked, bittt_node_rmppppmpmStage0Area24_checked, bittt_node_rmppppmpmStage0Area25_checked]

theorem bittt_node_rmppppmpmStage0Factors0_checked :
    (listSlice bittt_node_rmppppmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Factors1_checked :
    (listSlice bittt_node_rmppppmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Factors2_checked :
    (listSlice bittt_node_rmppppmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Factors3_checked :
    (listSlice bittt_node_rmppppmpmStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Factors_checked : bittt_node_rmppppmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmpmStage0Factors0_checked, bittt_node_rmppppmpmStage0Factors1_checked, bittt_node_rmppppmpmStage0Factors2_checked, bittt_node_rmppppmpmStage0Factors3_checked]

def bittt_node_rmppppmpmStage0CutData1 : List Cut := (bittt_node_rmppppmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmppppmpmStage0CutBox1 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (50401) 62500)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764681) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (3973) 6250), (mkRat (874319) 1000000)), ((mkRat (755287) 1000000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppmpmStage0Cut1_checked : fastRefineBox (bittt_node_rmppppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0CutData1 = some bittt_node_rmppppmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmppppmpmStage0CutData2 : List Cut := (bittt_node_rmppppmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmppppmpmStage0CutBox2 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (50401) 62500)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764681) 1000000)), ((mkRat (38897) 125000), (mkRat (763199) 1000000)), ((mkRat (64789) 500000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (3973) 6250), (mkRat (874319) 1000000)), ((mkRat (755287) 1000000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppmpmStage0Cut2_checked : fastRefineBox (bittt_node_rmppppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage0CutBox1 bittt_node_rmppppmpmStage0CutData2 = some bittt_node_rmppppmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmppppmpmStage0CutData3 : List Cut := (bittt_node_rmppppmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmppppmpmStage0CutBox3 : Box := [((mkRat (407077) 500000), 1), ((mkRat (74921) 200000), (mkRat (50401) 62500)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764681) 1000000)), ((mkRat (38897) 125000), (mkRat (763199) 1000000)), ((mkRat (64789) 500000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (3973) 6250), (mkRat (874319) 1000000)), ((mkRat (755287) 1000000), 1), ((mkRat (347) 500), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (775487) 1000000))]
theorem bittt_node_rmppppmpmStage0Cut3_checked : fastRefineBox (bittt_node_rmppppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage0CutBox2 bittt_node_rmppppmpmStage0CutData3 = some bittt_node_rmppppmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmppppmpmStage0CutData4 : List Cut := (bittt_node_rmppppmpmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmppppmpmStage0CutBox4 : Box := [((mkRat (407077) 500000), 1), ((mkRat (74921) 200000), (mkRat (50401) 62500)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (38897) 125000), (mkRat (763199) 1000000)), ((mkRat (245719) 1000000), (mkRat (145129) 250000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (3973) 6250), (mkRat (874319) 1000000)), ((mkRat (755287) 1000000), 1), ((mkRat (347) 500), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (775487) 1000000))]
theorem bittt_node_rmppppmpmStage0Cut4_checked : fastRefineBox (bittt_node_rmppppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage0CutBox3 bittt_node_rmppppmpmStage0CutData4 = some bittt_node_rmppppmpmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmppppmpmStage0CutData5 : List Cut := (bittt_node_rmppppmpmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmppppmpmStage0CutBox5 : Box := [((mkRat (407077) 500000), 1), ((mkRat (74921) 200000), (mkRat (50401) 62500)), ((mkRat (4613) 40000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (38897) 125000), (mkRat (645559) 1000000)), ((mkRat (65263) 250000), (mkRat (145129) 250000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (3973) 6250), (mkRat (874319) 1000000)), ((mkRat (755287) 1000000), 1), ((mkRat (347) 500), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (379727) 500000))]
theorem bittt_node_rmppppmpmStage0Cut5_checked : fastRefineBox (bittt_node_rmppppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage0CutBox4 bittt_node_rmppppmpmStage0CutData5 = some bittt_node_rmppppmpmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmppppmpmStage0CutData6 : List Cut := (bittt_node_rmppppmpmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmppppmpmStage0CutBox6 : Box := [((mkRat (407077) 500000), 1), ((mkRat (74921) 200000), (mkRat (50401) 62500)), ((mkRat (4613) 40000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (38897) 125000), (mkRat (645559) 1000000)), ((mkRat (65263) 250000), (mkRat (145129) 250000)), ((mkRat (400961) 500000), 1), ((mkRat (502287) 1000000), (mkRat (843259) 1000000)), ((mkRat (640319) 1000000), (mkRat (436167) 500000)), ((mkRat (767309) 1000000), 1), ((mkRat (347) 500), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (379727) 500000))]
theorem bittt_node_rmppppmpmStage0Cut6_checked : fastRefineBox (bittt_node_rmppppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage0CutBox5 bittt_node_rmppppmpmStage0CutData6 = some bittt_node_rmppppmpmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmppppmpmStage0CutData7 : List Cut := (bittt_node_rmppppmpmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmppppmpmStage0CutBox7 : Box := [((mkRat (407077) 500000), (mkRat (997823) 1000000)), ((mkRat (74921) 200000), (mkRat (50401) 62500)), ((mkRat (4613) 40000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (46601) 500000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (95457) 125000)), ((mkRat (155927) 500000), (mkRat (645559) 1000000)), ((mkRat (65263) 250000), (mkRat (145129) 250000)), ((mkRat (407023) 500000), 1), ((mkRat (502287) 1000000), (mkRat (843259) 1000000)), ((mkRat (640319) 1000000), (mkRat (436167) 500000)), ((mkRat (767309) 1000000), 1), ((mkRat (347) 500), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (379727) 500000))]
theorem bittt_node_rmppppmpmStage0Cut7_checked : fastRefineBox (bittt_node_rmppppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage0CutBox6 bittt_node_rmppppmpmStage0CutData7 = some bittt_node_rmppppmpmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmppppmpmStage0CutData8 : List Cut := (bittt_node_rmppppmpmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmppppmpmStage0CutBox8 : Box := [((mkRat (407077) 500000), (mkRat (997823) 1000000)), ((mkRat (74921) 200000), (mkRat (50401) 62500)), ((mkRat (4613) 40000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (46601) 500000), (mkRat (208803) 1000000)), ((mkRat (470639) 1000000), (mkRat (95457) 125000)), ((mkRat (155927) 500000), (mkRat (645559) 1000000)), ((mkRat (65263) 250000), (mkRat (289577) 500000)), ((mkRat (407023) 500000), 1), ((mkRat (502287) 1000000), (mkRat (843259) 1000000)), ((mkRat (640319) 1000000), (mkRat (436167) 500000)), ((mkRat (767309) 1000000), 1), ((mkRat (347757) 500000), (mkRat (850131) 1000000)), ((mkRat (425397) 1000000), (mkRat (379727) 500000))]
theorem bittt_node_rmppppmpmStage0Cut8_checked : fastRefineBox (bittt_node_rmppppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage0CutBox7 bittt_node_rmppppmpmStage0CutData8 = some bittt_node_rmppppmpmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmppppmpmStage0CutData9 : List Cut := (bittt_node_rmppppmpmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmppppmpmStage0CutBox9 : Box := [((mkRat (407077) 500000), (mkRat (997823) 1000000)), ((mkRat (74921) 200000), (mkRat (50401) 62500)), ((mkRat (4613) 40000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (193671) 500000)), ((mkRat (46601) 500000), (mkRat (208803) 1000000)), ((mkRat (9423) 20000), (mkRat (95457) 125000)), ((mkRat (155927) 500000), (mkRat (80203) 125000)), ((mkRat (265443) 1000000), (mkRat (289577) 500000)), ((mkRat (407023) 500000), 1), ((mkRat (502287) 1000000), (mkRat (843259) 1000000)), ((mkRat (640319) 1000000), (mkRat (436167) 500000)), ((mkRat (767309) 1000000), 1), ((mkRat (347757) 500000), (mkRat (850131) 1000000)), ((mkRat (425397) 1000000), (mkRat (379443) 500000))]
theorem bittt_node_rmppppmpmStage0Cut9_checked : fastRefineBox (bittt_node_rmppppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage0CutBox8 bittt_node_rmppppmpmStage0CutData9 = some bittt_node_rmppppmpmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmppppmpmStage0CutData10 : List Cut := (bittt_node_rmppppmpmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmppppmpmStage0CutBox10 : Box := [((mkRat (407077) 500000), (mkRat (997823) 1000000)), ((mkRat (74921) 200000), (mkRat (402927) 500000)), ((mkRat (4613) 40000), (mkRat (248261) 1000000)), ((mkRat (34951) 125000), (mkRat (193671) 500000)), ((mkRat (46601) 500000), (mkRat (208803) 1000000)), ((mkRat (9423) 20000), (mkRat (95457) 125000)), ((mkRat (155927) 500000), (mkRat (80203) 125000)), ((mkRat (265443) 1000000), (mkRat (289577) 500000)), ((mkRat (407023) 500000), 1), ((mkRat (251307) 500000), (mkRat (843259) 1000000)), ((mkRat (640319) 1000000), (mkRat (436121) 500000)), ((mkRat (191961) 250000), 1), ((mkRat (347757) 500000), (mkRat (850131) 1000000)), ((mkRat (425397) 1000000), (mkRat (379443) 500000))]
theorem bittt_node_rmppppmpmStage0Cut10_checked : fastRefineBox (bittt_node_rmppppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage0CutBox9 bittt_node_rmppppmpmStage0CutData10 = some bittt_node_rmppppmpmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmppppmpmStage0CutData11 : List Cut := (bittt_node_rmppppmpmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmppppmpmStage0CutBox11 : Box := [((mkRat (407077) 500000), (mkRat (124207) 125000)), ((mkRat (74921) 200000), (mkRat (402927) 500000)), ((mkRat (4613) 40000), (mkRat (248261) 1000000)), ((mkRat (34951) 125000), (mkRat (193671) 500000)), ((mkRat (93593) 1000000), (mkRat (208803) 1000000)), ((mkRat (9423) 20000), (mkRat (381423) 500000)), ((mkRat (155927) 500000), (mkRat (80203) 125000)), ((mkRat (265443) 1000000), (mkRat (289577) 500000)), ((mkRat (407023) 500000), 1), ((mkRat (251307) 500000), (mkRat (421537) 500000)), ((mkRat (640927) 1000000), (mkRat (436121) 500000)), ((mkRat (191961) 250000), 1), ((mkRat (347757) 500000), (mkRat (850131) 1000000)), ((mkRat (425397) 1000000), (mkRat (379443) 500000))]
theorem bittt_node_rmppppmpmStage0Cut11_checked : fastRefineBox (bittt_node_rmppppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage0CutBox10 bittt_node_rmppppmpmStage0CutData11 = some bittt_node_rmppppmpmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmppppmpmStage0CutData12 : List Cut := (bittt_node_rmppppmpmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmppppmpmStage0CutBox12 : Box := [((mkRat (102043) 125000), (mkRat (124207) 125000)), ((mkRat (74921) 200000), (mkRat (402927) 500000)), ((mkRat (4613) 40000), (mkRat (248261) 1000000)), ((mkRat (34951) 125000), (mkRat (193671) 500000)), ((mkRat (93593) 1000000), (mkRat (208803) 1000000)), ((mkRat (9423) 20000), (mkRat (378489) 500000)), ((mkRat (156581) 500000), (mkRat (80203) 125000)), ((mkRat (265443) 1000000), (mkRat (289577) 500000)), ((mkRat (163537) 200000), 1), ((mkRat (251307) 500000), (mkRat (421537) 500000)), ((mkRat (640927) 1000000), (mkRat (436121) 500000)), ((mkRat (191961) 250000), 1), ((mkRat (347757) 500000), (mkRat (850131) 1000000)), ((mkRat (428467) 1000000), (mkRat (379443) 500000))]
theorem bittt_node_rmppppmpmStage0Cut12_checked : fastRefineBox (bittt_node_rmppppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage0CutBox11 bittt_node_rmppppmpmStage0CutData12 = some bittt_node_rmppppmpmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmppppmpmStage0CutData13 : List Cut := (bittt_node_rmppppmpmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmppppmpmStage0CutBox13 : Box := [((mkRat (102043) 125000), (mkRat (124207) 125000)), ((mkRat (74921) 200000), (mkRat (402927) 500000)), ((mkRat (4613) 40000), (mkRat (248261) 1000000)), ((mkRat (34951) 125000), (mkRat (193671) 500000)), ((mkRat (93593) 1000000), (mkRat (20021) 100000)), ((mkRat (240863) 500000), (mkRat (378489) 500000)), ((mkRat (156581) 500000), (mkRat (80203) 125000)), ((mkRat (265443) 1000000), (mkRat (114467) 200000)), ((mkRat (163537) 200000), 1), ((mkRat (251307) 500000), (mkRat (421537) 500000)), ((mkRat (640927) 1000000), (mkRat (436121) 500000)), ((mkRat (191961) 250000), 1), ((mkRat (69843) 100000), (mkRat (106207) 125000)), ((mkRat (428467) 1000000), (mkRat (379443) 500000))]
theorem bittt_node_rmppppmpmStage0Cut13_checked : fastRefineBox (bittt_node_rmppppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage0CutBox12 bittt_node_rmppppmpmStage0CutData13 = some bittt_node_rmppppmpmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmppppmpmStage0CutData14 : List Cut := (bittt_node_rmppppmpmStage0.coordinate.updates.drop 65).take 4
def bittt_node_rmppppmpmStage0CutBox14 : Box := [((mkRat (102043) 125000), (mkRat (124207) 125000)), ((mkRat (74921) 200000), (mkRat (402927) 500000)), ((mkRat (4613) 40000), (mkRat (247627) 1000000)), ((mkRat (34951) 125000), (mkRat (193671) 500000)), ((mkRat (93593) 1000000), (mkRat (20021) 100000)), ((mkRat (240863) 500000), (mkRat (378489) 500000)), ((mkRat (156581) 500000), (mkRat (641329) 1000000)), ((mkRat (133689) 500000), (mkRat (114467) 200000)), ((mkRat (163537) 200000), 1), ((mkRat (251307) 500000), (mkRat (421537) 500000)), ((mkRat (640927) 1000000), (mkRat (436121) 500000)), ((mkRat (191961) 250000), 1), ((mkRat (69843) 100000), (mkRat (106207) 125000)), ((mkRat (428467) 1000000), (mkRat (47423) 62500))]
theorem bittt_node_rmppppmpmStage0Cut14_checked : fastRefineBox (bittt_node_rmppppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage0CutBox13 bittt_node_rmppppmpmStage0CutData14 = some bittt_node_rmppppmpmStage0CutBox14 := by
  decide +kernel

theorem bittt_node_rmppppmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmppppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0.coordinate.updates = some bittt_node_rmppppmpmStage0.coordinate.final := by
  let chunks := bittt_node_rmppppmpmStage0CutData1 ++ (bittt_node_rmppppmpmStage0CutData2 ++ (bittt_node_rmppppmpmStage0CutData3 ++ (bittt_node_rmppppmpmStage0CutData4 ++ (bittt_node_rmppppmpmStage0CutData5 ++ (bittt_node_rmppppmpmStage0CutData6 ++ (bittt_node_rmppppmpmStage0CutData7 ++ (bittt_node_rmppppmpmStage0CutData8 ++ (bittt_node_rmppppmpmStage0CutData9 ++ (bittt_node_rmppppmpmStage0CutData10 ++ (bittt_node_rmppppmpmStage0CutData11 ++ (bittt_node_rmppppmpmStage0CutData12 ++ (bittt_node_rmppppmpmStage0CutData13 ++ (bittt_node_rmppppmpmStage0CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rmppppmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmppppmpmStage0CutBox14 = bittt_node_rmppppmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmppppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage0Input updates = some bittt_node_rmppppmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmppppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmppppmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmppppmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmppppmpmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmppppmpmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmppppmpmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmppppmpmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmppppmpmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmppppmpmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmppppmpmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmppppmpmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmppppmpmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmppppmpmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmppppmpmStage0Cut13_checked (bittt_node_rmppppmpmStage0Cut14_checked)))))))))))))))

theorem bittt_node_rmppppmpmStage0Coordinate_checked :
    bittt_node_rmppppmpmStage0.coordinate.check .bittt bittt_node_rmppppmpmStage0Input bittt_node_rmppppmpmStage0Facts6 bittt_node_rmppppmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmppppmpmStage0Factors_checked bittt_node_rmppppmpmStage0Cuts_checked

theorem bittt_node_rmppppmpmStage0_checked : bittt_node_rmppppmpmStage0.check .bittt bittt_node_rmppppmpmStage0Input (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmppppmpmStage0Signs_checked bittt_node_rmppppmpmStage0Area_checked (bittt_node_rmppppmpmStage0Records_eq ▸ bittt_node_rmppppmpmStage0Coordinate_checked)

def bittt_node_rmppppmpmStage1Input : Box := [((mkRat (102043) 125000), (mkRat (124207) 125000)), ((mkRat (74921) 200000), (mkRat (402927) 500000)), ((mkRat (4613) 40000), (mkRat (247627) 1000000)), ((mkRat (34951) 125000), (mkRat (193671) 500000)), ((mkRat (93593) 1000000), (mkRat (20021) 100000)), ((mkRat (240863) 500000), (mkRat (378489) 500000)), ((mkRat (156581) 500000), (mkRat (641329) 1000000)), ((mkRat (133689) 500000), (mkRat (114467) 200000)), ((mkRat (163537) 200000), 1), ((mkRat (251307) 500000), (mkRat (421537) 500000)), ((mkRat (640927) 1000000), (mkRat (436121) 500000)), ((mkRat (191961) 250000), 1), ((mkRat (69843) 100000), (mkRat (106207) 125000)), ((mkRat (428467) 1000000), (mkRat (47423) 62500))]

def bittt_node_rmppppmpmStage1Facts0 : List SFact := (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmppppmpmStage1SignData1 : List SignStep := (bittt_node_rmppppmpmStage1.signs.drop 0).take 8
def bittt_node_rmppppmpmStage1Facts1 : List SFact := bittt_node_rmppppmpmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmStage1Facts0
theorem bittt_node_rmppppmpmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts0 bittt_node_rmppppmpmStage1SignData1 = some bittt_node_rmppppmpmStage1Facts1 := by
  decide +kernel

def bittt_node_rmppppmpmStage1SignData2 : List SignStep := (bittt_node_rmppppmpmStage1.signs.drop 8).take 8
def bittt_node_rmppppmpmStage1Facts2 : List SFact := bittt_node_rmppppmpmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmStage1Facts1
theorem bittt_node_rmppppmpmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts1 bittt_node_rmppppmpmStage1SignData2 = some bittt_node_rmppppmpmStage1Facts2 := by
  decide +kernel

def bittt_node_rmppppmpmStage1SignData3 : List SignStep := (bittt_node_rmppppmpmStage1.signs.drop 16).take 8
def bittt_node_rmppppmpmStage1Facts3 : List SFact := bittt_node_rmppppmpmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmStage1Facts2
theorem bittt_node_rmppppmpmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts2 bittt_node_rmppppmpmStage1SignData3 = some bittt_node_rmppppmpmStage1Facts3 := by
  decide +kernel

def bittt_node_rmppppmpmStage1SignData4 : List SignStep := (bittt_node_rmppppmpmStage1.signs.drop 24).take 8
def bittt_node_rmppppmpmStage1Facts4 : List SFact := bittt_node_rmppppmpmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmStage1Facts3
theorem bittt_node_rmppppmpmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts3 bittt_node_rmppppmpmStage1SignData4 = some bittt_node_rmppppmpmStage1Facts4 := by
  decide +kernel

def bittt_node_rmppppmpmStage1SignData5 : List SignStep := (bittt_node_rmppppmpmStage1.signs.drop 32).take 8
def bittt_node_rmppppmpmStage1Facts5 : List SFact := bittt_node_rmppppmpmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmStage1Facts4
theorem bittt_node_rmppppmpmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts4 bittt_node_rmppppmpmStage1SignData5 = some bittt_node_rmppppmpmStage1Facts5 := by
  decide +kernel

def bittt_node_rmppppmpmStage1SignData6 : List SignStep := (bittt_node_rmppppmpmStage1.signs.drop 40).take 6
def bittt_node_rmppppmpmStage1Facts6 : List SFact := bittt_node_rmppppmpmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmStage1Facts5
theorem bittt_node_rmppppmpmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts5 bittt_node_rmppppmpmStage1SignData6 = some bittt_node_rmppppmpmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts0 bittt_node_rmppppmpmStage1.signs = some bittt_node_rmppppmpmStage1Facts6 := by
  let chunks := bittt_node_rmppppmpmStage1SignData1 ++ (bittt_node_rmppppmpmStage1SignData2 ++ (bittt_node_rmppppmpmStage1SignData3 ++ (bittt_node_rmppppmpmStage1SignData4 ++ (bittt_node_rmppppmpmStage1SignData5 ++ (bittt_node_rmppppmpmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmppppmpmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts0 steps = some bittt_node_rmppppmpmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmppppmpmStage1Signs1_checked (replaySigns_compose bittt_node_rmppppmpmStage1Signs2_checked (replaySigns_compose bittt_node_rmppppmpmStage1Signs3_checked (replaySigns_compose bittt_node_rmppppmpmStage1Signs4_checked (replaySigns_compose bittt_node_rmppppmpmStage1Signs5_checked (bittt_node_rmppppmpmStage1Signs6_checked))))))

theorem bittt_node_rmppppmpmStage1Seeds0_checked :
    (listSlice bittt_node_rmppppmpmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Seeds1_checked :
    (listSlice bittt_node_rmppppmpmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Seeds2_checked :
    (listSlice bittt_node_rmppppmpmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Seeds3_checked :
    (listSlice bittt_node_rmppppmpmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Seeds4_checked :
    (listSlice bittt_node_rmppppmpmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Seeds5_checked :
    (listSlice bittt_node_rmppppmpmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Seeds6_checked :
    (listSlice bittt_node_rmppppmpmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Seeds7_checked :
    (listSlice bittt_node_rmppppmpmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Seeds_checked : bittt_node_rmppppmpmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmpmStage1Seeds0_checked, bittt_node_rmppppmpmStage1Seeds1_checked, bittt_node_rmppppmpmStage1Seeds2_checked, bittt_node_rmppppmpmStage1Seeds3_checked, bittt_node_rmppppmpmStage1Seeds4_checked, bittt_node_rmppppmpmStage1Seeds5_checked, bittt_node_rmppppmpmStage1Seeds6_checked, bittt_node_rmppppmpmStage1Seeds7_checked]

def bittt_node_rmppppmpmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (102043) 125000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (65402113861) 125000000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (18045696823) 100000000000))⟩,
    ⟨34, true, ((mkRat (452041831283) 500000000000))⟩,
    ⟨35, true, ((mkRat (43214859833) 100000000000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (27258654211) 125000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (122781757673) 250000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (606027241) 2500000000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (124207) 125000))⟩,
    ⟨14, false, ((mkRat (24055293897) 62500000000))⟩,
    ⟨16, false, ((mkRat (79657551103) 125000000000))⟩,
    ⟨17, false, ((mkRat (124207) 125000))⟩,
    ⟨19, false, ((mkRat (13191652849) 15625000000))⟩,
    ⟨24, false, ((mkRat (402927) 500000))⟩,
    ⟨34, false, ((mkRat (4838771037) 5000000000))⟩,
    ⟨35, false, ((mkRat (29847375491) 40000000000))⟩,
    ⟨37, false, ((mkRat (5990195819) 8000000000))⟩,
    ⟨38, false, ((mkRat (37043403749) 40000000000))⟩,
    ⟨47, false, ((mkRat (53716569043) 62500000000))⟩,
    ⟨48, false, ((mkRat (20548333589) 31250000000))⟩,
    ⟨49, false, ((mkRat (91231649883) 125000000000))⟩,
    ⟨57, false, ((mkRat (354968423949) 500000000000))⟩,
    ⟨59, false, ((mkRat (603069387637) 1000000000000))⟩,
    ⟨123, false, ((mkRat (142837961291) 200000000000))⟩,
    ⟨134, false, ((mkRat (227595050749) 500000000000))⟩,
    ⟨138, false, ((mkRat (397557107299) 500000000000))⟩,
    ⟨235, false, ((mkRat (271498207417) 500000000000))⟩,
    ⟨348, false, ((mkRat (10485769679) 20000000000))⟩,
    ⟨367, false, ((mkRat (249922833831) 500000000000))⟩,
    ⟨12, true, ((mkRat (45807) 125000))⟩,
    ⟨37, true, ((mkRat (404069) 1000000))⟩,
    ⟨27, true, ((mkRat (53493) 250000))⟩,
    ⟨36, true, ((mkRat (189859) 1000000))⟩,
    ⟨135, true, ((mkRat (132707) 1000000))⟩,
    ⟨39, true, ((mkRat (283473) 1000000))⟩,
    ⟨134, true, ((mkRat (246249) 1000000))⟩,
    ⟨48, true, ((mkRat (355721) 1000000))⟩,
    ⟨147, true, ((mkRat (54461) 500000))⟩,
    ⟨178, true, ((mkRat (113461) 1000000))⟩,
    ⟨236, true, ((mkRat (11751) 100000))⟩,
    ⟨489, true, ((mkRat (2036) 15625))⟩,
    ⟨137, true, ((mkRat (338977) 1000000))⟩,
    ⟨138, true, ((mkRat (98887) 250000))⟩,
    ⟨136, true, ((mkRat (85601) 500000))⟩,
    ⟨56, true, ((mkRat (25743) 200000))⟩,
    ⟨678, true, ((mkRat (116817) 1000000))⟩,
    ⟨135, true, ((mkRat (35761) 250000))⟩,
    ⟨179, true, ((mkRat (44777) 250000))⟩,
    ⟨139, true, ((mkRat (76777) 500000))⟩,
    ⟨456, true, ((mkRat (142627) 1000000))⟩,
    ⟨569, true, ((mkRat (6961) 62500))⟩,
    ⟨568, true, ((mkRat (173573) 1000000))⟩,
    ⟨169, true, ((mkRat (151267) 1000000))⟩,
    ⟨689, true, ((mkRat (51031) 500000))⟩,
    ⟨479, true, ((mkRat (15453) 100000))⟩,
    ⟨189, true, ((mkRat (207721) 1000000))⟩,
    ⟨16, true, ((mkRat (62943) 200000))⟩,
    ⟨16, false, ((mkRat (599999) 1000000))⟩,
    ⟨37, true, ((mkRat (469473) 1000000))⟩,
    ⟨78, true, ((mkRat (302817) 1000000))⟩,
    ⟨137, true, ((mkRat (212831) 500000))⟩,
    ⟨138, true, ((mkRat (18171) 40000))⟩,
    ⟨235, true, ((mkRat (30351) 100000))⟩,
    ⟨347, true, ((mkRat (34053) 100000))⟩,
    ⟨348, true, ((mkRat (19769) 62500))⟩,
    ⟨368, true, ((mkRat (144031) 500000))⟩,
    ⟨46, true, ((mkRat (196309) 1000000))⟩,
    ⟨167, true, ((mkRat (25439) 100000))⟩,
    ⟨169, true, ((mkRat (168207) 1000000))⟩,
    ⟨467, true, ((mkRat (248129) 1000000))⟩,
    ⟨468, true, ((mkRat (208991) 1000000))⟩,
    ⟨357, true, ((mkRat (392257) 1000000))⟩,
    ⟨358, true, ((mkRat (88181) 200000))⟩,
    ⟨359, true, ((mkRat (30731) 200000))⟩,
    ⟨578, true, ((mkRat (74321) 500000))⟩,
    ⟨159, true, ((mkRat (66821) 500000))⟩,
    ⟨457, true, ((mkRat (9487) 50000))⟩,
    ⟨36, true, ((mkRat (112549) 500000))⟩,
    ⟨69, true, ((mkRat (94409) 1000000))⟩,
    ⟨169, true, ((mkRat (51729) 250000))⟩,
    ⟨467, true, ((mkRat (126657) 500000))⟩,
    ⟨146, true, ((mkRat (33249) 200000))⟩,
    ⟨236, true, ((mkRat (62977) 500000))⟩,
    ⟨678, true, ((mkRat (7023) 50000))⟩,
    ⟨36, false, ((mkRat (14833) 31250))⟩,
    ⟨489, true, ((mkRat (4879) 31250))⟩,
    ⟨589, true, ((mkRat (103829) 500000))⟩,
    ⟨16, false, ((mkRat (542941) 1000000))⟩,
    ⟨35, true, ((mkRat (446813) 1000000))⟩,
    ⟨47, true, ((mkRat (542623) 1000000))⟩,
    ⟨78, true, ((mkRat (16323) 50000))⟩,
    ⟨89, true, ((mkRat (289471) 1000000))⟩,
    ⟨235, true, ((mkRat (155977) 500000))⟩,
    ⟨348, true, ((mkRat (21383) 62500))⟩,
    ⟨358, true, ((mkRat (454313) 1000000))⟩,
    ⟨27, true, ((mkRat (238093) 1000000))⟩,
    ⟨135, true, ((mkRat (42289) 250000))⟩,
    ⟨159, true, ((mkRat (154317) 1000000))⟩,
    ⟨134, true, ((mkRat (54607) 200000))⟩,
    ⟨48, true, ((mkRat (197207) 500000))⟩,
    ⟨147, true, ((mkRat (58103) 500000))⟩,
    ⟨178, true, ((mkRat (120173) 1000000))⟩,
    ⟨236, true, ((mkRat (66777) 500000))⟩,
    ⟨138, true, ((mkRat (117433) 250000))⟩,
    ⟨136, true, ((mkRat (88609) 500000))⟩,
    ⟨56, true, ((mkRat (135213) 1000000))⟩,
    ⟨157, true, ((mkRat (11237) 62500))⟩,
    ⟨167, true, ((mkRat (58151) 200000))⟩,
    ⟨678, true, ((mkRat (146199) 1000000))⟩,
    ⟨179, true, ((mkRat (93279) 500000))⟩,
    ⟨689, true, ((mkRat (8023) 62500))⟩,
    ⟨479, true, ((mkRat (41189) 250000))⟩,
    ⟨35, false, ((mkRat (1463) 2000))⟩,
    ⟨16, true, ((mkRat (321213) 1000000))⟩,
    ⟨17, true, ((mkRat (88121) 125000))⟩,
    ⟨35, true, ((mkRat (453311) 1000000))⟩,
    ⟨78, true, ((mkRat (332199) 1000000))⟩,
    ⟨137, true, ((mkRat (54139) 125000))⟩,
    ⟨235, true, ((mkRat (159777) 500000))⟩,
    ⟨347, true, ((mkRat (87689) 250000))⟩,
    ⟨368, true, ((mkRat (4912) 15625))⟩,
    ⟨46, true, ((mkRat (100181) 500000))⟩,
    ⟨57, false, ((mkRat (687561) 1000000))⟩,
    ⟨346, true, ((mkRat (111547) 500000))⟩,
    ⟨467, true, ((mkRat (134039) 500000))⟩,
    ⟨468, true, ((mkRat (227291) 1000000))⟩,
    ⟨135, true, ((mkRat (85093) 500000))⟩,
    ⟨345, true, ((mkRat (352177) 1000000))⟩,
    ⟨457, true, ((mkRat (10763) 50000))⟩,
    ⟨458, true, ((mkRat (167631) 1000000))⟩,
    ⟨36, true, ((mkRat (28521) 125000))⟩,
    ⟨69, true, ((mkRat (95017) 1000000))⟩,
    ⟨678, true, ((mkRat (154681) 1000000))⟩,
    ⟨167, true, ((mkRat (58677) 200000))⟩,
    ⟨169, true, ((mkRat (111251) 500000))⟩,
    ⟨346, true, ((mkRat (224791) 1000000))⟩,
    ⟨467, true, ((mkRat (11277) 40000))⟩,
    ⟨468, true, ((mkRat (228717) 1000000))⟩,
    ⟨489, true, ((mkRat (80689) 500000))⟩,
    ⟨146, true, ((mkRat (87109) 500000))⟩,
    ⟨36, false, ((mkRat (232501) 500000))⟩,
    ⟨369, true, ((mkRat (95637) 1000000))⟩,
    ⟨489, true, ((mkRat (164603) 1000000))⟩,
    ⟨35, false, ((mkRat (73047) 100000))⟩,
    ⟨17, true, ((mkRat (353799) 500000))⟩,
    ⟨16, false, ((mkRat (526747) 1000000))⟩,
    ⟨35, true, ((mkRat (456381) 1000000))⟩,
    ⟨47, true, ((mkRat (575287) 1000000))⟩,
    ⟨78, true, ((mkRat (340681) 1000000))⟩,
    ⟨348, true, ((mkRat (350603) 1000000))⟩,
    ⟨368, true, ((mkRat (63401) 200000))⟩,
    ⟨27, true, ((mkRat (119683) 500000))⟩,
    ⟨18, true, ((mkRat (532783) 1000000))⟩,
    ⟨135, true, ((mkRat (87709) 500000))⟩,
    ⟨159, true, ((mkRat (161813) 1000000))⟩,
    ⟨139, true, ((mkRat (79213) 500000))⟩,
    ⟨346, true, ((mkRat (56277) 250000))⟩,
    ⟨369, true, ((mkRat (96161) 1000000))⟩,
    ⟨134, true, ((mkRat (276631) 1000000))⟩,
    ⟨48, true, ((mkRat (49951) 125000))⟩,
    ⟨147, true, ((mkRat (4833) 40000))⟩,
    ⟨178, true, ((mkRat (6223) 50000))⟩,
    ⟨46, true, ((mkRat (200681) 1000000))⟩,
    ⟨136, true, ((mkRat (91469) 500000))⟩,
    ⟨236, true, ((mkRat (139101) 1000000))⟩,
    ⟨56, true, ((mkRat (136859) 1000000))⟩,
    ⟨167, true, ((mkRat (61937) 200000))⟩,
    ⟨689, true, ((mkRat (34513) 250000))⟩,
    ⟨479, true, ((mkRat (10383) 62500))⟩,
    ⟨16, true, ((mkRat (322859) 1000000))⟩,
    ⟨17, true, ((mkRat (90693) 125000))⟩,
    ⟨35, true, ((mkRat (458027) 1000000))⟩,
    ⟨47, true, ((mkRat (287803) 500000))⟩,
    ⟨89, true, ((mkRat (326069) 1000000))⟩,
    ⟨235, true, ((mkRat (325101) 1000000))⟩,
    ⟨347, true, ((mkRat (5502) 15625))⟩,
    ⟨368, true, ((mkRat (327213) 1000000))⟩,
    ⟨46, true, ((mkRat (201389) 1000000))⟩,
    ⟨57, false, ((mkRat (681299) 1000000))⟩,
    ⟨346, true, ((mkRat (14373) 62500))⟩,
    ⟨468, true, ((mkRat (58287) 250000))⟩,
    ⟨35, false, ((mkRat (144977) 200000))⟩,
    ⟨135, true, ((mkRat (44107) 250000))⟩,
    ⟨345, true, ((mkRat (36111) 100000))⟩,
    ⟨457, true, ((mkRat (114781) 500000))⟩,
    ⟨458, true, ((mkRat (171877) 1000000))⟩,
    ⟨36, true, ((mkRat (114473) 500000))⟩,
    ⟨69, true, ((mkRat (95171) 1000000))⟩,
    ⟨678, true, ((mkRat (161821) 1000000))⟩,
    ⟨169, true, ((mkRat (228207) 1000000))⟩,
    ⟨346, true, ((mkRat (115021) 500000))⟩,
    ⟨467, true, ((mkRat (148549) 500000))⟩,
    ⟨468, true, ((mkRat (234837) 1000000))⟩,
    ⟨146, true, ((mkRat (177159) 1000000))⟩,
    ⟨36, false, ((mkRat (115163) 250000))⟩,
    ⟨369, true, ((mkRat (98847) 1000000))⟩,
    ⟨489, true, ((mkRat (83659) 500000))⟩,
    ⟨35, false, ((mkRat (181057) 250000))⟩,
    ⟨16, false, ((mkRat (65111) 125000))⟩,
    ⟨35, true, ((mkRat (91761) 200000))⟩,
    ⟨38, true, ((mkRat (351271) 500000))⟩,
    ⟨47, true, ((mkRat (591487) 1000000))⟩,
    ⟨78, true, ((mkRat (347821) 1000000))⟩,
    ⟨89, true, ((mkRat (326223) 1000000))⟩,
    ⟨348, true, ((mkRat (176659) 500000))⟩,
    ⟨368, true, ((mkRat (329899) 1000000))⟩,
    ⟨27, true, ((mkRat (48209) 200000))⟩,
    ⟨18, true, ((mkRat (539627) 1000000))⟩,
    ⟨135, true, ((mkRat (178413) 1000000))⟩,
    ⟨159, true, ((mkRat (41163) 250000))⟩,
    ⟨139, true, ((mkRat (159479) 1000000))⟩,
    ⟨346, true, ((mkRat (230251) 1000000))⟩,
    ⟨39, true, ((mkRat (71247) 250000))⟩,
    ⟨369, true, ((mkRat (99361) 1000000))⟩,
    ⟨134, true, ((mkRat (277783) 1000000))⟩,
    ⟨48, true, ((mkRat (401273) 1000000))⟩,
    ⟨147, true, ((mkRat (123117) 1000000))⟩,
    ⟨178, true, ((mkRat (128333) 1000000))⟩,
    ⟨46, true, ((mkRat (40547) 200000))⟩,
    ⟨136, true, ((mkRat (93739) 500000))⟩,
    ⟨236, true, ((mkRat (70683) 500000))⟩,
    ⟨56, true, ((mkRat (34319) 250000))⟩,
    ⟨167, true, ((mkRat (79501) 250000))⟩,
    ⟨689, true, ((mkRat (142679) 1000000))⟩,
    ⟨479, true, ((mkRat (20821) 125000))⟩,
    ⟨16, true, ((mkRat (80819) 250000))⟩,
    ⟨17, true, ((mkRat (18357) 25000))⟩,
    ⟨35, true, ((mkRat (229611) 500000))⟩,
    ⟨37, true, ((mkRat (117747) 250000))⟩,
    ⟨38, true, ((mkRat (704211) 1000000))⟩,
    ⟨47, true, ((mkRat (592833) 1000000))⟩,
    ⟨89, true, ((mkRat (6617) 20000))⟩,
    ⟨235, true, ((mkRat (163683) 500000))⟩,
    ⟨347, true, ((mkRat (44071) 125000))⟩,
    ⟨368, true, ((mkRat (1047) 3125))⟩,
    ⟨57, false, ((mkRat (339081) 500000))⟩,
    ⟨346, true, ((mkRat (234581) 1000000))⟩,
    ⟨468, true, ((mkRat (47171) 200000))⟩,
    ⟨35, false, ((mkRat (144217) 200000))⟩,
    ⟨457, true, ((mkRat (238043) 1000000))⟩,
    ⟨458, true, ((mkRat (21693) 125000))⟩,
    ⟨36, true, ((mkRat (45927) 200000))⟩,
    ⟨69, true, ((mkRat (9521) 100000))⟩,
    ⟨678, true, ((mkRat (165863) 1000000))⟩,
    ⟨169, true, ((mkRat (14379) 62500))⟩,
    ⟨467, true, ((mkRat (305603) 1000000))⟩,
    ⟨468, true, ((mkRat (237139) 1000000))⟩,
    ⟨146, true, ((mkRat (178847) 1000000))⟩,
    ⟨36, false, ((mkRat (229077) 500000))⟩,
    ⟨39, true, ((mkRat (71321) 250000))⟩,
    ⟨369, true, ((mkRat (101041) 1000000))⟩,
    ⟨489, true, ((mkRat (42063) 250000))⟩,
    ⟨16, false, ((mkRat (32437) 62500))⟩,
    ⟨35, true, ((mkRat (459911) 1000000))⟩,
    ⟨37, true, ((mkRat (117821) 250000))⟩,
    ⟨38, true, ((mkRat (354567) 500000))⟩,
    ⟨47, true, ((mkRat (300669) 500000))⟩,
    ⟨78, true, ((mkRat (351863) 1000000))⟩,
    ⟨89, true, ((mkRat (330889) 1000000))⟩,
    ⟨348, true, ((mkRat (88563) 250000))⟩,
    ⟨368, true, ((mkRat (4209) 12500))⟩,
    ⟨27, true, ((mkRat (242531) 1000000))⟩,
    ⟨18, true, ((mkRat (135733) 250000))⟩,
    ⟨36, true, ((mkRat (57433) 250000))⟩,
    ⟨135, true, ((mkRat (89939) 500000))⟩,
    ⟨159, true, ((mkRat (82793) 500000))⟩,
    ⟨346, true, ((mkRat (234801) 1000000))⟩,
    ⟨139, true, ((mkRat (160337) 1000000))⟩,
    ⟨39, true, ((mkRat (286157) 1000000))⟩,
    ⟨369, true, ((mkRat (50689) 500000))⟩,
    ⟨134, true, ((mkRat (278179) 1000000))⟩,
    ⟨48, true, ((mkRat (80369) 200000))⟩,
    ⟨147, true, ((mkRat (12451) 100000))⟩,
    ⟨178, true, ((mkRat (32607) 250000))⟩,
    ⟨46, true, ((mkRat (101719) 500000))⟩,
    ⟨136, true, ((mkRat (189993) 1000000))⟩,
    ⟨236, true, ((mkRat (71391) 500000))⟩,
    ⟨56, true, ((mkRat (68761) 500000))⟩,
    ⟨167, true, ((mkRat (322927) 1000000))⟩,
    ⟨689, true, ((mkRat (7239) 50000))⟩,
    ⟨479, true, ((mkRat (166719) 1000000))⟩,
    ⟨16, true, ((mkRat (161761) 500000))⟩,
    ⟨17, true, ((mkRat (739449) 1000000))⟩,
    ⟨35, true, ((mkRat (230127) 500000))⟩,
    ⟨37, true, ((mkRat (472157) 1000000))⟩,
    ⟨38, true, ((mkRat (355023) 500000))⟩,
    ⟨47, true, ((mkRat (602041) 1000000))⟩,
    ⟨89, true, ((mkRat (33299) 100000))⟩,
    ⟨235, true, ((mkRat (164391) 500000))⟩,
    ⟨347, true, ((mkRat (352719) 1000000))⟩,
    ⟨368, true, ((mkRat (169579) 500000))⟩,
    ⟨57, false, ((mkRat (169147) 250000))⟩,
    ⟨346, true, ((mkRat (11859) 50000))⟩,
    ⟨35, false, ((mkRat (719641) 1000000))⟩,
    ⟨457, true, ((mkRat (242531) 1000000))⟩,
    ⟨458, true, ((mkRat (174171) 1000000))⟩,
    ⟨36, true, ((mkRat (230133) 1000000))⟩,
    ⟨69, true, ((mkRat (95233) 1000000))⟩,
    ⟨678, true, ((mkRat (83881) 500000))⟩,
    ⟨169, true, ((mkRat (230981) 1000000))⟩,
    ⟨467, true, ((mkRat (310047) 1000000))⟩,
    ⟨468, true, ((mkRat (119003) 500000))⟩,
    ⟨146, true, ((mkRat (89857) 500000))⟩,
    ⟨36, false, ((mkRat (91441) 200000))⟩,
    ⟨39, true, ((mkRat (286319) 1000000))⟩,
    ⟨369, true, ((mkRat (12779) 125000))⟩,
    ⟨489, true, ((mkRat (168587) 1000000))⟩,
    ⟨16, false, ((mkRat (129513) 250000))⟩,
    ⟨35, true, ((mkRat (92131) 200000))⟩,
    ⟨37, true, ((mkRat (472319) 1000000))⟩,
    ⟨38, true, ((mkRat (712309) 1000000))⟩,
    ⟨47, true, ((mkRat (121297) 200000))⟩,
    ⟨78, true, ((mkRat (176881) 500000))⟩,
    ⟨89, true, ((mkRat (333013) 1000000))⟩,
    ⟨348, true, ((mkRat (354587) 1000000))⟩,
    ⟨368, true, ((mkRat (85003) 250000))⟩,
    ⟨27, true, ((mkRat (60849) 250000))⟩,
    ⟨18, true, ((mkRat (54433) 100000))⟩,
    ⟨36, true, ((mkRat (46037) 200000))⟩,
    ⟨135, true, ((mkRat (11291) 62500))⟩,
    ⟨159, true, ((mkRat (166051) 1000000))⟩,
    ⟨346, true, ((mkRat (237307) 1000000))⟩,
    ⟨139, true, ((mkRat (160751) 1000000))⟩,
    ⟨39, true, ((mkRat (896) 3125))⟩,
    ⟨369, true, ((mkRat (51203) 500000))⟩,
    ⟨134, true, ((mkRat (278321) 1000000))⟩,
    ⟨48, true, ((mkRat (8041) 20000))⟩,
    ⟨147, true, ((mkRat (62619) 500000))⟩,
    ⟨178, true, ((mkRat (65781) 500000))⟩,
    ⟨46, true, ((mkRat (101877) 500000))⟩,
    ⟨136, true, ((mkRat (95697) 500000))⟩,
    ⟨236, true, ((mkRat (14357) 100000))⟩,
    ⟨56, true, ((mkRat (68839) 500000))⟩,
    ⟨167, true, ((mkRat (32557) 100000))⟩,
    ⟨689, true, ((mkRat (36447) 250000))⟩,
    ⟨479, true, ((mkRat (83387) 500000))⟩,
    ⟨16, true, ((mkRat (161839) 500000))⟩,
    ⟨17, true, ((mkRat (92781) 125000))⟩,
    ⟨35, true, ((mkRat (460863) 1000000))⟩,
    ⟨37, true, ((mkRat (5909) 12500))⟩,
    ⟨38, true, ((mkRat (712733) 1000000))⟩,
    ⟨47, true, ((mkRat (606801) 1000000))⟩,
    ⟨89, true, ((mkRat (334021) 1000000))⟩,
    ⟨235, true, ((mkRat (32957) 100000))⟩,
    ⟨347, true, ((mkRat (176387) 500000))⟩,
    ⟨368, true, ((mkRat (170597) 500000))⟩,
    ⟨57, false, ((mkRat (675757) 1000000))⟩,
    ⟨346, true, ((mkRat (47723) 200000))⟩,
    ⟨35, false, ((mkRat (359487) 500000))⟩,
    ⟨457, true, ((mkRat (3826) 15625))⟩,
    ⟨458, true, ((mkRat (174511) 1000000))⟩,
    ⟨36, true, ((mkRat (23039) 100000))⟩,
    ⟨69, true, ((mkRat (5953) 62500))⟩,
    ⟨678, true, ((mkRat (168691) 1000000))⟩,
    ⟨169, true, ((mkRat (9257) 40000))⟩,
    ⟨467, true, ((mkRat (39043) 125000))⟩,
    ⟨468, true, ((mkRat (119213) 500000))⟩,
    ⟨146, true, ((mkRat (180137) 1000000))⟩,
    ⟨36, false, ((mkRat (228383) 500000))⟩,
    ⟨39, true, ((mkRat (71699) 250000))⟩,
    ⟨369, true, ((mkRat (1607) 15625))⟩,
    ⟨489, true, ((mkRat (168727) 1000000))⟩,
    ⟨16, false, ((mkRat (517593) 1000000))⟩,
    ⟨35, true, ((mkRat (115267) 250000))⟩,
    ⟨37, true, ((mkRat (118199) 250000))⟩,
    ⟨38, true, ((mkRat (713817) 1000000))⟩,
    ⟨47, true, ((mkRat (304549) 500000))⟩,
    ⟨78, true, ((mkRat (354691) 1000000))⟩,
    ⟨89, true, ((mkRat (83509) 250000))⟩,
    ⟨348, true, ((mkRat (354727) 1000000))⟩,
    ⟨368, true, ((mkRat (85409) 250000))⟩,
    ⟨27, true, ((mkRat (121917) 500000))⟩,
    ⟨18, true, ((mkRat (272469) 500000))⟩,
    ⟨36, true, ((mkRat (46083) 200000))⟩,
    ⟨135, true, ((mkRat (45267) 250000))⟩,
    ⟨159, true, ((mkRat (83139) 500000))⟩,
    ⟨346, true, ((mkRat (238679) 1000000))⟩,
    ⟨139, true, ((mkRat (16093) 100000))⟩,
    ⟨39, true, ((mkRat (71747) 250000))⟩,
    ⟨369, true, ((mkRat (51469) 500000))⟩,
    ⟨134, true, ((mkRat (278381) 1000000))⟩,
    ⟨48, true, ((mkRat (50267) 125000))⟩,
    ⟨147, true, ((mkRat (125607) 1000000))⟩,
    ⟨178, true, ((mkRat (16519) 125000))⟩,
    ⟨46, true, ((mkRat (101957) 500000))⟩,
    ⟨136, true, ((mkRat (192137) 1000000))⟩,
    ⟨236, true, ((mkRat (143981) 1000000))⟩,
    ⟨56, true, ((mkRat (68881) 500000))⟩,
    ⟨167, true, ((mkRat (13077) 40000))⟩,
    ⟨689, true, ((mkRat (73139) 500000))⟩,
    ⟨479, true, ((mkRat (41699) 250000))⟩,
    ⟨16, true, ((mkRat (161881) 500000))⟩,
    ⟨17, true, ((mkRat (743687) 1000000))⟩,
    ⟨35, true, ((mkRat (461177) 1000000))⟩,
    ⟨37, true, ((mkRat (118247) 250000))⟩,
    ⟨38, true, ((mkRat (89253) 125000))⟩,
    ⟨47, true, ((mkRat (304629) 500000))⟩,
    ⟨89, true, ((mkRat (167263) 500000))⟩,
    ⟨235, true, ((mkRat (329981) 1000000))⟩,
    ⟨347, true, ((mkRat (88199) 250000))⟩,
    ⟨368, true, ((mkRat (42777) 125000))⟩,
    ⟨57, false, ((mkRat (16883) 25000))⟩,
    ⟨346, true, ((mkRat (239369) 1000000))⟩,
    ⟨35, false, ((mkRat (718651) 1000000))⟩,
    ⟨457, true, ((mkRat (12303) 50000))⟩,
    ⟨458, true, ((mkRat (87337) 500000))⟩,
    ⟨36, true, ((mkRat (230517) 1000000))⟩,
    ⟨69, true, ((mkRat (11907) 125000))⟩,
    ⟨678, true, ((mkRat (3383) 20000))⟩,
    ⟨169, true, ((mkRat (231629) 1000000))⟩,
    ⟨467, true, ((mkRat (313521) 1000000))⟩,
    ⟨468, true, ((mkRat (7457) 31250))⟩,
    ⟨146, true, ((mkRat (180349) 1000000))⟩,
    ⟨36, false, ((mkRat (228277) 500000))⟩,
    ⟨39, true, ((mkRat (11481) 40000))⟩,
    ⟨369, true, ((mkRat (103163) 1000000))⟩,
    ⟨489, true, ((mkRat (16879) 100000))⟩,
    ⟨16, false, ((mkRat (517381) 1000000))⟩,
    ⟨35, true, ((mkRat (461279) 1000000))⟩,
    ⟨37, true, ((mkRat (18921) 40000))⟩,
    ⟨38, true, ((mkRat (714551) 1000000))⟩,
    ⟨47, true, ((mkRat (122087) 200000))⟩,
    ⟨78, true, ((mkRat (7103) 20000))⟩,
    ⟨89, true, ((mkRat (167267) 500000))⟩,
    ⟨348, true, ((mkRat (35479) 100000))⟩,
    ⟨368, true, ((mkRat (342441) 1000000))⟩,
    ⟨27, true, ((mkRat (122027) 500000))⟩,
    ⟨18, true, ((mkRat (272611) 500000))⟩,
    ⟨36, true, ((mkRat (230529) 1000000))⟩,
    ⟨135, true, ((mkRat (7251) 40000))⟩,
    ⟨159, true, ((mkRat (166383) 1000000))⟩,
    ⟨346, true, ((mkRat (239401) 1000000))⟩,
    ⟨139, true, ((mkRat (80507) 500000))⟩,
    ⟨39, true, ((mkRat (143559) 500000))⟩,
    ⟨369, true, ((mkRat (103209) 1000000))⟩,
    ⟨134, true, ((mkRat (278407) 1000000))⟩,
    ⟨48, true, ((mkRat (16087) 40000))⟩,
    ⟨147, true, ((mkRat (125797) 1000000))⟩,
    ⟨178, true, ((mkRat (66227) 500000))⟩,
    ⟨46, true, ((mkRat (101997) 500000))⟩,
    ⟨136, true, ((mkRat (4813) 25000))⟩,
    ⟨236, true, ((mkRat (144193) 1000000))⟩,
    ⟨56, true, ((mkRat (34451) 250000))⟩,
    ⟨167, true, ((mkRat (5119) 15625))⟩,
    ⟨689, true, ((mkRat (29303) 200000))⟩,
    ⟨479, true, ((mkRat (166807) 1000000))⟩,
    ⟨16, true, ((mkRat (80951) 250000))⟩,
    ⟨17, true, ((mkRat (37221) 50000))⟩,
    ⟨35, true, ((mkRat (461333) 1000000))⟩,
    ⟨37, true, ((mkRat (236559) 500000))⟩,
    ⟨38, true, ((mkRat (178663) 250000))⟩,
    ⟨47, true, ((mkRat (122103) 200000))⟩,
    ⟨89, true, ((mkRat (334771) 1000000))⟩,
    ⟨235, true, ((mkRat (330193) 1000000))⟩,
    ⟨347, true, ((mkRat (352807) 1000000))⟩,
    ⟨368, true, ((mkRat (85681) 250000))⟩,
    ⟨57, false, ((mkRat (675101) 1000000))⟩,
    ⟨346, true, ((mkRat (59939) 250000))⟩,
    ⟨35, false, ((mkRat (1437) 2000))⟩,
    ⟨457, true, ((mkRat (246669) 1000000))⟩,
    ⟨458, true, ((mkRat (699) 4000))⟩,
    ⟨36, true, ((mkRat (11529) 50000))⟩,
    ⟨69, true, ((mkRat (4763) 50000))⟩,
    ⟨678, true, ((mkRat (169373) 1000000))⟩,
    ⟨169, true, ((mkRat (57931) 250000))⟩,
    ⟨467, true, ((mkRat (7853) 25000))⟩,
    ⟨468, true, ((mkRat (238717) 1000000))⟩,
    ⟨146, true, ((mkRat (180453) 1000000))⟩,
    ⟨36, false, ((mkRat (91291) 200000))⟩,
    ⟨39, true, ((mkRat (8973) 31250))⟩,
    ⟨369, true, ((mkRat (51661) 500000))⟩,
    ⟨489, true, ((mkRat (168819) 1000000))⟩,
    ⟨16, false, ((mkRat (258641) 500000))⟩,
    ⟨35, true, ((mkRat (57673) 125000))⟩,
    ⟨37, true, ((mkRat (29571) 62500))⟩,
    ⟨38, true, ((mkRat (714907) 1000000))⟩,
    ⟨47, true, ((mkRat (305557) 500000))⟩,
    ⟨78, true, ((mkRat (355373) 1000000))⟩,
    ⟨89, true, ((mkRat (13391) 40000))⟩,
    ⟨348, true, ((mkRat (354819) 1000000))⟩,
    ⟨368, true, ((mkRat (342837) 1000000))⟩,
    ⟨27, true, ((mkRat (244163) 1000000))⟩,
    ⟨18, true, ((mkRat (545357) 1000000))⟩,
    ⟨36, true, ((mkRat (115293) 500000))⟩,
    ⟨135, true, ((mkRat (181379) 1000000))⟩,
    ⟨159, true, ((mkRat (5201) 31250))⟩,
    ⟨346, true, ((mkRat (59943) 250000))⟩,
    ⟨139, true, ((mkRat (161053) 1000000))⟩,
    ⟨39, true, ((mkRat (287181) 1000000))⟩,
    ⟨369, true, ((mkRat (20669) 200000))⟩,
    ⟨134, true, ((mkRat (13921) 50000))⟩,
    ⟨48, true, ((mkRat (402193) 1000000))⟩,
    ⟨147, true, ((mkRat (125893) 1000000))⟩,
    ⟨178, true, ((mkRat (26521) 200000))⟩,
    ⟨46, true, ((mkRat (3188) 15625))⟩,
    ⟨136, true, ((mkRat (192713) 1000000))⟩,
    ⟨236, true, ((mkRat (144299) 1000000))⟩,
    ⟨56, true, ((mkRat (5513) 40000))⟩,
    ⟨167, true, ((mkRat (81991) 250000))⟩,
    ⟨689, true, ((mkRat (36657) 250000))⟩,
    ⟨479, true, ((mkRat (166811) 1000000))⟩,
    ⟨189, true, ((mkRat (265531) 1000000))⟩,
    ⟨16, true, ((mkRat (12953) 40000))⟩,
    ⟨17, true, ((mkRat (744789) 1000000))⟩,
    ⟨35, true, ((mkRat (461411) 1000000))⟩,
    ⟨37, true, ((mkRat (473181) 1000000))⟩,
    ⟨38, true, ((mkRat (178739) 250000))⟩,
    ⟨47, true, ((mkRat (38197) 62500))⟩,
    ⟨89, true, ((mkRat (41861) 125000))⟩,
    ⟨138, true, ((mkRat (16237) 31250))⟩,
    ⟨235, true, ((mkRat (330299) 1000000))⟩,
    ⟨347, true, ((mkRat (352811) 1000000))⟩,
    ⟨368, true, ((mkRat (342973) 1000000))⟩,
    ⟨57, false, ((mkRat (674991) 1000000))⟩,
    ⟨346, true, ((mkRat (4799) 20000))⟩,
    ⟨35, false, ((mkRat (71843) 100000))⟩,
    ⟨457, true, ((mkRat (3859) 15625))⟩,
    ⟨458, true, ((mkRat (87393) 500000))⟩,
    ⟨36, true, ((mkRat (23061) 100000))⟩,
    ⟨69, true, ((mkRat (47631) 500000))⟩,
    ⟨678, true, ((mkRat (169481) 1000000))⟩,
    ⟨169, true, ((mkRat (231769) 1000000))⟩,
    ⟨467, true, ((mkRat (314421) 1000000))⟩,
    ⟨468, true, ((mkRat (238761) 1000000))⟩,
    ⟨146, true, ((mkRat (22563) 125000))⟩,
    ⟨36, false, ((mkRat (456409) 1000000))⟩,
    ⟨39, true, ((mkRat (28719) 100000))⟩,
    ⟨369, true, ((mkRat (517) 5000))⟩,
    ⟨489, true, ((mkRat (168833) 1000000))⟩,
    ⟨16, false, ((mkRat (103447) 200000))⟩,
    ⟨35, true, ((mkRat (92287) 200000))⟩,
    ⟨37, true, ((mkRat (47319) 100000))⟩,
    ⟨38, true, ((mkRat (357539) 500000))⟩,
    ⟨47, true, ((mkRat (611453) 1000000))⟩,
    ⟨78, true, ((mkRat (355481) 1000000))⟩,
    ⟨89, true, ((mkRat (33489) 100000))⟩,
    ⟨348, true, ((mkRat (354833) 1000000))⟩,
    ⟨368, true, ((mkRat (85757) 250000))⟩,
    ⟨27, true, ((mkRat (122109) 500000))⟩,
    ⟨18, true, ((mkRat (272711) 500000))⟩,
    ⟨36, true, ((mkRat (230613) 1000000))⟩,
    ⟨135, true, ((mkRat (18143) 100000))⟩,
    ⟨346, true, ((mkRat (119979) 500000))⟩,
    ⟨39, true, ((mkRat (71803) 250000))⟩,
    ⟨369, true, ((mkRat (103411) 1000000))⟩,
    ⟨134, true, ((mkRat (139213) 500000))⟩,
    ⟨48, true, ((mkRat (402201) 1000000))⟩,
    ⟨147, true, ((mkRat (125941) 1000000))⟩,
    ⟨178, true, ((mkRat (132681) 1000000))⟩,
    ⟨136, true, ((mkRat (19281) 100000))⟩,
    ⟨236, true, ((mkRat (4511) 31250))⟩,
    ⟨56, true, ((mkRat (27567) 200000))⟩,
    ⟨167, true, ((mkRat (328137) 1000000))⟩,
    ⟨179, true, ((mkRat (39333) 200000))⟩,
    ⟨689, true, ((mkRat (146683) 1000000))⟩,
    ⟨479, true, ((mkRat (166813) 1000000))⟩,
    ⟨16, true, ((mkRat (64767) 200000))⟩,
    ⟨37, true, ((mkRat (118303) 250000))⟩,
    ⟨38, true, ((mkRat (357551) 500000))⟩,
    ⟨123, true, ((mkRat (215081) 500000))⟩,
    ⟨347, true, ((mkRat (352813) 1000000))⟩,
    ⟨367, true, ((mkRat (289411) 1000000))⟩,
    ⟨368, true, ((mkRat (171547) 500000))⟩,
    ⟨346, true, ((mkRat (240047) 1000000))⟩,
    ⟨579, true, ((mkRat (33971) 250000))⟩,
    ⟨35, false, ((mkRat (718397) 1000000))⟩,
    ⟨135, true, ((mkRat (22681) 125000))⟩,
    ⟨458, true, ((mkRat (174803) 1000000))⟩,
    ⟨36, true, ((mkRat (369) 1600))⟩,
    ⟨468, true, ((mkRat (119391) 500000))⟩,
    ⟨369, true, ((mkRat (103439) 1000000))⟩,
    ⟨489, true, ((mkRat (168839) 1000000))⟩]
theorem bittt_node_rmppppmpmStage1Records_eq : bittt_node_rmppppmpmStage1Records = bittt_node_rmppppmpmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmppppmpmStage1Area0_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area1_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area2_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area3_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area4_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area5_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area6_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area7_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area8_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area9_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area10_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area11_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area12_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area13_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area14_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area15_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area16_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area17_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area18_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area19_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area20_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area21_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area22_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area23_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area24_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area25_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area26_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area27_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area28_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area29_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area30_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area31_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area32_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area33_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area34_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area35_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area36_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area37_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area38_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area39_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area40_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area41_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area42_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area43_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area44_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area45_checked :
    bittt_node_rmppppmpmStage1.area.checkSlice .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records (540,3) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Area_checked :
    bittt_node_rmppppmpmStage1.area.check .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmppppmpmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 3)] bittt_node_rmppppmpmStage1Records_eq (by decide +kernel) bittt_node_rmppppmpmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmpmStage1Area0_checked, bittt_node_rmppppmpmStage1Area1_checked, bittt_node_rmppppmpmStage1Area2_checked, bittt_node_rmppppmpmStage1Area3_checked, bittt_node_rmppppmpmStage1Area4_checked, bittt_node_rmppppmpmStage1Area5_checked, bittt_node_rmppppmpmStage1Area6_checked, bittt_node_rmppppmpmStage1Area7_checked, bittt_node_rmppppmpmStage1Area8_checked, bittt_node_rmppppmpmStage1Area9_checked, bittt_node_rmppppmpmStage1Area10_checked, bittt_node_rmppppmpmStage1Area11_checked, bittt_node_rmppppmpmStage1Area12_checked, bittt_node_rmppppmpmStage1Area13_checked, bittt_node_rmppppmpmStage1Area14_checked, bittt_node_rmppppmpmStage1Area15_checked, bittt_node_rmppppmpmStage1Area16_checked, bittt_node_rmppppmpmStage1Area17_checked, bittt_node_rmppppmpmStage1Area18_checked, bittt_node_rmppppmpmStage1Area19_checked, bittt_node_rmppppmpmStage1Area20_checked, bittt_node_rmppppmpmStage1Area21_checked, bittt_node_rmppppmpmStage1Area22_checked, bittt_node_rmppppmpmStage1Area23_checked, bittt_node_rmppppmpmStage1Area24_checked, bittt_node_rmppppmpmStage1Area25_checked, bittt_node_rmppppmpmStage1Area26_checked, bittt_node_rmppppmpmStage1Area27_checked, bittt_node_rmppppmpmStage1Area28_checked, bittt_node_rmppppmpmStage1Area29_checked, bittt_node_rmppppmpmStage1Area30_checked, bittt_node_rmppppmpmStage1Area31_checked, bittt_node_rmppppmpmStage1Area32_checked, bittt_node_rmppppmpmStage1Area33_checked, bittt_node_rmppppmpmStage1Area34_checked, bittt_node_rmppppmpmStage1Area35_checked, bittt_node_rmppppmpmStage1Area36_checked, bittt_node_rmppppmpmStage1Area37_checked, bittt_node_rmppppmpmStage1Area38_checked, bittt_node_rmppppmpmStage1Area39_checked, bittt_node_rmppppmpmStage1Area40_checked, bittt_node_rmppppmpmStage1Area41_checked, bittt_node_rmppppmpmStage1Area42_checked, bittt_node_rmppppmpmStage1Area43_checked, bittt_node_rmppppmpmStage1Area44_checked, bittt_node_rmppppmpmStage1Area45_checked]

theorem bittt_node_rmppppmpmStage1Factors0_checked :
    (listSlice bittt_node_rmppppmpmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Factors1_checked :
    (listSlice bittt_node_rmppppmpmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Factors2_checked :
    (listSlice bittt_node_rmppppmpmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Factors3_checked :
    (listSlice bittt_node_rmppppmpmStage1.coordinate.factors (24,5)).all (CoordinateFactor.check .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Factors_checked : bittt_node_rmppppmpmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmpmStage1Factors0_checked, bittt_node_rmppppmpmStage1Factors1_checked, bittt_node_rmppppmpmStage1Factors2_checked, bittt_node_rmppppmpmStage1Factors3_checked]

def bittt_node_rmppppmpmStage1CutData1 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmppppmpmStage1CutBox1 : Box := [((mkRat (102043) 125000), (mkRat (124207) 125000)), ((mkRat (93891) 250000), (mkRat (402927) 500000)), ((mkRat (23081) 200000), (mkRat (247627) 1000000)), ((mkRat (280781) 1000000), (mkRat (193671) 500000)), ((mkRat (93593) 1000000), (mkRat (20021) 100000)), ((mkRat (240863) 500000), (mkRat (378489) 500000)), ((mkRat (156581) 500000), (mkRat (641329) 1000000)), ((mkRat (133689) 500000), (mkRat (114467) 200000)), ((mkRat (163537) 200000), 1), ((mkRat (70947) 125000), (mkRat (421537) 500000)), ((mkRat (640927) 1000000), (mkRat (436121) 500000)), ((mkRat (197267) 250000), 1), ((mkRat (69843) 100000), (mkRat (106207) 125000)), ((mkRat (428467) 1000000), (mkRat (47423) 62500))]
theorem bittt_node_rmppppmpmStage1Cut1_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1CutData1 = some bittt_node_rmppppmpmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmppppmpmStage1CutData2 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmppppmpmStage1CutBox2 : Box := [((mkRat (102043) 125000), (mkRat (124207) 125000)), ((mkRat (93891) 250000), (mkRat (30213) 40000)), ((mkRat (23081) 200000), (mkRat (247627) 1000000)), ((mkRat (280781) 1000000), (mkRat (193671) 500000)), ((mkRat (93593) 1000000), (mkRat (20021) 100000)), ((mkRat (240863) 500000), (mkRat (378489) 500000)), ((mkRat (156581) 500000), (mkRat (641329) 1000000)), ((mkRat (133689) 500000), (mkRat (114467) 200000)), ((mkRat (163537) 200000), 1), ((mkRat (121191) 200000), (mkRat (3371) 4000)), ((mkRat (136381) 200000), (mkRat (174439) 200000)), ((mkRat (197267) 250000), 1), ((mkRat (69843) 100000), (mkRat (106207) 125000)), ((mkRat (428467) 1000000), (mkRat (47423) 62500))]
theorem bittt_node_rmppppmpmStage1Cut2_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1CutBox1 bittt_node_rmppppmpmStage1CutData2 = some bittt_node_rmppppmpmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmppppmpmStage1CutData3 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmppppmpmStage1CutBox3 : Box := [((mkRat (102043) 125000), (mkRat (9767) 10000)), ((mkRat (11743) 31250), (mkRat (30213) 40000)), ((mkRat (23081) 200000), (mkRat (247627) 1000000)), ((mkRat (280781) 1000000), (mkRat (193671) 500000)), ((mkRat (47609) 500000), (mkRat (20021) 100000)), ((mkRat (240863) 500000), (mkRat (14609) 20000)), ((mkRat (156581) 500000), (mkRat (6021) 10000)), ((mkRat (133689) 500000), (mkRat (114467) 200000)), ((mkRat (163537) 200000), 1), ((mkRat (121191) 200000), (mkRat (3371) 4000)), ((mkRat (136381) 200000), (mkRat (174439) 200000)), ((mkRat (197267) 250000), 1), ((mkRat (69843) 100000), (mkRat (106207) 125000)), ((mkRat (428467) 1000000), (mkRat (47423) 62500))]
theorem bittt_node_rmppppmpmStage1Cut3_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1CutBox2 bittt_node_rmppppmpmStage1CutData3 = some bittt_node_rmppppmpmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmppppmpmStage1CutData4 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmppppmpmStage1CutBox4 : Box := [((mkRat (816801) 1000000), (mkRat (9767) 10000)), ((mkRat (11743) 31250), (mkRat (30213) 40000)), ((mkRat (23081) 200000), (mkRat (247627) 1000000)), ((mkRat (280781) 1000000), (mkRat (193671) 500000)), ((mkRat (47609) 500000), (mkRat (20021) 100000)), ((mkRat (240863) 500000), (mkRat (14609) 20000)), ((mkRat (8289) 25000), (mkRat (6021) 10000)), ((mkRat (133689) 500000), (mkRat (114467) 200000)), ((mkRat (849171) 1000000), 1), ((mkRat (121191) 200000), (mkRat (3371) 4000)), ((mkRat (136381) 200000), (mkRat (174439) 200000)), ((mkRat (197267) 250000), 1), ((mkRat (69843) 100000), (mkRat (106207) 125000)), ((mkRat (3437) 8000), (mkRat (714517) 1000000))]
theorem bittt_node_rmppppmpmStage1Cut4_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1CutBox3 bittt_node_rmppppmpmStage1CutData4 = some bittt_node_rmppppmpmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmppppmpmStage1CutData5 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmppppmpmStage1CutBox5 : Box := [((mkRat (816801) 1000000), (mkRat (9767) 10000)), ((mkRat (11743) 31250), (mkRat (30213) 40000)), ((mkRat (23081) 200000), (mkRat (247627) 1000000)), ((mkRat (280781) 1000000), (mkRat (193671) 500000)), ((mkRat (47609) 500000), (mkRat (20021) 100000)), ((mkRat (240863) 500000), (mkRat (14609) 20000)), ((mkRat (8289) 25000), (mkRat (6021) 10000)), ((mkRat (33611) 125000), (mkRat (133719) 250000)), ((mkRat (849171) 1000000), 1), ((mkRat (121191) 200000), (mkRat (3371) 4000)), ((mkRat (136381) 200000), (mkRat (174439) 200000)), ((mkRat (197267) 250000), 1), ((mkRat (142111) 200000), (mkRat (84947) 100000)), ((mkRat (3437) 8000), (mkRat (337049) 500000))]
theorem bittt_node_rmppppmpmStage1Cut5_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1CutBox4 bittt_node_rmppppmpmStage1CutData5 = some bittt_node_rmppppmpmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmppppmpmStage1CutData6 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmppppmpmStage1CutBox6 : Box := [((mkRat (816801) 1000000), (mkRat (9767) 10000)), ((mkRat (11743) 31250), (mkRat (30213) 40000)), ((mkRat (23081) 200000), (mkRat (247627) 1000000)), ((mkRat (280781) 1000000), (mkRat (193671) 500000)), ((mkRat (47609) 500000), (mkRat (94967) 500000)), ((mkRat (242961) 500000), (mkRat (90729) 125000)), ((mkRat (8289) 25000), (mkRat (146589) 250000)), ((mkRat (29391) 100000), (mkRat (133719) 250000)), ((mkRat (849171) 1000000), 1), ((mkRat (121191) 200000), (mkRat (3371) 4000)), ((mkRat (136381) 200000), (mkRat (174439) 200000)), ((mkRat (197267) 250000), 1), ((mkRat (142111) 200000), (mkRat (84947) 100000)), ((mkRat (3437) 8000), (mkRat (337049) 500000))]
theorem bittt_node_rmppppmpmStage1Cut6_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1CutBox5 bittt_node_rmppppmpmStage1CutData6 = some bittt_node_rmppppmpmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmppppmpmStage1CutData7 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmppppmpmStage1CutBox7 : Box := [((mkRat (816801) 1000000), (mkRat (9767) 10000)), ((mkRat (75487) 200000), (mkRat (30213) 40000)), ((mkRat (23081) 200000), (mkRat (154) 625)), ((mkRat (280781) 1000000), (mkRat (193643) 500000)), ((mkRat (47609) 500000), (mkRat (94967) 500000)), ((mkRat (242961) 500000), (mkRat (90729) 125000)), ((mkRat (8289) 25000), (mkRat (146589) 250000)), ((mkRat (29391) 100000), (mkRat (133719) 250000)), ((mkRat (849171) 1000000), 1), ((mkRat (121191) 200000), (mkRat (3371) 4000)), ((mkRat (136381) 200000), (mkRat (174439) 200000)), ((mkRat (197267) 250000), 1), ((mkRat (142111) 200000), (mkRat (84947) 100000)), ((mkRat (3437) 8000), (mkRat (165849) 250000))]
theorem bittt_node_rmppppmpmStage1Cut7_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1CutBox6 bittt_node_rmppppmpmStage1CutData7 = some bittt_node_rmppppmpmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmppppmpmStage1CutData8 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmppppmpmStage1CutBox8 : Box := [((mkRat (816801) 1000000), (mkRat (9767) 10000)), ((mkRat (75487) 200000), (mkRat (5987) 8000)), ((mkRat (197) 1600), (mkRat (154) 625)), ((mkRat (57131) 200000), (mkRat (193643) 500000)), ((mkRat (47609) 500000), (mkRat (94967) 500000)), ((mkRat (242961) 500000), (mkRat (90729) 125000)), ((mkRat (8289) 25000), (mkRat (146589) 250000)), ((mkRat (29391) 100000), (mkRat (133719) 250000)), ((mkRat (849171) 1000000), 1), ((mkRat (121191) 200000), (mkRat (3371) 4000)), ((mkRat (136381) 200000), (mkRat (870767) 1000000)), ((mkRat (799061) 1000000), 1), ((mkRat (142111) 200000), (mkRat (84947) 100000)), ((mkRat (3437) 8000), (mkRat (165849) 250000))]
theorem bittt_node_rmppppmpmStage1Cut8_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1CutBox7 bittt_node_rmppppmpmStage1CutData8 = some bittt_node_rmppppmpmStage1CutBox8 := by
  decide +kernel

def bittt_node_rmppppmpmStage1CutData9 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmppppmpmStage1CutBox9 : Box := [((mkRat (816801) 1000000), (mkRat (193721) 200000)), ((mkRat (75487) 200000), (mkRat (5987) 8000)), ((mkRat (197) 1600), (mkRat (154) 625)), ((mkRat (57131) 200000), (mkRat (193643) 500000)), ((mkRat (48007) 500000), (mkRat (94967) 500000)), ((mkRat (242961) 500000), (mkRat (90729) 125000)), ((mkRat (8289) 25000), (mkRat (146589) 250000)), ((mkRat (29391) 100000), (mkRat (133719) 250000)), ((mkRat (849171) 1000000), 1), ((mkRat (308511) 500000), (mkRat (841057) 1000000)), ((mkRat (690311) 1000000), (mkRat (870767) 1000000)), ((mkRat (799061) 1000000), 1), ((mkRat (142111) 200000), (mkRat (84947) 100000)), ((mkRat (3437) 8000), (mkRat (165849) 250000))]
theorem bittt_node_rmppppmpmStage1Cut9_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1CutBox8 bittt_node_rmppppmpmStage1CutData9 = some bittt_node_rmppppmpmStage1CutBox9 := by
  decide +kernel

def bittt_node_rmppppmpmStage1CutData10 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmppppmpmStage1CutBox10 : Box := [((mkRat (816801) 1000000), (mkRat (193721) 200000)), ((mkRat (77069) 200000), (mkRat (5987) 8000)), ((mkRat (197) 1600), (mkRat (154) 625)), ((mkRat (57131) 200000), (mkRat (193643) 500000)), ((mkRat (48007) 500000), (mkRat (94967) 500000)), ((mkRat (242961) 500000), (mkRat (720067) 1000000)), ((mkRat (334331) 1000000), (mkRat (146589) 250000)), ((mkRat (29391) 100000), (mkRat (133719) 250000)), ((mkRat (429501) 500000), 1), ((mkRat (308511) 500000), (mkRat (841057) 1000000)), ((mkRat (690311) 1000000), (mkRat (870767) 1000000)), ((mkRat (799061) 1000000), 1), ((mkRat (142111) 200000), (mkRat (84947) 100000)), ((mkRat (438093) 1000000), (mkRat (165849) 250000))]
theorem bittt_node_rmppppmpmStage1Cut10_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1CutBox9 bittt_node_rmppppmpmStage1CutData10 = some bittt_node_rmppppmpmStage1CutBox10 := by
  decide +kernel

def bittt_node_rmppppmpmStage1CutData11 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmppppmpmStage1CutBox11 : Box := [((mkRat (816979) 1000000), (mkRat (193721) 200000)), ((mkRat (77069) 200000), (mkRat (5987) 8000)), ((mkRat (197) 1600), (mkRat (154) 625)), ((mkRat (57131) 200000), (mkRat (193643) 500000)), ((mkRat (48007) 500000), (mkRat (11617) 62500)), ((mkRat (242961) 500000), (mkRat (720067) 1000000)), ((mkRat (334331) 1000000), (mkRat (146589) 250000)), ((mkRat (29391) 100000), (mkRat (520829) 1000000)), ((mkRat (429501) 500000), 1), ((mkRat (308511) 500000), (mkRat (841057) 1000000)), ((mkRat (690311) 1000000), (mkRat (870767) 1000000)), ((mkRat (799061) 1000000), 1), ((mkRat (358247) 500000), (mkRat (423761) 500000)), ((mkRat (438093) 1000000), (mkRat (165849) 250000))]
theorem bittt_node_rmppppmpmStage1Cut11_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1CutBox10 bittt_node_rmppppmpmStage1CutData11 = some bittt_node_rmppppmpmStage1CutBox11 := by
  decide +kernel

def bittt_node_rmppppmpmStage1CutData12 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmppppmpmStage1CutBox12 : Box := [((mkRat (816979) 1000000), (mkRat (193721) 200000)), ((mkRat (77069) 200000), (mkRat (5987) 8000)), ((mkRat (197) 1600), (mkRat (154) 625)), ((mkRat (57131) 200000), (mkRat (193643) 500000)), ((mkRat (48007) 500000), (mkRat (11617) 62500)), ((mkRat (488047) 1000000), (mkRat (89727) 125000)), ((mkRat (334331) 1000000), (mkRat (582769) 1000000)), ((mkRat (299289) 1000000), (mkRat (520829) 1000000)), ((mkRat (429501) 500000), 1), ((mkRat (308511) 500000), (mkRat (841057) 1000000)), ((mkRat (690311) 1000000), (mkRat (870767) 1000000)), ((mkRat (799061) 1000000), 1), ((mkRat (358247) 500000), (mkRat (423761) 500000)), ((mkRat (438093) 1000000), (mkRat (656797) 1000000))]
theorem bittt_node_rmppppmpmStage1Cut12_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1CutBox11 bittt_node_rmppppmpmStage1CutData12 = some bittt_node_rmppppmpmStage1CutBox12 := by
  decide +kernel

def bittt_node_rmppppmpmStage1CutData13 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmppppmpmStage1CutBox13 : Box := [((mkRat (816979) 1000000), (mkRat (193721) 200000)), ((mkRat (385479) 1000000), (mkRat (5987) 8000)), ((mkRat (124269) 1000000), (mkRat (120629) 500000)), ((mkRat (57131) 200000), (mkRat (95473) 250000)), ((mkRat (48007) 500000), (mkRat (11617) 62500)), ((mkRat (488047) 1000000), (mkRat (89727) 125000)), ((mkRat (334331) 1000000), (mkRat (582769) 1000000)), ((mkRat (299289) 1000000), (mkRat (520829) 1000000)), ((mkRat (429501) 500000), 1), ((mkRat (308511) 500000), (mkRat (841057) 1000000)), ((mkRat (690311) 1000000), (mkRat (870767) 1000000)), ((mkRat (400443) 500000), 1), ((mkRat (358247) 500000), (mkRat (423761) 500000)), ((mkRat (438093) 1000000), (mkRat (656797) 1000000))]
theorem bittt_node_rmppppmpmStage1Cut13_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1CutBox12 bittt_node_rmppppmpmStage1CutData13 = some bittt_node_rmppppmpmStage1CutBox13 := by
  decide +kernel

def bittt_node_rmppppmpmStage1CutData14 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmppppmpmStage1CutBox14 : Box := [((mkRat (816979) 1000000), (mkRat (193721) 200000)), ((mkRat (385479) 1000000), (mkRat (185071) 250000)), ((mkRat (124269) 1000000), (mkRat (120629) 500000)), ((mkRat (288043) 1000000), (mkRat (95473) 250000)), ((mkRat (48007) 500000), (mkRat (11617) 62500)), ((mkRat (488047) 1000000), (mkRat (89727) 125000)), ((mkRat (334331) 1000000), (mkRat (582769) 1000000)), ((mkRat (299289) 1000000), (mkRat (520829) 1000000)), ((mkRat (429501) 500000), 1), ((mkRat (309911) 500000), (mkRat (841057) 1000000)), ((mkRat (693227) 1000000), (mkRat (174051) 200000)), ((mkRat (400443) 500000), 1), ((mkRat (358247) 500000), (mkRat (423761) 500000)), ((mkRat (438093) 1000000), (mkRat (656797) 1000000))]
theorem bittt_node_rmppppmpmStage1Cut14_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1CutBox13 bittt_node_rmppppmpmStage1CutData14 = some bittt_node_rmppppmpmStage1CutBox14 := by
  decide +kernel

def bittt_node_rmppppmpmStage1CutData15 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmppppmpmStage1CutBox15 : Box := [((mkRat (816979) 1000000), (mkRat (120659) 125000)), ((mkRat (389751) 1000000), (mkRat (185071) 250000)), ((mkRat (124269) 1000000), (mkRat (120629) 500000)), ((mkRat (288043) 1000000), (mkRat (95473) 250000)), ((mkRat (19269) 200000), (mkRat (11617) 62500)), ((mkRat (488047) 1000000), (mkRat (714019) 1000000)), ((mkRat (334331) 1000000), (mkRat (582769) 1000000)), ((mkRat (299289) 1000000), (mkRat (520829) 1000000)), ((mkRat (429501) 500000), 1), ((mkRat (309911) 500000), (mkRat (168053) 200000)), ((mkRat (693227) 1000000), (mkRat (174051) 200000)), ((mkRat (400443) 500000), 1), ((mkRat (358247) 500000), (mkRat (423761) 500000)), ((mkRat (438093) 1000000), (mkRat (656797) 1000000))]
theorem bittt_node_rmppppmpmStage1Cut15_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1CutBox14 bittt_node_rmppppmpmStage1CutData15 = some bittt_node_rmppppmpmStage1CutBox15 := by
  decide +kernel

def bittt_node_rmppppmpmStage1CutData16 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 75).take 5
def bittt_node_rmppppmpmStage1CutBox16 : Box := [((mkRat (818857) 1000000), (mkRat (120659) 125000)), ((mkRat (389751) 1000000), (mkRat (185071) 250000)), ((mkRat (124269) 1000000), (mkRat (120629) 500000)), ((mkRat (288043) 1000000), (mkRat (95473) 250000)), ((mkRat (19269) 200000), (mkRat (11617) 62500)), ((mkRat (488047) 1000000), (mkRat (714019) 1000000)), ((mkRat (67097) 200000), (mkRat (582769) 1000000)), ((mkRat (299289) 1000000), (mkRat (520829) 1000000)), ((mkRat (216337) 250000), 1), ((mkRat (309911) 500000), (mkRat (168053) 200000)), ((mkRat (693227) 1000000), (mkRat (174051) 200000)), ((mkRat (400443) 500000), 1), ((mkRat (89871) 125000), (mkRat (423761) 500000)), ((mkRat (442447) 1000000), (mkRat (656797) 1000000))]
theorem bittt_node_rmppppmpmStage1Cut16_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1CutBox15 bittt_node_rmppppmpmStage1CutData16 = some bittt_node_rmppppmpmStage1CutBox16 := by
  decide +kernel

def bittt_node_rmppppmpmStage1CutData17 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 80).take 5
def bittt_node_rmppppmpmStage1CutBox17 : Box := [((mkRat (818857) 1000000), (mkRat (120659) 125000)), ((mkRat (389751) 1000000), (mkRat (185071) 250000)), ((mkRat (124269) 1000000), (mkRat (120629) 500000)), ((mkRat (288043) 1000000), (mkRat (95473) 250000)), ((mkRat (19269) 200000), (mkRat (179679) 1000000)), ((mkRat (495807) 1000000), (mkRat (714019) 1000000)), ((mkRat (67097) 200000), (mkRat (582769) 1000000)), ((mkRat (15047) 50000), (mkRat (512907) 1000000)), ((mkRat (216337) 250000), 1), ((mkRat (309911) 500000), (mkRat (168053) 200000)), ((mkRat (693227) 1000000), (mkRat (174051) 200000)), ((mkRat (400443) 500000), 1), ((mkRat (89871) 125000), (mkRat (846663) 1000000)), ((mkRat (442447) 1000000), (mkRat (656797) 1000000))]
theorem bittt_node_rmppppmpmStage1Cut17_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1CutBox16 bittt_node_rmppppmpmStage1CutData17 = some bittt_node_rmppppmpmStage1CutBox17 := by
  decide +kernel

def bittt_node_rmppppmpmStage1CutData18 : List Cut := (bittt_node_rmppppmpmStage1.coordinate.updates.drop 85).take 4
def bittt_node_rmppppmpmStage1CutBox18 : Box := [((mkRat (818857) 1000000), (mkRat (120659) 125000)), ((mkRat (389751) 1000000), (mkRat (185071) 250000)), ((mkRat (124269) 1000000), (mkRat (238713) 1000000)), ((mkRat (288043) 1000000), (mkRat (95271) 250000)), ((mkRat (19269) 200000), (mkRat (179679) 1000000)), ((mkRat (495807) 1000000), (mkRat (714019) 1000000)), ((mkRat (67097) 200000), (mkRat (116409) 200000)), ((mkRat (15047) 50000), (mkRat (512907) 1000000)), ((mkRat (216337) 250000), 1), ((mkRat (309911) 500000), (mkRat (168053) 200000)), ((mkRat (693227) 1000000), (mkRat (174051) 200000)), ((mkRat (400443) 500000), 1), ((mkRat (89871) 125000), (mkRat (846663) 1000000)), ((mkRat (442447) 1000000), (mkRat (130641) 200000))]
theorem bittt_node_rmppppmpmStage1Cut18_checked : fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1CutBox17 bittt_node_rmppppmpmStage1CutData18 = some bittt_node_rmppppmpmStage1CutBox18 := by
  decide +kernel

theorem bittt_node_rmppppmpmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1.coordinate.updates = some bittt_node_rmppppmpmStage1.coordinate.final := by
  let chunks := bittt_node_rmppppmpmStage1CutData1 ++ (bittt_node_rmppppmpmStage1CutData2 ++ (bittt_node_rmppppmpmStage1CutData3 ++ (bittt_node_rmppppmpmStage1CutData4 ++ (bittt_node_rmppppmpmStage1CutData5 ++ (bittt_node_rmppppmpmStage1CutData6 ++ (bittt_node_rmppppmpmStage1CutData7 ++ (bittt_node_rmppppmpmStage1CutData8 ++ (bittt_node_rmppppmpmStage1CutData9 ++ (bittt_node_rmppppmpmStage1CutData10 ++ (bittt_node_rmppppmpmStage1CutData11 ++ (bittt_node_rmppppmpmStage1CutData12 ++ (bittt_node_rmppppmpmStage1CutData13 ++ (bittt_node_rmppppmpmStage1CutData14 ++ (bittt_node_rmppppmpmStage1CutData15 ++ (bittt_node_rmppppmpmStage1CutData16 ++ (bittt_node_rmppppmpmStage1CutData17 ++ (bittt_node_rmppppmpmStage1CutData18)))))))))))))))))
  have hUpdates : chunks = bittt_node_rmppppmpmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmppppmpmStage1CutBox18 = bittt_node_rmppppmpmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1Input updates = some bittt_node_rmppppmpmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmppppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppmpmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmppppmpmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmppppmpmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmppppmpmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmppppmpmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmppppmpmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmppppmpmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmppppmpmStage1Cut7_checked (fastRefineBox_compose bittt_node_rmppppmpmStage1Cut8_checked (fastRefineBox_compose bittt_node_rmppppmpmStage1Cut9_checked (fastRefineBox_compose bittt_node_rmppppmpmStage1Cut10_checked (fastRefineBox_compose bittt_node_rmppppmpmStage1Cut11_checked (fastRefineBox_compose bittt_node_rmppppmpmStage1Cut12_checked (fastRefineBox_compose bittt_node_rmppppmpmStage1Cut13_checked (fastRefineBox_compose bittt_node_rmppppmpmStage1Cut14_checked (fastRefineBox_compose bittt_node_rmppppmpmStage1Cut15_checked (fastRefineBox_compose bittt_node_rmppppmpmStage1Cut16_checked (fastRefineBox_compose bittt_node_rmppppmpmStage1Cut17_checked (bittt_node_rmppppmpmStage1Cut18_checked)))))))))))))))))))

theorem bittt_node_rmppppmpmStage1Coordinate_checked :
    bittt_node_rmppppmpmStage1.coordinate.check .bittt bittt_node_rmppppmpmStage1Input bittt_node_rmppppmpmStage1Facts6 bittt_node_rmppppmpmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmppppmpmStage1Factors_checked bittt_node_rmppppmpmStage1Cuts_checked

theorem bittt_node_rmppppmpmStage1_checked : bittt_node_rmppppmpmStage1.check .bittt bittt_node_rmppppmpmStage1Input (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmppppmpmStage1Signs_checked bittt_node_rmppppmpmStage1Area_checked (bittt_node_rmppppmpmStage1Records_eq ▸ bittt_node_rmppppmpmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
