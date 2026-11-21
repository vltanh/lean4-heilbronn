module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmmpmmmp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (1835739) 1133750000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨2, 0, 4, 6, 7⟩ ((2, 6, 7), false),
    .plucker ⟨2, 0, 4, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 1, 4, 6, 9⟩ ((5, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 2, 7) true, ((mkRat (68419268923) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (652932303) 1000000000)))], #[⟨.relation (.fan (0, 4, 7) 5), [35, 24, 10], ⟨areaIndex (0, 4, 5), false, ((mkRat (97093) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [2, 10, 3, 6, 35], ⟨areaIndex (0, 2, 5), true, ((mkRat (21339) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 10, 5, 6, 35], ⟨areaIndex (0, 3, 5), true, ((mkRat (53953) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 5⟩), [11, 38, 12, 2, 28], ⟨areaIndex (2, 4, 5), true, ((mkRat (94309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 4, 19, 1, 34], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [41, 6, 40, 4, 32], ⟨areaIndex (3, 4, 5), true, ((mkRat (114123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [40, 7, 23, 2, 37], ⟨areaIndex (2, 4, 6), true, ((mkRat (5899) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [42, 7, 23, 4, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (22801) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [11, 39, 14, 1, 12, 4, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (16749) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [43, 32, 7], ⟨areaIndex (0, 2, 6), false, ((mkRat (101577) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [19, 4, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [2], ⟨areaIndex (0, 1, 3), true, ((mkRat (347) 500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [46, 18, 9, 38, 4, 41, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (99107) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [33, 49, 6, 39, 33], ⟨areaIndex (0, 4, 5), false, ((mkRat (685231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, true⟩, [33, 49, 6, 39, 8, 19], ⟨areaIndex (4, 5, 7), true, ((mkRat (679) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [50, 23, 9, 7, 2, 45], ⟨areaIndex (2, 4, 6), true, ((mkRat (899) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [35, 51, 10, 6, 4, 47], ⟨areaIndex (0, 3, 5), true, ((mkRat (62837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [35, 51, 10, 6, 35], ⟨areaIndex (0, 4, 5), false, ((mkRat (40779) 62500))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 2, 3, 7, 4), true, ((mkRat (38) 125), (mkRat (38) 125), (mkRat (66) 125)), ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 4) true [5, 6]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (0, 2, 7) true .box), ((mkRat (11027) 12500))⟩, ⟨.seed (.cost (0, 4, 7) false [5, 6]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (5485672303) 6250000000))⟩⟩) ⟨areaIndex (0, 2, 4), areaIndex (0, 4, 7), areaIndex (0, 2, 7), (mkRat (20164) 15625)⟩, [2, 35], ⟨areaIndex (0, 2, 7), true, ((mkRat (176257) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [52, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (2387) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [53, 0, 6, 48, 33], ⟨areaIndex (0, 1, 5), true, ((mkRat (3236) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [2, 10, 55, 6, 35], ⟨areaIndex (0, 2, 5), true, ((mkRat (59059) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [45, 7, 23, 2, 54], ⟨areaIndex (2, 4, 6), true, ((mkRat (118019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [49, 7, 23, 4, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (73853) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [56, 10, 14, 55, 12, 8, 31], ⟨areaIndex (2, 4, 5), true, ((mkRat (70733) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 58, 57], ⟨areaIndex (0, 1, 2), true, ((mkRat (209111) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [59, 32, 7], ⟨areaIndex (0, 2, 6), false, ((mkRat (788981) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [18, 58, 9], ⟨areaIndex (0, 2, 6), true, ((mkRat (152059) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [63, 18, 9, 58, 4, 41, 60], ⟨areaIndex (3, 4, 5), true, ((mkRat (213007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, true⟩, [33, 65, 6, 53, 8, 19], ⟨areaIndex (4, 5, 7), true, ((mkRat (56909) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [54, 23, 9, 7, 2, 61], ⟨areaIndex (2, 4, 6), true, ((mkRat (29771) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [35, 66, 10, 6, 35], ⟨areaIndex (0, 4, 5), false, ((mkRat (160527) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [67, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (76271) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [61, 7, 23, 2, 68], ⟨areaIndex (2, 4, 6), true, ((mkRat (24201) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [65, 7, 23, 4, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (152231) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [69, 53, 14, 1, 12, 4, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (142227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [70, 32, 7], ⟨areaIndex (0, 2, 6), false, ((mkRat (157199) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [73, 18, 9, 58, 4, 41, 71], ⟨areaIndex (3, 4, 5), true, ((mkRat (214019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, true⟩, [33, 74, 6, 53, 8, 19], ⟨areaIndex (4, 5, 7), true, ((mkRat (45669) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [68, 23, 9, 7, 2, 72], ⟨areaIndex (2, 4, 6), true, ((mkRat (24223) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [35, 75, 10, 6, 35], ⟨areaIndex (0, 4, 5), false, ((mkRat (641399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 4, false⟩, [35, 75, 10, 6, 30, 36], ⟨areaIndex (1, 4, 5), false, ((mkRat (132611) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [78, 23, 16, 15, 48, 4, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (175107) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [76, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (61423) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [79, 0, 7, 48, 33], ⟨areaIndex (0, 1, 6), true, ((mkRat (97959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [72, 7, 23, 2, 77], ⟨areaIndex (2, 4, 6), true, ((mkRat (121249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [74, 7, 23, 4, 77], ⟨areaIndex (3, 4, 6), true, ((mkRat (76273) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [80, 53, 14, 1, 12, 4, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (71241) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [82, 32, 7], ⟨areaIndex (0, 2, 6), false, ((mkRat (785751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [85, 18, 9, 58, 4, 41, 83], ⟨areaIndex (3, 4, 5), true, ((mkRat (107047) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, true⟩, [33, 86, 6, 53, 8, 19], ⟨areaIndex (4, 5, 7), true, ((mkRat (228397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [77, 23, 9, 7, 2, 84], ⟨areaIndex (2, 4, 6), true, ((mkRat (60643) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [35, 87, 10, 6, 35], ⟨areaIndex (0, 4, 5), false, ((mkRat (641347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 4, false⟩, [35, 87, 10, 6, 30, 36], ⟨areaIndex (1, 4, 5), false, ((mkRat (53043) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [90, 23, 16, 15, 48, 4, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (17511) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [88, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (153643) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [84, 7, 23, 2, 89], ⟨areaIndex (2, 4, 6), true, ((mkRat (7581) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [86, 7, 23, 4, 89], ⟨areaIndex (3, 4, 6), true, ((mkRat (152569) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [92, 53, 14, 1, 12, 4, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (17813) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [93, 32, 7], ⟨areaIndex (0, 2, 6), false, ((mkRat (98213) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [96, 18, 9, 58, 4, 41, 94], ⟨areaIndex (3, 4, 5), true, ((mkRat (107051) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, true⟩, [33, 97, 6, 53, 8, 19], ⟨areaIndex (4, 5, 7), true, ((mkRat (228403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [89, 23, 9, 7, 2, 95], ⟨areaIndex (2, 4, 6), true, ((mkRat (121299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [35, 98, 10, 6, 35], ⟨areaIndex (0, 4, 5), false, ((mkRat (641341) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [99, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (307299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [95, 7, 23, 2, 100], ⟨areaIndex (2, 4, 6), true, ((mkRat (1213) 10000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [101, 53, 14, 1, 12, 4, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (28501) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 4) true, [((mkRat (-347) 500), []), (1, [1])]⟩,
    ⟨.endpoint 62 (0, 1, 2) false, [((mkRat (-209111) 500000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 48 (0, 1, 3) false, [((mkRat (-347) 500), []), (1, [0])]⟩,
    ⟨.endpoint 8 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 57 (0, 1, 5) false, [((mkRat (-3236) 15625), []), (1, [0, 4])]⟩,
    ⟨.endpoint 12 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 58 (0, 2, 5) true, [((mkRat (-59059) 500000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 14 (1, 4, 5) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 64 (0, 2, 6) true, [((mkRat (-152059) 500000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 81 (0, 1, 6) false, [((mkRat (-97959) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 53 (0, 3, 5) true, [((mkRat (-62837) 500000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 6 (0, 4, 5) false, [((mkRat (-279) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 7 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 10 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 91 (0, 3, 6) true, [((mkRat (-17511) 50000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 103 (2, 4, 5) true, [((mkRat (-28501) 200000), []), (1, [1]), (-1, [1, 5]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 102 (2, 4, 6) true, [((mkRat (-1213) 10000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 27 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 21 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 26 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 19 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 20 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 25 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 22 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩],
    [⟨0, 1, true, ((mkRat (347) 500))⟩,
    ⟨1, 0, true, ((mkRat (209111) 500000))⟩,
    ⟨2, 0, true, ((mkRat (347) 500))⟩,
    ⟨3, 8, true, ((mkRat (91407) 125000))⟩,
    ⟨4, 4, true, ((mkRat (3236) 15625))⟩,
    ⟨5, 5, false, ((mkRat (87487) 125000))⟩,
    ⟨6, 5, true, ((mkRat (59059) 500000))⟩,
    ⟨7, 5, false, ((mkRat (30583) 50000))⟩,
    ⟨8, 7, true, ((mkRat (152059) 500000))⟩,
    ⟨9, 6, true, ((mkRat (97959) 1000000))⟩,
    ⟨10, 5, true, ((mkRat (72467) 500000))⟩,
    ⟨11, 4, true, ((mkRat (146239) 500000))⟩,
    ⟨12, 6, true, ((mkRat (60641) 500000))⟩,
    ⟨13, 5, true, ((mkRat (26271) 125000))⟩,
    ⟨14, 7, true, ((mkRat (361499) 1000000))⟩,
    ⟨15, 4, false, ((mkRat (11436) 15625))⟩,
    ⟨16, 6, false, ((mkRat (165669) 250000))⟩,
    ⟨17, 12, true, ((mkRat (104069) 250000))⟩,
    ⟨5, 4, false, ((mkRat (10888) 15625))⟩,
    ⟨7, 3, true, ((mkRat (67967) 500000))⟩,
    ⟨7, 5, false, ((mkRat (265283) 500000))⟩,
    ⟨18, 13, false, ((mkRat (218843) 250000))⟩,
    ⟨19, 13, true, ((mkRat (81083) 250000))⟩,
    ⟨20, 13, false, ((mkRat (854137) 1000000))⟩,
    ⟨11, 4, true, ((mkRat (19223) 62500))⟩,
    ⟨12, 6, true, ((mkRat (7107) 50000))⟩,
    ⟨13, 5, true, ((mkRat (216213) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (363439) 1000000))⟩,
    ⟨16, 6, false, ((mkRat (661517) 1000000))⟩,
    ⟨21, 2, false, ((mkRat (372729) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (458261) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (628707) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (93557) 125000))⟩,
    ⟨23, 9, true, ((mkRat (103973) 250000))⟩,
    ⟨24, 10, true, ((mkRat (443541) 1000000))⟩,
    ⟨25, 9, false, ((mkRat (218843) 250000))⟩,
    ⟨5, 4, false, ((mkRat (690787) 1000000))⟩,
    ⟨7, 3, true, ((mkRat (5661) 40000))⟩,
    ⟨7, 5, false, ((mkRat (52597) 100000))⟩,
    ⟨26, 12, false, ((mkRat (881131) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (326919) 1000000))⟩,
    ⟨20, 13, false, ((mkRat (845687) 1000000))⟩,
    ⟨11, 4, true, ((mkRat (309599) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (28887) 200000))⟩,
    ⟨13, 5, true, ((mkRat (221759) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (90913) 250000))⟩,
    ⟨16, 6, false, ((mkRat (66139) 100000))⟩,
    ⟨21, 2, false, ((mkRat (92161) 250000))⟩,
    ⟨17, 12, true, ((mkRat (93977) 200000))⟩,
    ⟨22, 11, true, ((mkRat (79141) 125000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (92161) 250000)), ((mkRat (5661) 40000), (mkRat (91249) 226750)), ((mkRat (309599) 1000000), (mkRat (690787) 1000000)), ((mkRat (221759) 1000000), (mkRat (52597) 100000)), ((mkRat (28887) 200000), (mkRat (66139) 100000)), ((mkRat (90913) 250000), (mkRat (907) 1000)), ((mkRat (93557) 125000), 1), ((mkRat (103973) 250000), (mkRat (218843) 250000)), ((mkRat (443541) 1000000), (mkRat (441077) 500000)), ((mkRat (79141) 125000), 1), ((mkRat (93977) 200000), (mkRat (881131) 1000000)), ((mkRat (326919) 1000000), (mkRat (845687) 1000000))]⟩⟩

def bittt_node_rpmmpmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-2995863621) 25000000000)),
    .box (0, 3, 9) true ((mkRat (-523835909) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-29378330687) 226750000000)),
    .box (1, 5, 7) true ((mkRat (16587582329) 250000000000)),
    .box (1, 5, 8) true ((mkRat (21589334017) 500000000000)),
    .box (2, 5, 7) false ((mkRat (926346171) 250000000000)),
    .box (2, 6, 7) false ((mkRat (2183130447) 25000000000)),
    .box (3, 4, 5) true ((mkRat (364950919) 4000000000)),
    .box (3, 5, 8) false ((mkRat (36957726983) 500000000000)),
    .box (4, 5, 7) true ((mkRat (16562413183) 500000000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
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
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(2, 3, 7), [], 9, ((2, 7, 9), true)⟩ true ((mkRat (4106241) 15625000)),
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨2, 0, 4, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 1, 4, 6, 9⟩ ((5, 6, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.floor (0, 1, 4) false, ((mkRat (1964367) 20000000))),
    (.floor (0, 1, 5) false, ((mkRat (107430853) 500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 2, 7) true, ((mkRat (36078631) 125000000))),
    (.floor (0, 3, 4) true, ((mkRat (48277900911) 56687500000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (39473527) 40000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (100720699) 125000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (26376102301) 40000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (9411408847) 10000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000))),
    (.cap (1, 4, 7) false .box, ((mkRat (23690644223) 56687500000))),
    (.cap (2, 3, 4) true .box, ((mkRat (5096665939) 10000000000)))], #[⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [5, 12, 6, 9, 37], ⟨areaIndex (0, 2, 5), true, ((mkRat (77071) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 12, 8, 9, 37], ⟨areaIndex (0, 3, 5), true, ((mkRat (55863) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 5⟩), [13, 41, 14, 5, 30], ⟨areaIndex (2, 4, 5), true, ((mkRat (107547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 7, 21, 4, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (130497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 7, 21, 4, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (25789) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [44, 9, 43, 7, 33], ⟨areaIndex (3, 4, 5), true, ((mkRat (128001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [43, 10, 27, 5, 36], ⟨areaIndex (2, 4, 6), true, ((mkRat (113047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [46, 10, 27, 7, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (69083) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [13, 12, 16, 6, 14, 11, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (21377) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [9, 15, 27, 0, 10, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (135641) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 16, 44, 3, 7, 14, 33], ⟨areaIndex (1, 3, 5), true, ((mkRat (133189) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [21, 3, 11, 51, 45, 16, 34], ⟨areaIndex (1, 5, 7), true, ((mkRat (10637) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [47, 33, 10], ⟨areaIndex (0, 2, 6), false, ((mkRat (793953) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 10, 50], ⟨areaIndex (0, 4, 5), true, ((mkRat (321641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 4, false⟩, [32, 52, 12, 3, 2, 37], ⟨areaIndex (0, 4, 5), false, ((mkRat (644263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [53, 20, 50, 41, 7, 44, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (108229) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [34, 56, 54, 42, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (47463) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, true⟩, [34, 56, 54, 42, 11, 21], ⟨areaIndex (4, 5, 7), true, ((mkRat (6079) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [55, 27, 50, 10, 5, 49], ⟨areaIndex (2, 4, 6), true, ((mkRat (24973) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [37, 58, 12, 54, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (167219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [37, 58, 12, 54, 37], ⟨areaIndex (0, 4, 5), false, ((mkRat (604981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 4, false⟩, [37, 58, 12, 54, 31, 39], ⟨areaIndex (1, 4, 5), false, ((mkRat (372617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [62, 27, 18, 17, 57, 54], ⟨areaIndex (0, 5, 6), true, ((mkRat (139507) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 60, 57], ⟨areaIndex (0, 1, 2), true, ((mkRat (248767) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [27, 10, 63], ⟨areaIndex (0, 4, 5), true, ((mkRat (325507) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [59, 15, 17], ⟨areaIndex (1, 2, 4), true, ((mkRat (62173) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [5, 12, 6, 65, 37], ⟨areaIndex (0, 2, 5), true, ((mkRat (42101) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 12, 45, 65, 37], ⟨areaIndex (0, 3, 5), true, ((mkRat (19439) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [49, 10, 27, 5, 61], ⟨areaIndex (2, 4, 6), true, ((mkRat (132973) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [56, 10, 27, 7, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (164193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [21, 65, 56, 11, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (244253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [71, 10, 27, 11, 61], ⟨areaIndex (4, 6, 7), true, ((mkRat (144231) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [66, 12, 16, 6, 14, 11, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (173979) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [65, 15, 27, 64, 10, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (145557) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 27, 44, 74, 7, 20, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (106847) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [69, 33, 10], ⟨areaIndex (0, 2, 6), false, ((mkRat (774027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [70, 34, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (364823) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 10, 74], ⟨areaIndex (0, 4, 5), true, ((mkRat (331557) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [71, 37, 12], ⟨areaIndex (0, 4, 5), false, ((mkRat (37743) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [33, 73, 78, 67, 33], ⟨areaIndex (0, 2, 5), false, ((mkRat (7726) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [76, 20, 74, 67, 7, 44, 70], ⟨areaIndex (3, 4, 5), true, ((mkRat (8979) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [34, 81, 78, 68, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (248647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [77, 75, 74, 68, 11, 21, 72], ⟨areaIndex (4, 5, 7), true, ((mkRat (125811) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [79, 27, 74, 10, 33, 80], ⟨areaIndex (0, 2, 6), false, ((mkRat (153629) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [79, 27, 74, 10, 5, 73], ⟨areaIndex (2, 4, 6), true, ((mkRat (13367) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [37, 83, 12, 78, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (8513) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [37, 83, 12, 78, 7, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (156839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [37, 83, 12, 78, 37], ⟨areaIndex (0, 4, 5), false, ((mkRat (596519) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 86, 82], ⟨areaIndex (0, 1, 2), true, ((mkRat (511907) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [85, 15, 17], ⟨areaIndex (1, 2, 4), true, ((mkRat (31967) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [81, 10, 27, 7, 88], ⟨areaIndex (3, 4, 6), true, ((mkRat (41943) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [83, 10, 27, 11, 88], ⟨areaIndex (4, 6, 7), true, ((mkRat (73713) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [90, 12, 16, 6, 14, 11, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (87399) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [78, 15, 27, 89, 10, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (74401) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 27, 44, 94, 7, 20, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (10727) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [91, 34, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (726067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 10, 94], ⟨areaIndex (0, 4, 5), true, ((mkRat (167401) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [33, 93, 97, 86, 33], ⟨areaIndex (0, 2, 5), false, ((mkRat (613) 1250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [84, 20, 94, 86, 7, 44, 91], ⟨areaIndex (3, 4, 5), true, ((mkRat (226069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [34, 99, 97, 87, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (251061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [96, 95, 94, 87, 11, 21, 92], ⟨areaIndex (4, 5, 7), true, ((mkRat (127571) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [88, 27, 94, 10, 33, 98], ⟨areaIndex (0, 2, 6), false, ((mkRat (764647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [88, 27, 94, 10, 5, 93], ⟨areaIndex (2, 4, 6), true, ((mkRat (135449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [37, 101, 12, 97, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (34251) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [37, 101, 12, 97, 7, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (3151) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [37, 101, 12, 97, 37], ⟨areaIndex (0, 4, 5), false, ((mkRat (592999) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 104, 100], ⟨areaIndex (0, 1, 2), true, ((mkRat (128829) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [103, 15, 17], ⟨areaIndex (1, 2, 4), true, ((mkRat (321449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [99, 10, 27, 7, 106], ⟨areaIndex (3, 4, 6), true, ((mkRat (84509) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [101, 10, 27, 11, 106], ⟨areaIndex (4, 6, 7), true, ((mkRat (148853) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [108, 12, 16, 6, 14, 11, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (43741) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [97, 15, 27, 107, 10, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (149859) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 27, 44, 112, 7, 20, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (6713) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [109, 34, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (724821) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 10, 112], ⟨areaIndex (0, 4, 5), true, ((mkRat (335859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [33, 111, 115, 104, 33], ⟨areaIndex (0, 2, 5), false, ((mkRat (489177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [102, 20, 112, 104, 7, 44, 109], ⟨areaIndex (3, 4, 5), true, ((mkRat (113417) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [34, 117, 115, 105, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (403) 1600))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [114, 113, 112, 105, 11, 21, 110], ⟨areaIndex (4, 5, 7), true, ((mkRat (8017) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [106, 27, 112, 10, 33, 116], ⟨areaIndex (0, 2, 6), false, ((mkRat (381529) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [106, 27, 112, 10, 5, 111], ⟨areaIndex (2, 4, 6), true, ((mkRat (136279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [37, 119, 12, 115, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (171579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [37, 119, 12, 115, 7, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (78891) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [37, 119, 12, 115, 37], ⟨areaIndex (0, 4, 5), false, ((mkRat (591597) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 122, 118], ⟨areaIndex (0, 1, 2), true, ((mkRat (258227) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [121, 15, 17], ⟨areaIndex (1, 2, 4), true, ((mkRat (322279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [117, 10, 27, 7, 124], ⟨areaIndex (3, 4, 6), true, ((mkRat (169539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [119, 10, 27, 11, 124], ⟨areaIndex (4, 6, 7), true, ((mkRat (149427) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [126, 12, 16, 6, 14, 11, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (175041) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [115, 15, 27, 125, 10, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (2347) 15625))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 27, 44, 130, 7, 20, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (53727) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [127, 34, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (7243) 10000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 10, 130], ⟨areaIndex (0, 4, 5), true, ((mkRat (21013) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [33, 129, 133, 122, 33], ⟨areaIndex (0, 2, 5), false, ((mkRat (488751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [120, 20, 130, 122, 7, 44, 127], ⟨areaIndex (3, 4, 5), true, ((mkRat (7099) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [34, 135, 133, 123, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (15759) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [132, 131, 130, 123, 11, 21, 128], ⟨areaIndex (4, 5, 7), true, ((mkRat (4017) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [124, 27, 130, 10, 33, 134], ⟨areaIndex (0, 2, 6), false, ((mkRat (76243) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [124, 27, 130, 10, 5, 129], ⟨areaIndex (2, 4, 6), true, ((mkRat (68307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [37, 137, 12, 133, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (85843) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [37, 137, 12, 133, 7, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (78929) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [37, 137, 12, 133, 37], ⟨areaIndex (0, 4, 5), false, ((mkRat (591053) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 140, 136], ⟨areaIndex (0, 1, 2), true, ((mkRat (51683) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [139, 15, 17], ⟨areaIndex (1, 2, 4), true, ((mkRat (161307) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [135, 10, 27, 7, 142], ⟨areaIndex (3, 4, 6), true, ((mkRat (169747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [137, 10, 27, 11, 142], ⟨areaIndex (4, 6, 7), true, ((mkRat (2993) 20000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [144, 12, 16, 6, 14, 11, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (5471) 31250))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [133, 15, 27, 143, 10, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (150323) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 27, 44, 148, 7, 20, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (107469) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [145, 34, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (181023) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 10, 148], ⟨areaIndex (0, 4, 5), true, ((mkRat (336323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [33, 147, 151, 140, 33], ⟨areaIndex (0, 2, 5), false, ((mkRat (97721) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [138, 20, 148, 140, 7, 44, 145], ⟨areaIndex (3, 4, 5), true, ((mkRat (2273) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [34, 153, 151, 141, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (31529) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [150, 149, 148, 141, 11, 21, 146], ⟨areaIndex (4, 5, 7), true, ((mkRat (51459) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [142, 27, 148, 10, 33, 152], ⟨areaIndex (0, 2, 6), false, ((mkRat (190547) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [142, 27, 148, 10, 5, 147], ⟨areaIndex (2, 4, 6), true, ((mkRat (27349) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [37, 155, 12, 151, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (171721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [37, 155, 12, 151, 7, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (157883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [37, 155, 12, 151, 37], ⟨areaIndex (0, 4, 5), false, ((mkRat (295423) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 158, 154], ⟨areaIndex (0, 1, 2), true, ((mkRat (516953) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [157, 15, 17], ⟨areaIndex (1, 2, 4), true, ((mkRat (64549) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [153, 10, 27, 7, 160], ⟨areaIndex (3, 4, 6), true, ((mkRat (42457) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [155, 10, 27, 11, 160], ⟨areaIndex (4, 6, 7), true, ((mkRat (29947) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [162, 12, 16, 6, 14, 11, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (43771) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [151, 15, 27, 161, 10, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (150361) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 27, 44, 166, 7, 20, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (53737) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [163, 34, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (724011) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 10, 166], ⟨areaIndex (0, 4, 5), true, ((mkRat (336361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [33, 165, 169, 158, 33], ⟨areaIndex (0, 2, 5), false, ((mkRat (97711) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [156, 20, 166, 158, 7, 44, 163], ⟨areaIndex (3, 4, 5), true, ((mkRat (227351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [34, 171, 169, 159, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (252261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [168, 167, 166, 159, 11, 21, 164], ⟨areaIndex (4, 5, 7), true, ((mkRat (64343) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [160, 27, 166, 10, 33, 170], ⟨areaIndex (0, 2, 6), false, ((mkRat (762097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [160, 27, 166, 10, 5, 165], ⟨areaIndex (2, 4, 6), true, ((mkRat (27359) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [37, 173, 12, 169, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (171733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [37, 173, 12, 169, 7, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (39473) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [37, 173, 12, 169, 37], ⟨areaIndex (0, 4, 5), false, ((mkRat (590769) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 176, 172], ⟨areaIndex (0, 1, 2), true, ((mkRat (258497) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [175, 15, 17], ⟨areaIndex (1, 2, 4), true, ((mkRat (64559) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [171, 10, 27, 7, 178], ⟨areaIndex (3, 4, 6), true, ((mkRat (84929) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [173, 10, 27, 11, 178], ⟨areaIndex (4, 6, 7), true, ((mkRat (74883) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [180, 12, 16, 6, 14, 11, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (175089) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [169, 15, 27, 179, 10, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (75187) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 27, 44, 184, 7, 20, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (4299) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [181, 34, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (723981) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 10, 184], ⟨areaIndex (0, 4, 5), true, ((mkRat (168187) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [33, 183, 187, 176, 33], ⟨areaIndex (0, 2, 5), false, ((mkRat (488537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [174, 20, 184, 176, 7, 44, 181], ⟨areaIndex (3, 4, 5), true, ((mkRat (22737) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [34, 189, 187, 177, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (252271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [186, 185, 184, 177, 11, 21, 182], ⟨areaIndex (4, 5, 7), true, ((mkRat (1287) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [178, 27, 184, 10, 33, 188], ⟨areaIndex (0, 2, 6), false, ((mkRat (762063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [178, 27, 184, 10, 5, 183], ⟨areaIndex (2, 4, 6), true, ((mkRat (136813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [37, 191, 12, 187, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (171737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [37, 191, 12, 187, 7, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (78947) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [37, 191, 12, 187, 37], ⟨areaIndex (0, 4, 5), false, ((mkRat (590741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 4, false⟩, [37, 191, 12, 187, 31, 39], ⟨areaIndex (1, 4, 5), false, ((mkRat (186191) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 194, 190], ⟨areaIndex (0, 1, 2), true, ((mkRat (32313) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [193, 15, 17], ⟨areaIndex (1, 2, 4), true, ((mkRat (322813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [189, 10, 27, 7, 196], ⟨areaIndex (3, 4, 6), true, ((mkRat (169869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [191, 10, 27, 11, 196], ⟨areaIndex (4, 6, 7), true, ((mkRat (74889) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [199, 12, 16, 6, 14, 11, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (175091) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [187, 15, 27, 198, 10, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (75189) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 27, 44, 203, 7, 20, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (26869) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [200, 34, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (72397) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 10, 203], ⟨areaIndex (0, 4, 5), true, ((mkRat (168189) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [192, 20, 203, 194, 7, 44, 200], ⟨areaIndex (3, 4, 5), true, ((mkRat (227377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [34, 207, 206, 195, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (126137) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [205, 204, 203, 195, 11, 21, 201], ⟨areaIndex (4, 5, 7), true, ((mkRat (25741) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [37, 209, 12, 206, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (85869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [37, 209, 12, 206, 7, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (31579) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [37, 209, 12, 206, 37], ⟨areaIndex (0, 4, 5), false, ((mkRat (590731) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 210, 208], ⟨areaIndex (0, 1, 2), true, ((mkRat (129253) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [202, 10, 27, 5, 212], ⟨areaIndex (2, 4, 6), true, ((mkRat (68411) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [207, 10, 27, 7, 212], ⟨areaIndex (3, 4, 6), true, ((mkRat (169873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [209, 10, 27, 11, 212], ⟨areaIndex (4, 6, 7), true, ((mkRat (74891) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [206, 15, 27, 213, 10, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (150379) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [20, 210, 217], ⟨areaIndex (0, 2, 6), true, ((mkRat (415117) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [215, 34, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (361983) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 10, 217], ⟨areaIndex (0, 4, 5), true, ((mkRat (336379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [219, 204, 217, 211, 11, 21, 216], ⟨areaIndex (4, 5, 7), true, ((mkRat (128707) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, false⟩, [37, 221, 12, 220, 31, 32], ⟨areaIndex (0, 1, 5), false, ((mkRat (667437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [37, 221, 12, 220, 7, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (19737) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, false⟩, [197, 27, 18, 17, 31, 222], ⟨areaIndex (0, 1, 6), false, ((mkRat (434563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [197, 27, 18, 17, 1, 7, 223], ⟨areaIndex (0, 3, 6), true, ((mkRat (93009) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 11 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 19 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 24 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 21 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 22 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 28 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 14 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 16 (1, 4, 5) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 218 (0, 2, 6) true, [((mkRat (-415117) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 224 (0, 1, 6) false, [((mkRat (434563) 1000000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 25 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 23 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 29 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 27 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    ⟨.endpoint 220 (0, 4, 5) false, [((mkRat (-336379) 1000000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 10 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 12 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 225 (0, 3, 6) true, [((mkRat (-93009) 200000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 202 (2, 4, 5) true, [((mkRat (-175091) 1000000), []), (1, [1]), (-1, [1, 5]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 214 (2, 4, 6) true, [((mkRat (-68411) 500000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 26 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 219 (0, 3, 6) true, [((mkRat (361983) 500000), []), (1, [2, 6]), (-1, [7])]⟩],
    [⟨0, 8, true, ((mkRat (752859) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (199253) 200000))⟩,
    ⟨2, 10, false, ((mkRat (881131) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (208997) 500000))⟩,
    ⟨4, 10, true, ((mkRat (112283) 250000))⟩,
    ⟨5, 9, false, ((mkRat (437129) 500000))⟩,
    ⟨6, 4, false, ((mkRat (136467) 200000))⟩,
    ⟨7, 3, true, ((mkRat (18583) 125000))⟩,
    ⟨7, 5, false, ((mkRat (519543) 1000000))⟩,
    ⟨8, 7, true, ((mkRat (416673) 1000000))⟩,
    ⟨9, 6, false, ((mkRat (156543) 250000))⟩,
    ⟨10, 12, false, ((mkRat (440481) 500000))⟩,
    ⟨11, 13, true, ((mkRat (329061) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (210829) 250000))⟩,
    ⟨13, 6, false, ((mkRat (603033) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (184673) 500000))⟩,
    ⟨15, 6, true, ((mkRat (2421) 15625))⟩,
    ⟨16, 5, true, ((mkRat (30923) 125000))⟩,
    ⟨17, 7, true, ((mkRat (239727) 500000))⟩,
    ⟨18, 4, false, ((mkRat (674267) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (574723) 1000000))⟩,
    ⟨20, 2, false, ((mkRat (363349) 1000000))⟩,
    ⟨21, 12, true, ((mkRat (123077) 250000))⟩,
    ⟨22, 11, true, ((mkRat (637963) 1000000))⟩,
    ⟨23, 2, true, ((mkRat (23337) 250000))⟩,
    ⟨0, 8, true, ((mkRat (37807) 50000))⟩,
    ⟨1, 1, false, ((mkRat (991401) 1000000))⟩,
    ⟨2, 10, false, ((mkRat (880909) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (105267) 250000))⟩,
    ⟨4, 10, true, ((mkRat (456389) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (436497) 500000))⟩,
    ⟨6, 4, false, ((mkRat (130629) 200000))⟩,
    ⟨7, 3, true, ((mkRat (177193) 1000000))⟩,
    ⟨7, 5, false, ((mkRat (497347) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (220179) 250000))⟩,
    ⟨11, 13, true, ((mkRat (168907) 500000))⟩,
    ⟨12, 13, false, ((mkRat (838333) 1000000))⟩,
    ⟨24, 12, false, ((mkRat (875727) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (48507) 100000))⟩,
    ⟨14, 4, true, ((mkRat (380213) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (35591) 200000))⟩,
    ⟨16, 5, true, ((mkRat (50619) 200000))⟩,
    ⟨17, 7, true, ((mkRat (60207) 125000))⟩,
    ⟨25, 7, false, ((mkRat (112527) 125000))⟩,
    ⟨20, 2, false, ((mkRat (13651) 40000))⟩,
    ⟨20, 3, false, ((mkRat (25137) 62500))⟩,
    ⟨21, 12, true, ((mkRat (509173) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (657423) 1000000))⟩,
    ⟨23, 2, true, ((mkRat (46903) 500000))⟩,
    ⟨0, 8, true, ((mkRat (76861) 100000))⟩,
    ⟨1, 1, false, ((mkRat (97361) 100000))⟩,
    ⟨2, 10, false, ((mkRat (176129) 200000))⟩,
    ⟨3, 9, true, ((mkRat (432889) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (242537) 500000))⟩,
    ⟨5, 9, false, ((mkRat (173559) 200000))⟩,
    ⟨6, 4, false, ((mkRat (126839) 200000))⟩,
    ⟨7, 3, true, ((mkRat (602) 3125))⟩,
    ⟨7, 5, false, ((mkRat (482817) 1000000))⟩,
    ⟨11, 13, true, ((mkRat (174241) 500000))⟩,
    ⟨12, 13, false, ((mkRat (416489) 500000))⟩,
    ⟨24, 12, false, ((mkRat (86383) 100000))⟩,
    ⟨13, 6, false, ((mkRat (227683) 500000))⟩,
    ⟨14, 4, true, ((mkRat (77027) 200000))⟩,
    ⟨15, 6, true, ((mkRat (92893) 500000))⟩,
    ⟨16, 5, true, ((mkRat (6493) 25000))⟩,
    ⟨17, 7, true, ((mkRat (60309) 125000))⟩,
    ⟨25, 7, false, ((mkRat (219843) 250000))⟩,
    ⟨20, 2, false, ((mkRat (10271) 31250))⟩,
    ⟨20, 3, false, ((mkRat (40189) 100000))⟩,
    ⟨21, 12, true, ((mkRat (523631) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (669483) 1000000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (97361) 100000)), ((mkRat (46903) 500000), (mkRat (10271) 31250)), ((mkRat (602) 3125), (mkRat (40189) 100000)), ((mkRat (77027) 200000), (mkRat (126839) 200000)), ((mkRat (6493) 25000), (mkRat (482817) 1000000)), ((mkRat (92893) 500000), (mkRat (227683) 500000)), ((mkRat (60309) 125000), (mkRat (219843) 250000)), ((mkRat (76861) 100000), 1), ((mkRat (432889) 1000000), (mkRat (173559) 200000)), ((mkRat (242537) 500000), (mkRat (176129) 200000)), ((mkRat (669483) 1000000), 1), ((mkRat (523631) 1000000), (mkRat (86383) 100000)), ((mkRat (174241) 500000), (mkRat (416489) 500000))]⟩⟩

def bittt_node_rpmmpmmmpStage0Input : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rpmmpmmmpStage0Facts0 : List SFact := (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmmpmmmpStage0SignData1 : List SignStep := (bittt_node_rpmmpmmmpStage0.signs.drop 0).take 8
def bittt_node_rpmmpmmmpStage0Facts1 : List SFact := bittt_node_rpmmpmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmpStage0Facts0
theorem bittt_node_rpmmpmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts0 bittt_node_rpmmpmmmpStage0SignData1 = some bittt_node_rpmmpmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage0SignData2 : List SignStep := (bittt_node_rpmmpmmmpStage0.signs.drop 8).take 8
def bittt_node_rpmmpmmmpStage0Facts2 : List SFact := bittt_node_rpmmpmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmpStage0Facts1
theorem bittt_node_rpmmpmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts1 bittt_node_rpmmpmmmpStage0SignData2 = some bittt_node_rpmmpmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage0SignData3 : List SignStep := (bittt_node_rpmmpmmmpStage0.signs.drop 16).take 8
def bittt_node_rpmmpmmmpStage0Facts3 : List SFact := bittt_node_rpmmpmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmpStage0Facts2
theorem bittt_node_rpmmpmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts2 bittt_node_rpmmpmmmpStage0SignData3 = some bittt_node_rpmmpmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage0SignData4 : List SignStep := (bittt_node_rpmmpmmmpStage0.signs.drop 24).take 8
def bittt_node_rpmmpmmmpStage0Facts4 : List SFact := bittt_node_rpmmpmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmpStage0Facts3
theorem bittt_node_rpmmpmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts3 bittt_node_rpmmpmmmpStage0SignData4 = some bittt_node_rpmmpmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage0SignData5 : List SignStep := (bittt_node_rpmmpmmmpStage0.signs.drop 32).take 1
def bittt_node_rpmmpmmmpStage0Facts5 : List SFact := bittt_node_rpmmpmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmpStage0Facts4
theorem bittt_node_rpmmpmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts4 bittt_node_rpmmpmmmpStage0SignData5 = some bittt_node_rpmmpmmmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts0 bittt_node_rpmmpmmmpStage0.signs = some bittt_node_rpmmpmmmpStage0Facts5 := by
  let chunks := bittt_node_rpmmpmmmpStage0SignData1 ++ (bittt_node_rpmmpmmmpStage0SignData2 ++ (bittt_node_rpmmpmmmpStage0SignData3 ++ (bittt_node_rpmmpmmmpStage0SignData4 ++ (bittt_node_rpmmpmmmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts0 steps = some bittt_node_rpmmpmmmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmmmpStage0Signs4_checked (bittt_node_rpmmpmmmpStage0Signs5_checked)))))

theorem bittt_node_rpmmpmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmmmpStage0.area.seeds (32,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage0Seeds_checked : bittt_node_rpmmpmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmmpStage0Seeds0_checked, bittt_node_rpmmpmmmpStage0Seeds1_checked, bittt_node_rpmmpmmmpStage0Seeds2_checked, bittt_node_rpmmpmmmpStage0Seeds3_checked, bittt_node_rpmmpmmmpStage0Seeds4_checked]

def bittt_node_rpmmpmmmpStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨27, true, ((mkRat (68419268923) 500000000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨17, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨147, false, ((mkRat (652932303) 1000000000))⟩,
    ⟨45, false, ((mkRat (97093) 125000))⟩,
    ⟨25, true, ((mkRat (21339) 200000))⟩,
    ⟨35, true, ((mkRat (53953) 500000))⟩,
    ⟨245, true, ((mkRat (94309) 1000000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨345, true, ((mkRat (114123) 1000000))⟩,
    ⟨246, true, ((mkRat (5899) 62500))⟩,
    ⟨346, true, ((mkRat (22801) 200000))⟩,
    ⟨245, true, ((mkRat (16749) 125000))⟩,
    ⟨26, false, ((mkRat (101577) 125000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨345, true, ((mkRat (99107) 500000))⟩,
    ⟨45, false, ((mkRat (685231) 1000000))⟩,
    ⟨457, true, ((mkRat (679) 3125))⟩,
    ⟨246, true, ((mkRat (899) 8000))⟩,
    ⟨35, true, ((mkRat (62837) 500000))⟩,
    ⟨45, false, ((mkRat (40779) 62500))⟩,
    ⟨27, true, ((mkRat (176257) 1000000))⟩,
    ⟨124, true, ((mkRat (2387) 8000))⟩,
    ⟨15, true, ((mkRat (3236) 15625))⟩,
    ⟨25, true, ((mkRat (59059) 500000))⟩,
    ⟨246, true, ((mkRat (118019) 1000000))⟩,
    ⟨346, true, ((mkRat (73853) 500000))⟩,
    ⟨245, true, ((mkRat (70733) 500000))⟩,
    ⟨12, true, ((mkRat (209111) 500000))⟩,
    ⟨26, false, ((mkRat (788981) 1000000))⟩,
    ⟨26, true, ((mkRat (152059) 500000))⟩,
    ⟨345, true, ((mkRat (213007) 1000000))⟩,
    ⟨457, true, ((mkRat (56909) 250000))⟩,
    ⟨246, true, ((mkRat (29771) 250000))⟩,
    ⟨45, false, ((mkRat (160527) 250000))⟩,
    ⟨124, true, ((mkRat (76271) 250000))⟩,
    ⟨246, true, ((mkRat (24201) 200000))⟩,
    ⟨346, true, ((mkRat (152231) 1000000))⟩,
    ⟨245, true, ((mkRat (142227) 1000000))⟩,
    ⟨26, false, ((mkRat (157199) 200000))⟩,
    ⟨345, true, ((mkRat (214019) 1000000))⟩,
    ⟨457, true, ((mkRat (45669) 200000))⟩,
    ⟨246, true, ((mkRat (24223) 200000))⟩,
    ⟨45, false, ((mkRat (641399) 1000000))⟩,
    ⟨145, false, ((mkRat (132611) 250000))⟩,
    ⟨36, true, ((mkRat (175107) 500000))⟩,
    ⟨124, true, ((mkRat (61423) 200000))⟩,
    ⟨16, true, ((mkRat (97959) 1000000))⟩,
    ⟨246, true, ((mkRat (121249) 1000000))⟩,
    ⟨346, true, ((mkRat (76273) 500000))⟩,
    ⟨245, true, ((mkRat (71241) 500000))⟩,
    ⟨26, false, ((mkRat (785751) 1000000))⟩,
    ⟨345, true, ((mkRat (107047) 500000))⟩,
    ⟨457, true, ((mkRat (228397) 1000000))⟩,
    ⟨246, true, ((mkRat (60643) 500000))⟩,
    ⟨45, false, ((mkRat (641347) 1000000))⟩,
    ⟨145, false, ((mkRat (53043) 100000))⟩,
    ⟨36, true, ((mkRat (17511) 50000))⟩,
    ⟨124, true, ((mkRat (153643) 500000))⟩,
    ⟨246, true, ((mkRat (7581) 62500))⟩,
    ⟨346, true, ((mkRat (152569) 1000000))⟩,
    ⟨245, true, ((mkRat (17813) 125000))⟩,
    ⟨26, false, ((mkRat (98213) 125000))⟩,
    ⟨345, true, ((mkRat (107051) 500000))⟩,
    ⟨457, true, ((mkRat (228403) 1000000))⟩,
    ⟨246, true, ((mkRat (121299) 1000000))⟩,
    ⟨45, false, ((mkRat (641341) 1000000))⟩,
    ⟨124, true, ((mkRat (307299) 1000000))⟩,
    ⟨246, true, ((mkRat (1213) 10000))⟩,
    ⟨245, true, ((mkRat (28501) 200000))⟩]
theorem bittt_node_rpmmpmmmpStage0Records_eq : bittt_node_rpmmpmmmpStage0Records = bittt_node_rpmmpmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmmpStage0Area0_checked :
    bittt_node_rpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 bittt_node_rpmmpmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage0Area1_checked :
    bittt_node_rpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 bittt_node_rpmmpmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage0Area2_checked :
    bittt_node_rpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 bittt_node_rpmmpmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage0Area3_checked :
    bittt_node_rpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 bittt_node_rpmmpmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage0Area4_checked :
    bittt_node_rpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 bittt_node_rpmmpmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage0Area5_checked :
    bittt_node_rpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 bittt_node_rpmmpmmmpStage0Records (60,7) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage0Area_checked :
    bittt_node_rpmmpmmmpStage0.area.check .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 7)] bittt_node_rpmmpmmmpStage0Records_eq (by decide +kernel) bittt_node_rpmmpmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmmpStage0Area0_checked, bittt_node_rpmmpmmmpStage0Area1_checked, bittt_node_rpmmpmmmpStage0Area2_checked, bittt_node_rpmmpmmmpStage0Area3_checked, bittt_node_rpmmpmmmpStage0Area4_checked, bittt_node_rpmmpmmmpStage0Area5_checked]

theorem bittt_node_rpmmpmmmpStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 bittt_node_rpmmpmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 bittt_node_rpmmpmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage0Factors2_checked :
    (listSlice bittt_node_rpmmpmmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 bittt_node_rpmmpmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage0Factors3_checked :
    (listSlice bittt_node_rpmmpmmmpStage0.coordinate.factors (24,3)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 bittt_node_rpmmpmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage0Factors_checked : bittt_node_rpmmpmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 bittt_node_rpmmpmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmmpStage0Factors0_checked, bittt_node_rpmmpmmmpStage0Factors1_checked, bittt_node_rpmmpmmmpStage0Factors2_checked, bittt_node_rpmmpmmmpStage0Factors3_checked]

def bittt_node_rpmmpmmmpStage0CutData1 : List Cut := (bittt_node_rpmmpmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmmpStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3236) 15625), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0CutData1 = some bittt_node_rpmmpmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage0CutData2 : List Cut := (bittt_node_rpmmpmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmmpStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3236) 15625), (mkRat (401739) 500000)), ((mkRat (59059) 500000), (mkRat (30583) 50000)), ((mkRat (97959) 1000000), (mkRat (14639) 20000)), ((mkRat (152059) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage0CutBox1 bittt_node_rpmmpmmmpStage0CutData2 = some bittt_node_rpmmpmmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage0CutData3 : List Cut := (bittt_node_rpmmpmmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmmpStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (146239) 500000), (mkRat (401739) 500000)), ((mkRat (26271) 125000), (mkRat (30583) 50000)), ((mkRat (60641) 500000), (mkRat (14639) 20000)), ((mkRat (361499) 1000000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage0CutBox2 bittt_node_rpmmpmmmpStage0CutData3 = some bittt_node_rpmmpmmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage0CutData4 : List Cut := (bittt_node_rpmmpmmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmmpStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (67967) 500000), (mkRat (91249) 226750)), ((mkRat (146239) 500000), (mkRat (10888) 15625)), ((mkRat (26271) 125000), (mkRat (30583) 50000)), ((mkRat (60641) 500000), (mkRat (165669) 250000)), ((mkRat (361499) 1000000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (104069) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage0CutBox3 bittt_node_rpmmpmmmpStage0CutData4 = some bittt_node_rpmmpmmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage0CutData5 : List Cut := (bittt_node_rpmmpmmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmmmpStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (67967) 500000), (mkRat (91249) 226750)), ((mkRat (19223) 62500), (mkRat (10888) 15625)), ((mkRat (26271) 125000), (mkRat (265283) 500000)), ((mkRat (60641) 500000), (mkRat (165669) 250000)), ((mkRat (361499) 1000000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (104069) 250000), (mkRat (441077) 500000)), ((mkRat (81083) 250000), (mkRat (854137) 1000000))]
theorem bittt_node_rpmmpmmmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage0CutBox4 bittt_node_rpmmpmmmpStage0CutData5 = some bittt_node_rpmmpmmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage0CutData6 : List Cut := (bittt_node_rpmmpmmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmmmpStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (372729) 1000000)), ((mkRat (67967) 500000), (mkRat (91249) 226750)), ((mkRat (19223) 62500), (mkRat (10888) 15625)), ((mkRat (216213) 1000000), (mkRat (265283) 500000)), ((mkRat (7107) 50000), (mkRat (661517) 1000000)), ((mkRat (363439) 1000000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (104069) 250000), (mkRat (441077) 500000)), ((mkRat (81083) 250000), (mkRat (854137) 1000000))]
theorem bittt_node_rpmmpmmmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage0CutBox5 bittt_node_rpmmpmmmpStage0CutData6 = some bittt_node_rpmmpmmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage0CutData7 : List Cut := (bittt_node_rpmmpmmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmmmpStage0CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (372729) 1000000)), ((mkRat (67967) 500000), (mkRat (91249) 226750)), ((mkRat (19223) 62500), (mkRat (10888) 15625)), ((mkRat (216213) 1000000), (mkRat (265283) 500000)), ((mkRat (7107) 50000), (mkRat (661517) 1000000)), ((mkRat (363439) 1000000), (mkRat (907) 1000)), ((mkRat (93557) 125000), 1), ((mkRat (103973) 250000), (mkRat (11027) 12500)), ((mkRat (443541) 1000000), (mkRat (441077) 500000)), ((mkRat (628707) 1000000), 1), ((mkRat (458261) 1000000), (mkRat (441077) 500000)), ((mkRat (81083) 250000), (mkRat (854137) 1000000))]
theorem bittt_node_rpmmpmmmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage0CutBox6 bittt_node_rpmmpmmmpStage0CutData7 = some bittt_node_rpmmpmmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage0CutData8 : List Cut := (bittt_node_rpmmpmmmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmmmpStage0CutBox8 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (372729) 1000000)), ((mkRat (5661) 40000), (mkRat (91249) 226750)), ((mkRat (19223) 62500), (mkRat (690787) 1000000)), ((mkRat (216213) 1000000), (mkRat (52597) 100000)), ((mkRat (7107) 50000), (mkRat (661517) 1000000)), ((mkRat (363439) 1000000), (mkRat (907) 1000)), ((mkRat (93557) 125000), 1), ((mkRat (103973) 250000), (mkRat (218843) 250000)), ((mkRat (443541) 1000000), (mkRat (441077) 500000)), ((mkRat (628707) 1000000), 1), ((mkRat (458261) 1000000), (mkRat (881131) 1000000)), ((mkRat (81083) 250000), (mkRat (854137) 1000000))]
theorem bittt_node_rpmmpmmmpStage0Cut8_checked : fastRefineBox (bittt_node_rpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage0CutBox7 bittt_node_rpmmpmmmpStage0CutData8 = some bittt_node_rpmmpmmmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage0CutData9 : List Cut := (bittt_node_rpmmpmmmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmmmpStage0CutBox9 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (372729) 1000000)), ((mkRat (5661) 40000), (mkRat (91249) 226750)), ((mkRat (309599) 1000000), (mkRat (690787) 1000000)), ((mkRat (221759) 1000000), (mkRat (52597) 100000)), ((mkRat (28887) 200000), (mkRat (661517) 1000000)), ((mkRat (363439) 1000000), (mkRat (907) 1000)), ((mkRat (93557) 125000), 1), ((mkRat (103973) 250000), (mkRat (218843) 250000)), ((mkRat (443541) 1000000), (mkRat (441077) 500000)), ((mkRat (628707) 1000000), 1), ((mkRat (458261) 1000000), (mkRat (881131) 1000000)), ((mkRat (326919) 1000000), (mkRat (845687) 1000000))]
theorem bittt_node_rpmmpmmmpStage0Cut9_checked : fastRefineBox (bittt_node_rpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage0CutBox8 bittt_node_rpmmpmmmpStage0CutData9 = some bittt_node_rpmmpmmmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage0CutData10 : List Cut := (bittt_node_rpmmpmmmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmmmpStage0CutBox10 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (92161) 250000)), ((mkRat (5661) 40000), (mkRat (91249) 226750)), ((mkRat (309599) 1000000), (mkRat (690787) 1000000)), ((mkRat (221759) 1000000), (mkRat (52597) 100000)), ((mkRat (28887) 200000), (mkRat (66139) 100000)), ((mkRat (90913) 250000), (mkRat (907) 1000)), ((mkRat (93557) 125000), 1), ((mkRat (103973) 250000), (mkRat (218843) 250000)), ((mkRat (443541) 1000000), (mkRat (441077) 500000)), ((mkRat (79141) 125000), 1), ((mkRat (93977) 200000), (mkRat (881131) 1000000)), ((mkRat (326919) 1000000), (mkRat (845687) 1000000))]
theorem bittt_node_rpmmpmmmpStage0Cut10_checked : fastRefineBox (bittt_node_rpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage0CutBox9 bittt_node_rpmmpmmmpStage0CutData10 = some bittt_node_rpmmpmmmpStage0CutBox10 := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0.coordinate.updates = some bittt_node_rpmmpmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmmmpStage0CutData1 ++ (bittt_node_rpmmpmmmpStage0CutData2 ++ (bittt_node_rpmmpmmmpStage0CutData3 ++ (bittt_node_rpmmpmmmpStage0CutData4 ++ (bittt_node_rpmmpmmmpStage0CutData5 ++ (bittt_node_rpmmpmmmpStage0CutData6 ++ (bittt_node_rpmmpmmmpStage0CutData7 ++ (bittt_node_rpmmpmmmpStage0CutData8 ++ (bittt_node_rpmmpmmmpStage0CutData9 ++ (bittt_node_rpmmpmmmpStage0CutData10)))))))))
  have hUpdates : chunks = bittt_node_rpmmpmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmmpStage0CutBox10 = bittt_node_rpmmpmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage0Input updates = some bittt_node_rpmmpmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage0Cut9_checked (bittt_node_rpmmpmmmpStage0Cut10_checked)))))))))))

theorem bittt_node_rpmmpmmmpStage0Coordinate_checked :
    bittt_node_rpmmpmmmpStage0.coordinate.check .bittt bittt_node_rpmmpmmmpStage0Input bittt_node_rpmmpmmmpStage0Facts5 bittt_node_rpmmpmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmmpStage0Factors_checked bittt_node_rpmmpmmmpStage0Cuts_checked

theorem bittt_node_rpmmpmmmpStage0_checked : bittt_node_rpmmpmmmpStage0.check .bittt bittt_node_rpmmpmmmpStage0Input (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmmpStage0Signs_checked bittt_node_rpmmpmmmpStage0Area_checked (bittt_node_rpmmpmmmpStage0Records_eq ▸ bittt_node_rpmmpmmmpStage0Coordinate_checked)

def bittt_node_rpmmpmmmpStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (92161) 250000)), ((mkRat (5661) 40000), (mkRat (91249) 226750)), ((mkRat (309599) 1000000), (mkRat (690787) 1000000)), ((mkRat (221759) 1000000), (mkRat (52597) 100000)), ((mkRat (28887) 200000), (mkRat (66139) 100000)), ((mkRat (90913) 250000), (mkRat (907) 1000)), ((mkRat (93557) 125000), 1), ((mkRat (103973) 250000), (mkRat (218843) 250000)), ((mkRat (443541) 1000000), (mkRat (441077) 500000)), ((mkRat (79141) 125000), 1), ((mkRat (93977) 200000), (mkRat (881131) 1000000)), ((mkRat (326919) 1000000), (mkRat (845687) 1000000))]

def bittt_node_rpmmpmmmpStage1Facts0 : List SFact := (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmmpmmmpStage1SignData1 : List SignStep := (bittt_node_rpmmpmmmpStage1.signs.drop 0).take 8
def bittt_node_rpmmpmmmpStage1Facts1 : List SFact := bittt_node_rpmmpmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmpStage1Facts0
theorem bittt_node_rpmmpmmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts0 bittt_node_rpmmpmmmpStage1SignData1 = some bittt_node_rpmmpmmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1SignData2 : List SignStep := (bittt_node_rpmmpmmmpStage1.signs.drop 8).take 8
def bittt_node_rpmmpmmmpStage1Facts2 : List SFact := bittt_node_rpmmpmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmpStage1Facts1
theorem bittt_node_rpmmpmmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts1 bittt_node_rpmmpmmmpStage1SignData2 = some bittt_node_rpmmpmmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1SignData3 : List SignStep := (bittt_node_rpmmpmmmpStage1.signs.drop 16).take 8
def bittt_node_rpmmpmmmpStage1Facts3 : List SFact := bittt_node_rpmmpmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmpStage1Facts2
theorem bittt_node_rpmmpmmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts2 bittt_node_rpmmpmmmpStage1SignData3 = some bittt_node_rpmmpmmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1SignData4 : List SignStep := (bittt_node_rpmmpmmmpStage1.signs.drop 24).take 8
def bittt_node_rpmmpmmmpStage1Facts4 : List SFact := bittt_node_rpmmpmmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmpStage1Facts3
theorem bittt_node_rpmmpmmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts3 bittt_node_rpmmpmmmpStage1SignData4 = some bittt_node_rpmmpmmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1SignData5 : List SignStep := (bittt_node_rpmmpmmmpStage1.signs.drop 32).take 2
def bittt_node_rpmmpmmmpStage1Facts5 : List SFact := bittt_node_rpmmpmmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmpStage1Facts4
theorem bittt_node_rpmmpmmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts4 bittt_node_rpmmpmmmpStage1SignData5 = some bittt_node_rpmmpmmmpStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts0 bittt_node_rpmmpmmmpStage1.signs = some bittt_node_rpmmpmmmpStage1Facts5 := by
  let chunks := bittt_node_rpmmpmmmpStage1SignData1 ++ (bittt_node_rpmmpmmmpStage1SignData2 ++ (bittt_node_rpmmpmmmpStage1SignData3 ++ (bittt_node_rpmmpmmmpStage1SignData4 ++ (bittt_node_rpmmpmmmpStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts0 steps = some bittt_node_rpmmpmmmpStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmmpStage1Signs1_checked (replaySigns_compose bittt_node_rpmmpmmmpStage1Signs2_checked (replaySigns_compose bittt_node_rpmmpmmmpStage1Signs3_checked (replaySigns_compose bittt_node_rpmmpmmmpStage1Signs4_checked (bittt_node_rpmmpmmmpStage1Signs5_checked)))))

theorem bittt_node_rpmmpmmmpStage1Seeds0_checked :
    (listSlice bittt_node_rpmmpmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Seeds1_checked :
    (listSlice bittt_node_rpmmpmmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Seeds2_checked :
    (listSlice bittt_node_rpmmpmmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Seeds3_checked :
    (listSlice bittt_node_rpmmpmmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Seeds4_checked :
    (listSlice bittt_node_rpmmpmmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Seeds5_checked :
    (listSlice bittt_node_rpmmpmmmpStage1.area.seeds (40,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Seeds_checked : bittt_node_rpmmpmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmmpStage1Seeds0_checked, bittt_node_rpmmpmmmpStage1Seeds1_checked, bittt_node_rpmmpmmmpStage1Seeds2_checked, bittt_node_rpmmpmmmpStage1Seeds3_checked, bittt_node_rpmmpmmmpStage1Seeds4_checked, bittt_node_rpmmpmmmpStage1Seeds5_checked]

def bittt_node_rpmmpmmmpStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (1964367) 20000000))⟩,
    ⟨15, true, ((mkRat (107430853) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨27, true, ((mkRat (36078631) 125000000))⟩,
    ⟨34, true, ((mkRat (48277900911) 56687500000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨17, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (39473527) 40000000))⟩,
    ⟨37, false, ((mkRat (100720699) 125000000))⟩,
    ⟨45, false, ((mkRat (26376102301) 40000000000))⟩,
    ⟨47, false, ((mkRat (9411408847) 10000000000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨147, false, ((mkRat (23690644223) 56687500000))⟩,
    ⟨234, false, ((mkRat (5096665939) 10000000000))⟩,
    ⟨25, true, ((mkRat (77071) 500000))⟩,
    ⟨35, true, ((mkRat (55863) 500000))⟩,
    ⟨245, true, ((mkRat (107547) 1000000))⟩,
    ⟨234, true, ((mkRat (130497) 1000000))⟩,
    ⟨37, true, ((mkRat (25789) 125000))⟩,
    ⟨345, true, ((mkRat (128001) 1000000))⟩,
    ⟨246, true, ((mkRat (113047) 1000000))⟩,
    ⟨346, true, ((mkRat (69083) 500000))⟩,
    ⟨245, true, ((mkRat (21377) 125000))⟩,
    ⟨56, true, ((mkRat (135641) 1000000))⟩,
    ⟨135, true, ((mkRat (133189) 1000000))⟩,
    ⟨157, true, ((mkRat (10637) 50000))⟩,
    ⟨26, false, ((mkRat (793953) 1000000))⟩,
    ⟨45, true, ((mkRat (321641) 1000000))⟩,
    ⟨45, false, ((mkRat (644263) 1000000))⟩,
    ⟨345, true, ((mkRat (108229) 500000))⟩,
    ⟨15, true, ((mkRat (47463) 200000))⟩,
    ⟨457, true, ((mkRat (6079) 25000))⟩,
    ⟨246, true, ((mkRat (24973) 200000))⟩,
    ⟨25, true, ((mkRat (167219) 1000000))⟩,
    ⟨45, false, ((mkRat (604981) 1000000))⟩,
    ⟨145, false, ((mkRat (372617) 1000000))⟩,
    ⟨56, true, ((mkRat (139507) 1000000))⟩,
    ⟨12, true, ((mkRat (248767) 500000))⟩,
    ⟨45, true, ((mkRat (325507) 1000000))⟩,
    ⟨124, true, ((mkRat (62173) 200000))⟩,
    ⟨25, true, ((mkRat (42101) 250000))⟩,
    ⟨35, true, ((mkRat (19439) 125000))⟩,
    ⟨246, true, ((mkRat (132973) 1000000))⟩,
    ⟨346, true, ((mkRat (164193) 1000000))⟩,
    ⟨457, true, ((mkRat (244253) 1000000))⟩,
    ⟨467, true, ((mkRat (144231) 1000000))⟩,
    ⟨245, true, ((mkRat (173979) 1000000))⟩,
    ⟨56, true, ((mkRat (145557) 1000000))⟩,
    ⟨356, true, ((mkRat (106847) 1000000))⟩,
    ⟨26, false, ((mkRat (774027) 1000000))⟩,
    ⟨36, false, ((mkRat (364823) 500000))⟩,
    ⟨45, true, ((mkRat (331557) 1000000))⟩,
    ⟨45, false, ((mkRat (37743) 62500))⟩,
    ⟨25, false, ((mkRat (7726) 15625))⟩,
    ⟨345, true, ((mkRat (8979) 40000))⟩,
    ⟨15, true, ((mkRat (248647) 1000000))⟩,
    ⟨457, true, ((mkRat (125811) 500000))⟩,
    ⟨26, false, ((mkRat (153629) 200000))⟩,
    ⟨246, true, ((mkRat (13367) 100000))⟩,
    ⟨25, true, ((mkRat (8513) 50000))⟩,
    ⟨35, true, ((mkRat (156839) 1000000))⟩,
    ⟨45, false, ((mkRat (596519) 1000000))⟩,
    ⟨12, true, ((mkRat (511907) 1000000))⟩,
    ⟨124, true, ((mkRat (31967) 100000))⟩,
    ⟨346, true, ((mkRat (41943) 250000))⟩,
    ⟨467, true, ((mkRat (73713) 500000))⟩,
    ⟨245, true, ((mkRat (87399) 500000))⟩,
    ⟨56, true, ((mkRat (74401) 500000))⟩,
    ⟨356, true, ((mkRat (10727) 100000))⟩,
    ⟨36, false, ((mkRat (726067) 1000000))⟩,
    ⟨45, true, ((mkRat (167401) 500000))⟩,
    ⟨25, false, ((mkRat (613) 1250))⟩,
    ⟨345, true, ((mkRat (226069) 1000000))⟩,
    ⟨15, true, ((mkRat (251061) 1000000))⟩,
    ⟨457, true, ((mkRat (127571) 500000))⟩,
    ⟨26, false, ((mkRat (764647) 1000000))⟩,
    ⟨246, true, ((mkRat (135449) 1000000))⟩,
    ⟨25, true, ((mkRat (34251) 200000))⟩,
    ⟨35, true, ((mkRat (3151) 20000))⟩,
    ⟨45, false, ((mkRat (592999) 1000000))⟩,
    ⟨12, true, ((mkRat (128829) 250000))⟩,
    ⟨124, true, ((mkRat (321449) 1000000))⟩,
    ⟨346, true, ((mkRat (84509) 500000))⟩,
    ⟨467, true, ((mkRat (148853) 1000000))⟩,
    ⟨245, true, ((mkRat (43741) 250000))⟩,
    ⟨56, true, ((mkRat (149859) 1000000))⟩,
    ⟨356, true, ((mkRat (6713) 62500))⟩,
    ⟨36, false, ((mkRat (724821) 1000000))⟩,
    ⟨45, true, ((mkRat (335859) 1000000))⟩,
    ⟨25, false, ((mkRat (489177) 1000000))⟩,
    ⟨345, true, ((mkRat (113417) 500000))⟩,
    ⟨15, true, ((mkRat (403) 1600))⟩,
    ⟨457, true, ((mkRat (8017) 31250))⟩,
    ⟨26, false, ((mkRat (381529) 500000))⟩,
    ⟨246, true, ((mkRat (136279) 1000000))⟩,
    ⟨25, true, ((mkRat (171579) 1000000))⟩,
    ⟨35, true, ((mkRat (78891) 500000))⟩,
    ⟨45, false, ((mkRat (591597) 1000000))⟩,
    ⟨12, true, ((mkRat (258227) 500000))⟩,
    ⟨124, true, ((mkRat (322279) 1000000))⟩,
    ⟨346, true, ((mkRat (169539) 1000000))⟩,
    ⟨467, true, ((mkRat (149427) 1000000))⟩,
    ⟨245, true, ((mkRat (175041) 1000000))⟩,
    ⟨56, true, ((mkRat (2347) 15625))⟩,
    ⟨356, true, ((mkRat (53727) 500000))⟩,
    ⟨36, false, ((mkRat (7243) 10000))⟩,
    ⟨45, true, ((mkRat (21013) 62500))⟩,
    ⟨25, false, ((mkRat (488751) 1000000))⟩,
    ⟨345, true, ((mkRat (7099) 31250))⟩,
    ⟨15, true, ((mkRat (15759) 62500))⟩,
    ⟨457, true, ((mkRat (4017) 15625))⟩,
    ⟨26, false, ((mkRat (76243) 100000))⟩,
    ⟨246, true, ((mkRat (68307) 500000))⟩,
    ⟨25, true, ((mkRat (85843) 500000))⟩,
    ⟨35, true, ((mkRat (78929) 500000))⟩,
    ⟨45, false, ((mkRat (591053) 1000000))⟩,
    ⟨12, true, ((mkRat (51683) 100000))⟩,
    ⟨124, true, ((mkRat (161307) 500000))⟩,
    ⟨346, true, ((mkRat (169747) 1000000))⟩,
    ⟨467, true, ((mkRat (2993) 20000))⟩,
    ⟨245, true, ((mkRat (5471) 31250))⟩,
    ⟨56, true, ((mkRat (150323) 1000000))⟩,
    ⟨356, true, ((mkRat (107469) 1000000))⟩,
    ⟨36, false, ((mkRat (181023) 250000))⟩,
    ⟨45, true, ((mkRat (336323) 1000000))⟩,
    ⟨25, false, ((mkRat (97721) 200000))⟩,
    ⟨345, true, ((mkRat (2273) 10000))⟩,
    ⟨15, true, ((mkRat (31529) 125000))⟩,
    ⟨457, true, ((mkRat (51459) 200000))⟩,
    ⟨26, false, ((mkRat (190547) 250000))⟩,
    ⟨246, true, ((mkRat (27349) 200000))⟩,
    ⟨25, true, ((mkRat (171721) 1000000))⟩,
    ⟨35, true, ((mkRat (157883) 1000000))⟩,
    ⟨45, false, ((mkRat (295423) 500000))⟩,
    ⟨12, true, ((mkRat (516953) 1000000))⟩,
    ⟨124, true, ((mkRat (64549) 200000))⟩,
    ⟨346, true, ((mkRat (42457) 250000))⟩,
    ⟨467, true, ((mkRat (29947) 200000))⟩,
    ⟨245, true, ((mkRat (43771) 250000))⟩,
    ⟨56, true, ((mkRat (150361) 1000000))⟩,
    ⟨356, true, ((mkRat (53737) 500000))⟩,
    ⟨36, false, ((mkRat (724011) 1000000))⟩,
    ⟨45, true, ((mkRat (336361) 1000000))⟩,
    ⟨25, false, ((mkRat (97711) 200000))⟩,
    ⟨345, true, ((mkRat (227351) 1000000))⟩,
    ⟨15, true, ((mkRat (252261) 1000000))⟩,
    ⟨457, true, ((mkRat (64343) 250000))⟩,
    ⟨26, false, ((mkRat (762097) 1000000))⟩,
    ⟨246, true, ((mkRat (27359) 200000))⟩,
    ⟨25, true, ((mkRat (171733) 1000000))⟩,
    ⟨35, true, ((mkRat (39473) 250000))⟩,
    ⟨45, false, ((mkRat (590769) 1000000))⟩,
    ⟨12, true, ((mkRat (258497) 500000))⟩,
    ⟨124, true, ((mkRat (64559) 200000))⟩,
    ⟨346, true, ((mkRat (84929) 500000))⟩,
    ⟨467, true, ((mkRat (74883) 500000))⟩,
    ⟨245, true, ((mkRat (175089) 1000000))⟩,
    ⟨56, true, ((mkRat (75187) 500000))⟩,
    ⟨356, true, ((mkRat (4299) 40000))⟩,
    ⟨36, false, ((mkRat (723981) 1000000))⟩,
    ⟨45, true, ((mkRat (168187) 500000))⟩,
    ⟨25, false, ((mkRat (488537) 1000000))⟩,
    ⟨345, true, ((mkRat (22737) 100000))⟩,
    ⟨15, true, ((mkRat (252271) 1000000))⟩,
    ⟨457, true, ((mkRat (1287) 5000))⟩,
    ⟨26, false, ((mkRat (762063) 1000000))⟩,
    ⟨246, true, ((mkRat (136813) 1000000))⟩,
    ⟨25, true, ((mkRat (171737) 1000000))⟩,
    ⟨35, true, ((mkRat (78947) 500000))⟩,
    ⟨45, false, ((mkRat (590741) 1000000))⟩,
    ⟨145, false, ((mkRat (186191) 500000))⟩,
    ⟨12, true, ((mkRat (32313) 62500))⟩,
    ⟨124, true, ((mkRat (322813) 1000000))⟩,
    ⟨346, true, ((mkRat (169869) 1000000))⟩,
    ⟨467, true, ((mkRat (74889) 500000))⟩,
    ⟨245, true, ((mkRat (175091) 1000000))⟩,
    ⟨56, true, ((mkRat (75189) 500000))⟩,
    ⟨356, true, ((mkRat (26869) 250000))⟩,
    ⟨36, false, ((mkRat (72397) 100000))⟩,
    ⟨45, true, ((mkRat (168189) 500000))⟩,
    ⟨345, true, ((mkRat (227377) 1000000))⟩,
    ⟨15, true, ((mkRat (126137) 500000))⟩,
    ⟨457, true, ((mkRat (25741) 100000))⟩,
    ⟨25, true, ((mkRat (85869) 500000))⟩,
    ⟨35, true, ((mkRat (31579) 200000))⟩,
    ⟨45, false, ((mkRat (590731) 1000000))⟩,
    ⟨12, true, ((mkRat (129253) 250000))⟩,
    ⟨246, true, ((mkRat (68411) 500000))⟩,
    ⟨346, true, ((mkRat (169873) 1000000))⟩,
    ⟨467, true, ((mkRat (74891) 500000))⟩,
    ⟨56, true, ((mkRat (150379) 1000000))⟩,
    ⟨26, true, ((mkRat (415117) 1000000))⟩,
    ⟨36, false, ((mkRat (361983) 500000))⟩,
    ⟨45, true, ((mkRat (336379) 1000000))⟩,
    ⟨457, true, ((mkRat (128707) 500000))⟩,
    ⟨15, false, ((mkRat (667437) 1000000))⟩,
    ⟨35, true, ((mkRat (19737) 125000))⟩,
    ⟨16, false, ((mkRat (434563) 1000000))⟩,
    ⟨36, true, ((mkRat (93009) 200000))⟩]
theorem bittt_node_rpmmpmmmpStage1Records_eq : bittt_node_rpmmpmmmpStage1Records = bittt_node_rpmmpmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmmpStage1Area0_checked :
    bittt_node_rpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Area1_checked :
    bittt_node_rpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Area2_checked :
    bittt_node_rpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Area3_checked :
    bittt_node_rpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Area4_checked :
    bittt_node_rpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Area5_checked :
    bittt_node_rpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Area6_checked :
    bittt_node_rpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Area7_checked :
    bittt_node_rpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Area8_checked :
    bittt_node_rpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Area9_checked :
    bittt_node_rpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Area10_checked :
    bittt_node_rpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Area11_checked :
    bittt_node_rpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Area12_checked :
    bittt_node_rpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Area13_checked :
    bittt_node_rpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Area14_checked :
    bittt_node_rpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Area15_checked :
    bittt_node_rpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records (180,5) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Area_checked :
    bittt_node_rpmmpmmmpStage1.area.check .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 5)] bittt_node_rpmmpmmmpStage1Records_eq (by decide +kernel) bittt_node_rpmmpmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmmpStage1Area0_checked, bittt_node_rpmmpmmmpStage1Area1_checked, bittt_node_rpmmpmmmpStage1Area2_checked, bittt_node_rpmmpmmmpStage1Area3_checked, bittt_node_rpmmpmmmpStage1Area4_checked, bittt_node_rpmmpmmmpStage1Area5_checked, bittt_node_rpmmpmmmpStage1Area6_checked, bittt_node_rpmmpmmmpStage1Area7_checked, bittt_node_rpmmpmmmpStage1Area8_checked, bittt_node_rpmmpmmmpStage1Area9_checked, bittt_node_rpmmpmmmpStage1Area10_checked, bittt_node_rpmmpmmmpStage1Area11_checked, bittt_node_rpmmpmmmpStage1Area12_checked, bittt_node_rpmmpmmmpStage1Area13_checked, bittt_node_rpmmpmmmpStage1Area14_checked, bittt_node_rpmmpmmmpStage1Area15_checked]

theorem bittt_node_rpmmpmmmpStage1Factors0_checked :
    (listSlice bittt_node_rpmmpmmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Factors1_checked :
    (listSlice bittt_node_rpmmpmmmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Factors2_checked :
    (listSlice bittt_node_rpmmpmmmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Factors3_checked :
    (listSlice bittt_node_rpmmpmmmpStage1.coordinate.factors (24,2)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Factors_checked : bittt_node_rpmmpmmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmmpStage1Factors0_checked, bittt_node_rpmmpmmmpStage1Factors1_checked, bittt_node_rpmmpmmmpStage1Factors2_checked, bittt_node_rpmmpmmmpStage1Factors3_checked]

def bittt_node_rpmmpmmmpStage1CutData1 : List Cut := (bittt_node_rpmmpmmmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmmpStage1CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (199253) 200000)), ((mkRat (93) 1000), (mkRat (92161) 250000)), ((mkRat (5661) 40000), (mkRat (91249) 226750)), ((mkRat (309599) 1000000), (mkRat (690787) 1000000)), ((mkRat (221759) 1000000), (mkRat (52597) 100000)), ((mkRat (28887) 200000), (mkRat (66139) 100000)), ((mkRat (90913) 250000), (mkRat (907) 1000)), ((mkRat (752859) 1000000), 1), ((mkRat (208997) 500000), (mkRat (218843) 250000)), ((mkRat (112283) 250000), (mkRat (881131) 1000000)), ((mkRat (79141) 125000), 1), ((mkRat (93977) 200000), (mkRat (881131) 1000000)), ((mkRat (326919) 1000000), (mkRat (845687) 1000000))]
theorem bittt_node_rpmmpmmmpStage1Cut1_checked : fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1CutData1 = some bittt_node_rpmmpmmmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1CutData2 : List Cut := (bittt_node_rpmmpmmmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmmpStage1CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (199253) 200000)), ((mkRat (93) 1000), (mkRat (92161) 250000)), ((mkRat (18583) 125000), (mkRat (91249) 226750)), ((mkRat (309599) 1000000), (mkRat (136467) 200000)), ((mkRat (221759) 1000000), (mkRat (519543) 1000000)), ((mkRat (28887) 200000), (mkRat (66139) 100000)), ((mkRat (416673) 1000000), (mkRat (907) 1000)), ((mkRat (752859) 1000000), 1), ((mkRat (208997) 500000), (mkRat (437129) 500000)), ((mkRat (112283) 250000), (mkRat (881131) 1000000)), ((mkRat (79141) 125000), 1), ((mkRat (93977) 200000), (mkRat (881131) 1000000)), ((mkRat (326919) 1000000), (mkRat (845687) 1000000))]
theorem bittt_node_rpmmpmmmpStage1Cut2_checked : fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1CutBox1 bittt_node_rpmmpmmmpStage1CutData2 = some bittt_node_rpmmpmmmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1CutData3 : List Cut := (bittt_node_rpmmpmmmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmmpStage1CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (199253) 200000)), ((mkRat (93) 1000), (mkRat (92161) 250000)), ((mkRat (18583) 125000), (mkRat (91249) 226750)), ((mkRat (309599) 1000000), (mkRat (136467) 200000)), ((mkRat (221759) 1000000), (mkRat (519543) 1000000)), ((mkRat (28887) 200000), (mkRat (603033) 1000000)), ((mkRat (416673) 1000000), (mkRat (907) 1000)), ((mkRat (752859) 1000000), 1), ((mkRat (208997) 500000), (mkRat (437129) 500000)), ((mkRat (112283) 250000), (mkRat (881131) 1000000)), ((mkRat (79141) 125000), 1), ((mkRat (93977) 200000), (mkRat (440481) 500000)), ((mkRat (329061) 1000000), (mkRat (210829) 250000))]
theorem bittt_node_rpmmpmmmpStage1Cut3_checked : fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1CutBox2 bittt_node_rpmmpmmmpStage1CutData3 = some bittt_node_rpmmpmmmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1CutData4 : List Cut := (bittt_node_rpmmpmmmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmmpStage1CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (199253) 200000)), ((mkRat (93) 1000), (mkRat (92161) 250000)), ((mkRat (18583) 125000), (mkRat (91249) 226750)), ((mkRat (184673) 500000), (mkRat (674267) 1000000)), ((mkRat (30923) 125000), (mkRat (519543) 1000000)), ((mkRat (2421) 15625), (mkRat (603033) 1000000)), ((mkRat (239727) 500000), (mkRat (907) 1000)), ((mkRat (752859) 1000000), 1), ((mkRat (208997) 500000), (mkRat (437129) 500000)), ((mkRat (112283) 250000), (mkRat (881131) 1000000)), ((mkRat (79141) 125000), 1), ((mkRat (93977) 200000), (mkRat (440481) 500000)), ((mkRat (329061) 1000000), (mkRat (210829) 250000))]
theorem bittt_node_rpmmpmmmpStage1Cut4_checked : fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1CutBox3 bittt_node_rpmmpmmmpStage1CutData4 = some bittt_node_rpmmpmmmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1CutData5 : List Cut := (bittt_node_rpmmpmmmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmmmpStage1CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (199253) 200000)), ((mkRat (23337) 250000), (mkRat (363349) 1000000)), ((mkRat (18583) 125000), (mkRat (91249) 226750)), ((mkRat (184673) 500000), (mkRat (674267) 1000000)), ((mkRat (30923) 125000), (mkRat (519543) 1000000)), ((mkRat (2421) 15625), (mkRat (574723) 1000000)), ((mkRat (239727) 500000), (mkRat (907) 1000)), ((mkRat (752859) 1000000), 1), ((mkRat (208997) 500000), (mkRat (437129) 500000)), ((mkRat (112283) 250000), (mkRat (881131) 1000000)), ((mkRat (637963) 1000000), 1), ((mkRat (123077) 250000), (mkRat (440481) 500000)), ((mkRat (329061) 1000000), (mkRat (210829) 250000))]
theorem bittt_node_rpmmpmmmpStage1Cut5_checked : fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1CutBox4 bittt_node_rpmmpmmmpStage1CutData5 = some bittt_node_rpmmpmmmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1CutData6 : List Cut := (bittt_node_rpmmpmmmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmmmpStage1CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (991401) 1000000)), ((mkRat (23337) 250000), (mkRat (363349) 1000000)), ((mkRat (18583) 125000), (mkRat (91249) 226750)), ((mkRat (184673) 500000), (mkRat (674267) 1000000)), ((mkRat (30923) 125000), (mkRat (519543) 1000000)), ((mkRat (2421) 15625), (mkRat (574723) 1000000)), ((mkRat (239727) 500000), (mkRat (907) 1000)), ((mkRat (37807) 50000), 1), ((mkRat (105267) 250000), (mkRat (437129) 500000)), ((mkRat (456389) 1000000), (mkRat (880909) 1000000)), ((mkRat (637963) 1000000), 1), ((mkRat (123077) 250000), (mkRat (440481) 500000)), ((mkRat (329061) 1000000), (mkRat (210829) 250000))]
theorem bittt_node_rpmmpmmmpStage1Cut6_checked : fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1CutBox5 bittt_node_rpmmpmmmpStage1CutData6 = some bittt_node_rpmmpmmmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1CutData7 : List Cut := (bittt_node_rpmmpmmmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmmmpStage1CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (991401) 1000000)), ((mkRat (23337) 250000), (mkRat (363349) 1000000)), ((mkRat (177193) 1000000), (mkRat (91249) 226750)), ((mkRat (184673) 500000), (mkRat (130629) 200000)), ((mkRat (30923) 125000), (mkRat (497347) 1000000)), ((mkRat (2421) 15625), (mkRat (574723) 1000000)), ((mkRat (239727) 500000), (mkRat (907) 1000)), ((mkRat (37807) 50000), 1), ((mkRat (105267) 250000), (mkRat (436497) 500000)), ((mkRat (456389) 1000000), (mkRat (880909) 1000000)), ((mkRat (637963) 1000000), 1), ((mkRat (123077) 250000), (mkRat (220179) 250000)), ((mkRat (329061) 1000000), (mkRat (210829) 250000))]
theorem bittt_node_rpmmpmmmpStage1Cut7_checked : fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1CutBox6 bittt_node_rpmmpmmmpStage1CutData7 = some bittt_node_rpmmpmmmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1CutData8 : List Cut := (bittt_node_rpmmpmmmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmmmpStage1CutBox8 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (991401) 1000000)), ((mkRat (23337) 250000), (mkRat (363349) 1000000)), ((mkRat (177193) 1000000), (mkRat (91249) 226750)), ((mkRat (380213) 1000000), (mkRat (130629) 200000)), ((mkRat (30923) 125000), (mkRat (497347) 1000000)), ((mkRat (2421) 15625), (mkRat (48507) 100000)), ((mkRat (239727) 500000), (mkRat (907) 1000)), ((mkRat (37807) 50000), 1), ((mkRat (105267) 250000), (mkRat (436497) 500000)), ((mkRat (456389) 1000000), (mkRat (880909) 1000000)), ((mkRat (637963) 1000000), 1), ((mkRat (123077) 250000), (mkRat (875727) 1000000)), ((mkRat (168907) 500000), (mkRat (838333) 1000000))]
theorem bittt_node_rpmmpmmmpStage1Cut8_checked : fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1CutBox7 bittt_node_rpmmpmmmpStage1CutData8 = some bittt_node_rpmmpmmmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1CutData9 : List Cut := (bittt_node_rpmmpmmmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmmmpStage1CutBox9 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (991401) 1000000)), ((mkRat (23337) 250000), (mkRat (13651) 40000)), ((mkRat (177193) 1000000), (mkRat (91249) 226750)), ((mkRat (380213) 1000000), (mkRat (130629) 200000)), ((mkRat (50619) 200000), (mkRat (497347) 1000000)), ((mkRat (35591) 200000), (mkRat (48507) 100000)), ((mkRat (60207) 125000), (mkRat (112527) 125000)), ((mkRat (37807) 50000), 1), ((mkRat (105267) 250000), (mkRat (436497) 500000)), ((mkRat (456389) 1000000), (mkRat (880909) 1000000)), ((mkRat (637963) 1000000), 1), ((mkRat (123077) 250000), (mkRat (875727) 1000000)), ((mkRat (168907) 500000), (mkRat (838333) 1000000))]
theorem bittt_node_rpmmpmmmpStage1Cut9_checked : fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1CutBox8 bittt_node_rpmmpmmmpStage1CutData9 = some bittt_node_rpmmpmmmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1CutData10 : List Cut := (bittt_node_rpmmpmmmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmmmpStage1CutBox10 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (991401) 1000000)), ((mkRat (46903) 500000), (mkRat (13651) 40000)), ((mkRat (177193) 1000000), (mkRat (25137) 62500)), ((mkRat (380213) 1000000), (mkRat (130629) 200000)), ((mkRat (50619) 200000), (mkRat (497347) 1000000)), ((mkRat (35591) 200000), (mkRat (48507) 100000)), ((mkRat (60207) 125000), (mkRat (112527) 125000)), ((mkRat (76861) 100000), 1), ((mkRat (105267) 250000), (mkRat (436497) 500000)), ((mkRat (456389) 1000000), (mkRat (880909) 1000000)), ((mkRat (657423) 1000000), 1), ((mkRat (509173) 1000000), (mkRat (875727) 1000000)), ((mkRat (168907) 500000), (mkRat (838333) 1000000))]
theorem bittt_node_rpmmpmmmpStage1Cut10_checked : fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1CutBox9 bittt_node_rpmmpmmmpStage1CutData10 = some bittt_node_rpmmpmmmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1CutData11 : List Cut := (bittt_node_rpmmpmmmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmmmpStage1CutBox11 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (97361) 100000)), ((mkRat (46903) 500000), (mkRat (13651) 40000)), ((mkRat (177193) 1000000), (mkRat (25137) 62500)), ((mkRat (380213) 1000000), (mkRat (130629) 200000)), ((mkRat (50619) 200000), (mkRat (497347) 1000000)), ((mkRat (35591) 200000), (mkRat (48507) 100000)), ((mkRat (60207) 125000), (mkRat (112527) 125000)), ((mkRat (76861) 100000), 1), ((mkRat (432889) 1000000), (mkRat (173559) 200000)), ((mkRat (242537) 500000), (mkRat (176129) 200000)), ((mkRat (657423) 1000000), 1), ((mkRat (509173) 1000000), (mkRat (875727) 1000000)), ((mkRat (168907) 500000), (mkRat (838333) 1000000))]
theorem bittt_node_rpmmpmmmpStage1Cut11_checked : fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1CutBox10 bittt_node_rpmmpmmmpStage1CutData11 = some bittt_node_rpmmpmmmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1CutData12 : List Cut := (bittt_node_rpmmpmmmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmmmpStage1CutBox12 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (97361) 100000)), ((mkRat (46903) 500000), (mkRat (13651) 40000)), ((mkRat (602) 3125), (mkRat (25137) 62500)), ((mkRat (380213) 1000000), (mkRat (126839) 200000)), ((mkRat (50619) 200000), (mkRat (482817) 1000000)), ((mkRat (35591) 200000), (mkRat (48507) 100000)), ((mkRat (60207) 125000), (mkRat (112527) 125000)), ((mkRat (76861) 100000), 1), ((mkRat (432889) 1000000), (mkRat (173559) 200000)), ((mkRat (242537) 500000), (mkRat (176129) 200000)), ((mkRat (657423) 1000000), 1), ((mkRat (509173) 1000000), (mkRat (875727) 1000000)), ((mkRat (174241) 500000), (mkRat (416489) 500000))]
theorem bittt_node_rpmmpmmmpStage1Cut12_checked : fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1CutBox11 bittt_node_rpmmpmmmpStage1CutData12 = some bittt_node_rpmmpmmmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1CutData13 : List Cut := (bittt_node_rpmmpmmmpStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmmmpStage1CutBox13 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (97361) 100000)), ((mkRat (46903) 500000), (mkRat (13651) 40000)), ((mkRat (602) 3125), (mkRat (25137) 62500)), ((mkRat (77027) 200000), (mkRat (126839) 200000)), ((mkRat (6493) 25000), (mkRat (482817) 1000000)), ((mkRat (92893) 500000), (mkRat (227683) 500000)), ((mkRat (60207) 125000), (mkRat (112527) 125000)), ((mkRat (76861) 100000), 1), ((mkRat (432889) 1000000), (mkRat (173559) 200000)), ((mkRat (242537) 500000), (mkRat (176129) 200000)), ((mkRat (657423) 1000000), 1), ((mkRat (509173) 1000000), (mkRat (86383) 100000)), ((mkRat (174241) 500000), (mkRat (416489) 500000))]
theorem bittt_node_rpmmpmmmpStage1Cut13_checked : fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1CutBox12 bittt_node_rpmmpmmmpStage1CutData13 = some bittt_node_rpmmpmmmpStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1CutData14 : List Cut := (bittt_node_rpmmpmmmpStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmmpmmmpStage1CutBox14 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (97361) 100000)), ((mkRat (46903) 500000), (mkRat (10271) 31250)), ((mkRat (602) 3125), (mkRat (40189) 100000)), ((mkRat (77027) 200000), (mkRat (126839) 200000)), ((mkRat (6493) 25000), (mkRat (482817) 1000000)), ((mkRat (92893) 500000), (mkRat (227683) 500000)), ((mkRat (60309) 125000), (mkRat (219843) 250000)), ((mkRat (76861) 100000), 1), ((mkRat (432889) 1000000), (mkRat (173559) 200000)), ((mkRat (242537) 500000), (mkRat (176129) 200000)), ((mkRat (657423) 1000000), 1), ((mkRat (523631) 1000000), (mkRat (86383) 100000)), ((mkRat (174241) 500000), (mkRat (416489) 500000))]
theorem bittt_node_rpmmpmmmpStage1Cut14_checked : fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1CutBox13 bittt_node_rpmmpmmmpStage1CutData14 = some bittt_node_rpmmpmmmpStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmmpmmmpStage1CutData15 : List Cut := (bittt_node_rpmmpmmmpStage1.coordinate.updates.drop 70).take 1
def bittt_node_rpmmpmmmpStage1CutBox15 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (97361) 100000)), ((mkRat (46903) 500000), (mkRat (10271) 31250)), ((mkRat (602) 3125), (mkRat (40189) 100000)), ((mkRat (77027) 200000), (mkRat (126839) 200000)), ((mkRat (6493) 25000), (mkRat (482817) 1000000)), ((mkRat (92893) 500000), (mkRat (227683) 500000)), ((mkRat (60309) 125000), (mkRat (219843) 250000)), ((mkRat (76861) 100000), 1), ((mkRat (432889) 1000000), (mkRat (173559) 200000)), ((mkRat (242537) 500000), (mkRat (176129) 200000)), ((mkRat (669483) 1000000), 1), ((mkRat (523631) 1000000), (mkRat (86383) 100000)), ((mkRat (174241) 500000), (mkRat (416489) 500000))]
theorem bittt_node_rpmmpmmmpStage1Cut15_checked : fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1CutBox14 bittt_node_rpmmpmmmpStage1CutData15 = some bittt_node_rpmmpmmmpStage1CutBox15 := by
  decide +kernel

theorem bittt_node_rpmmpmmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1.coordinate.updates = some bittt_node_rpmmpmmmpStage1.coordinate.final := by
  let chunks := bittt_node_rpmmpmmmpStage1CutData1 ++ (bittt_node_rpmmpmmmpStage1CutData2 ++ (bittt_node_rpmmpmmmpStage1CutData3 ++ (bittt_node_rpmmpmmmpStage1CutData4 ++ (bittt_node_rpmmpmmmpStage1CutData5 ++ (bittt_node_rpmmpmmmpStage1CutData6 ++ (bittt_node_rpmmpmmmpStage1CutData7 ++ (bittt_node_rpmmpmmmpStage1CutData8 ++ (bittt_node_rpmmpmmmpStage1CutData9 ++ (bittt_node_rpmmpmmmpStage1CutData10 ++ (bittt_node_rpmmpmmmpStage1CutData11 ++ (bittt_node_rpmmpmmmpStage1CutData12 ++ (bittt_node_rpmmpmmmpStage1CutData13 ++ (bittt_node_rpmmpmmmpStage1CutData14 ++ (bittt_node_rpmmpmmmpStage1CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmmmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmmpStage1CutBox15 = bittt_node_rpmmpmmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1Input updates = some bittt_node_rpmmpmmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmmpmmmpStage1Cut14_checked (bittt_node_rpmmpmmmpStage1Cut15_checked))))))))))))))))

theorem bittt_node_rpmmpmmmpStage1Coordinate_checked :
    bittt_node_rpmmpmmmpStage1.coordinate.check .bittt bittt_node_rpmmpmmmpStage1Input bittt_node_rpmmpmmmpStage1Facts5 bittt_node_rpmmpmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmmpStage1Factors_checked bittt_node_rpmmpmmmpStage1Cuts_checked

theorem bittt_node_rpmmpmmmpStage1_checked : bittt_node_rpmmpmmmpStage1.check .bittt bittt_node_rpmmpmmmpStage1Input (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmmpStage1Signs_checked bittt_node_rpmmpmmmpStage1Area_checked (bittt_node_rpmmpmmmpStage1Records_eq ▸ bittt_node_rpmmpmmmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
