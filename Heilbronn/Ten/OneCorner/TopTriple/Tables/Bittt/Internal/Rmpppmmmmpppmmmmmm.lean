module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppmmmmpppmmmmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmpppmmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (884674861) 25000000000)),
    .box (0, 4, 6) false ((mkRat (-1232369149) 10000000000)),
    .box (0, 4, 9) false ((mkRat (-1975759347) 20000000000)),
    .box (1, 5, 8) true ((mkRat (24176036173) 500000000000)),
    .box (1, 6, 8) true ((mkRat (12510265503) 500000000000)),
    .box (2, 5, 7) false ((mkRat (42025850897) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (14752887619) 500000000000)),
    .box (4, 5, 7) true ((mkRat (3305495007) 40000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 5, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 1, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (4988) 15625))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (8780532341) 10000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (467982901893) 500000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (487437) 500000))),
    (.cap (0, 1, 4) false .box, ((mkRat (5931620853) 20000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (487437) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (42968058987) 50000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (960089) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (846511431389) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (123845113637) 125000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (185932430273) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (240335359381) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (3166928243) 3906250000))),
    (.cap (1, 2, 7) true .box, ((mkRat (7383829663) 7812500000))),
    (.cap (1, 5, 7) true .box, ((mkRat (336468298201) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (48155907771) 62500000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (74229717991) 125000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (219532869661) 250000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (393061) 500000))),
    (.cap (2, 5, 7) false .box, ((mkRat (96277110477) 125000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (177494598979) 250000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (385571121859) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (63865378227) 100000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [70, 10, 14], ⟨areaIndex (3, 4, 5), false, ((mkRat (618761) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [78, 40, 46], ⟨areaIndex (4, 6, 7), false, ((mkRat (173033) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [78, 49, 60], ⟨areaIndex (2, 4, 9), false, ((mkRat (173033) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [6, 14, 7, 10, 70], ⟨areaIndex (0, 2, 5), true, ((mkRat (789) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [24, 2, 25, 0, 63], ⟨areaIndex (1, 3, 5), true, ((mkRat (96679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [29, 1, 33, 0, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (105297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [27, 30, 25, 32, 75], ⟨areaIndex (1, 2, 4), true, ((mkRat (108763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 7⟩), [41, 25, 45, 90, 74], ⟨areaIndex (2, 4, 5), true, ((mkRat (20079) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [41, 48, 40, 49, 86], ⟨areaIndex (2, 6, 7), true, ((mkRat (105747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [89, 10, 88, 9, 64], ⟨areaIndex (3, 4, 5), true, ((mkRat (29303) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [93, 11, 53, 9, 71], ⟨areaIndex (3, 4, 6), true, ((mkRat (124453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [51, 1, 33, 9, 73], ⟨areaIndex (1, 3, 4), true, ((mkRat (66363) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [41, 30, 91, 32, 83], ⟨areaIndex (1, 2, 4), true, ((mkRat (57839) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [41, 33, 59, 96, 79], ⟨areaIndex (1, 4, 7), true, ((mkRat (47893) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 6, 9⟩), [41, 62, 92, 60, 85], ⟨areaIndex (2, 7, 9), true, ((mkRat (107459) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [96, 10, 30, 6, 25, 9, 64], ⟨areaIndex (2, 4, 5), true, ((mkRat (125741) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 14, 37, 1, 25, 9, 68], ⟨areaIndex (1, 3, 5), true, ((mkRat (4347) 31250))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 15, 45, 1, 27, 14, 68], ⟨areaIndex (1, 5, 7), true, ((mkRat (6459) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [26, 23, 48, 4, 28, 21, 69], ⟨areaIndex (1, 6, 9), true, ((mkRat (117113) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [40, 22, 47, 15, 42, 21, 69], ⟨areaIndex (4, 6, 8), true, ((mkRat (34387) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [40, 23, 48, 15, 43, 21, 69], ⟨areaIndex (4, 6, 9), true, ((mkRat (117113) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [25, 54, 101, 38, 27, 53, 80], ⟨areaIndex (1, 3, 6), true, ((mkRat (114523) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [100, 16, 10, 33, 2, 51, 64], ⟨areaIndex (4, 5, 8), true, ((mkRat (93041) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [95, 18, 9, 35, 1, 53, 64], ⟨areaIndex (4, 5, 6), true, ((mkRat (105297) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [50, 44, 41, 53, 39, 107, 76], ⟨areaIndex (5, 6, 7), true, ((mkRat (16269) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [25, 87, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (2277) 8000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [107, 14, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (291297) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [106, 14, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (279041) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [48, 26, 102], ⟨areaIndex (1, 2, 9), true, ((mkRat (303113) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [36, 102, 62], ⟨areaIndex (1, 6, 7), true, ((mkRat (303113) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [38, 40, 94], ⟨areaIndex (2, 3, 4), true, ((mkRat (310453) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [40, 47, 103], ⟨areaIndex (2, 4, 8), true, ((mkRat (80887) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [40, 48, 104], ⟨areaIndex (2, 4, 9), true, ((mkRat (303113) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [60, 104, 62], ⟨areaIndex (4, 6, 7), true, ((mkRat (303113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [63, 25, 87, 2, 9, 95, 114], ⟨areaIndex (3, 4, 5), true, ((mkRat (224443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [63, 25, 87, 2, 110, 31, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (112703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [63, 25, 87, 2, 17, 34, 116], ⟨areaIndex (4, 5, 9), true, ((mkRat (66179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [64, 100, 10, 2, 111, 33, 51], ⟨areaIndex (4, 5, 8), true, ((mkRat (137289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [64, 105, 11, 3, 1, 70], ⟨areaIndex (0, 4, 6), false, ((mkRat (154197) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 4, false⟩, [66, 36, 23, 5, 7, 96, 78], ⟨areaIndex (2, 4, 9), false, ((mkRat (669101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [70, 118, 14, 10, 70], ⟨areaIndex (0, 3, 5), false, ((mkRat (336659) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [124, 53, 18, 11, 0, 100], ⟨areaIndex (1, 3, 6), true, ((mkRat (115069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [124, 53, 18, 11, 9, 118], ⟨areaIndex (3, 4, 6), true, ((mkRat (76139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [122, 119, 18, 14, 13, 52, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (120189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [74, 98, 36, 112, 33, 115, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (23137) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [77, 53, 44, 38, 96, 95, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (25693) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [77, 53, 44, 38, 115, 51, 121], ⟨areaIndex (4, 6, 8), true, ((mkRat (188651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [77, 53, 44, 38, 116, 52, 120], ⟨areaIndex (4, 6, 9), true, ((mkRat (132069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [78, 117, 92, 40, 25, 30, 101], ⟨areaIndex (1, 5, 6), true, ((mkRat (100251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [78, 60, 98, 116, 109, 1, 4], ⟨areaIndex (0, 1, 9), true, ((mkRat (320747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [78, 60, 98, 116, 25, 30, 101], ⟨areaIndex (1, 5, 9), true, ((mkRat (29159) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 4, 7, false⟩, [79, 130, 47, 40, 78, 59], ⟨areaIndex (4, 6, 7), false, ((mkRat (4121) 6250))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [123, 131, 48, 40, 41, 98], ⟨areaIndex (2, 6, 7), true, ((mkRat (27849) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [123, 131, 48, 40, 39, 50, 57], ⟨areaIndex (3, 6, 7), true, ((mkRat (29713) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [81, 60, 57, 52, 125, 129, 113], ⟨areaIndex (1, 6, 9), true, ((mkRat (209) 1600))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [82, 61, 58, 127, 95, 30, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (9779) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [135, 62, 60, 131, 114, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (12367) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 7, false⟩, [135, 62, 60, 131, 41, 136], ⟨areaIndex (2, 7, 9), true, ((mkRat (113597) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [70, 126, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (745483) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [137, 11, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (76213) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [119, 14, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (298703) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [121, 14, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (323289) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [120, 14, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (159179) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 26, 138], ⟨areaIndex (1, 2, 9), true, ((mkRat (2533) 8000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [38, 40, 126], ⟨areaIndex (2, 3, 4), true, ((mkRat (169139) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 130], ⟨areaIndex (2, 4, 8), true, ((mkRat (374651) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [40, 48, 131], ⟨areaIndex (2, 4, 9), true, ((mkRat (318069) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [44, 136, 108], ⟨areaIndex (2, 5, 7), true, ((mkRat (83637) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 58, 128], ⟨areaIndex (3, 4, 8), true, ((mkRat (60337) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [60, 131, 62], ⟨areaIndex (4, 6, 7), true, ((mkRat (318069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [41, 48, 40, 141, 123], ⟨areaIndex (2, 6, 7), true, ((mkRat (112249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [152, 1, 33, 9, 73], ⟨areaIndex (1, 3, 4), true, ((mkRat (4229) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [41, 30, 99, 97, 83], ⟨areaIndex (1, 2, 4), true, ((mkRat (59959) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [41, 33, 59, 156, 79], ⟨areaIndex (1, 4, 7), true, ((mkRat (3009) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [37, 14, 99, 10, 84], ⟨areaIndex (0, 2, 5), true, ((mkRat (9863) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 6, 9⟩), [41, 62, 154, 60, 135], ⟨areaIndex (2, 7, 9), true, ((mkRat (56859) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [156, 10, 30, 6, 25, 9, 64], ⟨areaIndex (2, 4, 5), true, ((mkRat (63477) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 15, 151, 1, 27, 14, 68], ⟨areaIndex (1, 5, 7), true, ((mkRat (20857) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 132, 9, 125, 14, 142], ⟨areaIndex (1, 3, 5), true, ((mkRat (28807) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [155, 23, 52, 4, 139, 143, 72], ⟨areaIndex (1, 3, 9), true, ((mkRat (111239) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [25, 137, 161, 38, 27, 53, 80], ⟨areaIndex (1, 3, 6), true, ((mkRat (23659) 200000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [50, 44, 41, 53, 39, 119, 76], ⟨areaIndex (5, 6, 7), true, ((mkRat (65523) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [25, 158, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (28463) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [164, 11, 64], ⟨areaIndex (0, 1, 6), false, ((mkRat (763579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [63, 25, 158, 2, 13, 163, 140], ⟨areaIndex (3, 5, 9), true, ((mkRat (129143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [63, 25, 158, 2, 144, 129, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (28617) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [63, 25, 158, 2, 146, 139, 150], ⟨areaIndex (4, 5, 9), true, ((mkRat (141593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [64, 162, 10, 2, 145, 33, 152], ⟨areaIndex (4, 5, 8), true, ((mkRat (36733) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [167, 132, 18, 2, 9, 155, 126], ⟨areaIndex (3, 4, 5), true, ((mkRat (46981) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 4, false⟩, [66, 36, 23, 133, 7, 156, 78], ⟨areaIndex (2, 4, 9), false, ((mkRat (83587) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [70, 172, 14, 10, 70], ⟨areaIndex (0, 3, 5), false, ((mkRat (82857) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [70, 126, 144, 11, 64, 65], ⟨areaIndex (0, 1, 6), false, ((mkRat (761369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [174, 53, 18, 11, 9, 172], ⟨areaIndex (3, 4, 6), true, ((mkRat (3123) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [74, 159, 36, 147, 33, 149, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (60357) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [77, 53, 44, 38, 156, 155, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (25961) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [77, 53, 44, 38, 147, 163, 134], ⟨areaIndex (1, 6, 9), true, ((mkRat (144249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [77, 53, 44, 38, 149, 152, 171], ⟨areaIndex (4, 6, 8), true, ((mkRat (20683) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [77, 53, 44, 38, 150, 52, 170], ⟨areaIndex (4, 6, 9), true, ((mkRat (135857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [78, 153, 154, 40, 25, 30, 161], ⟨areaIndex (1, 5, 6), true, ((mkRat (100821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [78, 60, 159, 150, 166, 1, 4], ⟨areaIndex (0, 1, 9), true, ((mkRat (330983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [78, 60, 159, 150, 25, 30, 161], ⟨areaIndex (1, 5, 9), true, ((mkRat (119751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [173, 181, 48, 40, 41, 159], ⟨areaIndex (2, 6, 7), true, ((mkRat (56167) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [173, 181, 48, 40, 39, 50, 57], ⟨areaIndex (3, 6, 7), true, ((mkRat (29717) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [82, 61, 58, 168, 155, 30, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (12263) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [135, 62, 60, 181, 148, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (25519) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 7, false⟩, [135, 62, 60, 181, 41, 185], ⟨areaIndex (2, 7, 9), true, ((mkRat (11373) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [70, 176, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (741611) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [186, 11, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (76217) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [169, 14, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (75117) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [171, 14, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (83233) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [170, 14, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (327593) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 26, 179], ⟨areaIndex (1, 2, 9), true, ((mkRat (330249) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [38, 40, 176], ⟨areaIndex (2, 3, 4), true, ((mkRat (6843) 20000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 180], ⟨areaIndex (2, 4, 8), true, ((mkRat (39283) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [40, 48, 181], ⟨areaIndex (2, 4, 9), true, ((mkRat (321857) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [44, 185, 165], ⟨areaIndex (2, 5, 7), true, ((mkRat (16819) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 58, 177], ⟨areaIndex (3, 4, 8), true, ((mkRat (153357) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [60, 181, 62], ⟨areaIndex (4, 6, 7), true, ((mkRat (321857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [41, 48, 40, 189, 173], ⟨areaIndex (2, 6, 7), true, ((mkRat (7021) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [200, 1, 33, 9, 73], ⟨areaIndex (1, 3, 4), true, ((mkRat (27181) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [41, 30, 160, 157, 83], ⟨areaIndex (1, 2, 4), true, ((mkRat (120199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [41, 33, 59, 204, 79], ⟨areaIndex (1, 4, 7), true, ((mkRat (96321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [37, 14, 160, 10, 84], ⟨areaIndex (0, 2, 5), true, ((mkRat (99177) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [204, 10, 30, 6, 25, 9, 64], ⟨areaIndex (2, 4, 5), true, ((mkRat (25407) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 15, 199, 1, 27, 14, 68], ⟨areaIndex (1, 5, 7), true, ((mkRat (167033) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 182, 9, 164, 14, 190], ⟨areaIndex (1, 3, 5), true, ((mkRat (145867) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [203, 23, 52, 4, 187, 191, 72], ⟨areaIndex (1, 3, 9), true, ((mkRat (27849) 250000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [25, 186, 208, 38, 27, 53, 80], ⟨areaIndex (1, 3, 6), true, ((mkRat (59159) 500000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [50, 44, 41, 53, 39, 169, 76], ⟨areaIndex (5, 6, 7), true, ((mkRat (131259) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [25, 206, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (285177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [63, 25, 206, 2, 13, 210, 188], ⟨areaIndex (3, 5, 9), true, ((mkRat (129659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [63, 25, 206, 2, 192, 178, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (114763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [63, 25, 206, 2, 194, 187, 198], ⟨areaIndex (4, 5, 9), true, ((mkRat (143139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [64, 209, 10, 2, 193, 33, 200], ⟨areaIndex (4, 5, 8), true, ((mkRat (149287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [175, 182, 18, 2, 9, 203, 176], ⟨areaIndex (3, 4, 5), true, ((mkRat (236653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 4, false⟩, [66, 36, 23, 183, 7, 204, 78], ⟨areaIndex (2, 4, 9), false, ((mkRat (668669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [70, 218, 14, 10, 70], ⟨areaIndex (0, 3, 5), false, ((mkRat (165277) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [70, 176, 192, 11, 64, 65], ⟨areaIndex (0, 1, 6), false, ((mkRat (757559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [220, 53, 18, 11, 9, 218], ⟨areaIndex (3, 4, 6), true, ((mkRat (19601) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [74, 189, 36, 195, 33, 197, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (122503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [77, 53, 44, 38, 204, 203, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (51989) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [77, 53, 44, 38, 195, 210, 184], ⟨areaIndex (1, 6, 9), true, ((mkRat (73489) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [77, 53, 44, 38, 197, 200, 217], ⟨areaIndex (4, 6, 8), true, ((mkRat (106041) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [77, 53, 44, 38, 198, 52, 216], ⟨areaIndex (4, 6, 9), true, ((mkRat (136693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [78, 201, 202, 40, 25, 30, 208], ⟨areaIndex (1, 5, 6), true, ((mkRat (2521) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [78, 60, 189, 198, 213, 1, 4], ⟨areaIndex (0, 1, 9), true, ((mkRat (166817) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [78, 60, 189, 198, 25, 30, 208], ⟨areaIndex (1, 5, 9), true, ((mkRat (60067) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [219, 227, 48, 40, 41, 189], ⟨areaIndex (2, 6, 7), true, ((mkRat (5617) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [219, 227, 48, 40, 39, 50, 57], ⟨areaIndex (3, 6, 7), true, ((mkRat (118869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [82, 61, 58, 214, 203, 30, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (49087) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [135, 62, 60, 227, 196, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (128141) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [70, 222, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (740953) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [232, 11, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (304869) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [215, 14, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (300763) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [217, 14, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (335287) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [216, 14, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (329139) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 26, 225], ⟨areaIndex (1, 2, 9), true, ((mkRat (166489) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [38, 40, 222], ⟨areaIndex (2, 3, 4), true, ((mkRat (42851) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 226], ⟨areaIndex (2, 4, 8), true, ((mkRat (199041) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [40, 48, 227], ⟨areaIndex (2, 4, 9), true, ((mkRat (322693) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [44, 231, 212], ⟨areaIndex (2, 5, 7), true, ((mkRat (336599) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 58, 223], ⟨areaIndex (3, 4, 8), true, ((mkRat (308503) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [60, 227, 62], ⟨areaIndex (4, 6, 7), true, ((mkRat (322693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [245, 1, 33, 9, 73], ⟨areaIndex (1, 3, 4), true, ((mkRat (13611) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [41, 30, 207, 205, 83], ⟨areaIndex (1, 2, 4), true, ((mkRat (60109) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [41, 33, 59, 248, 79], ⟨areaIndex (1, 4, 7), true, ((mkRat (96323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [37, 14, 207, 10, 84], ⟨areaIndex (0, 2, 5), true, ((mkRat (49607) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [248, 10, 30, 6, 25, 9, 64], ⟨areaIndex (2, 4, 5), true, ((mkRat (397) 3125))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 15, 244, 1, 27, 14, 68], ⟨areaIndex (1, 5, 7), true, ((mkRat (33411) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 228, 9, 211, 14, 235], ⟨areaIndex (1, 3, 5), true, ((mkRat (73011) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [247, 23, 52, 4, 233, 236, 72], ⟨areaIndex (1, 3, 9), true, ((mkRat (55719) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [25, 232, 252, 38, 27, 53, 80], ⟨areaIndex (1, 3, 6), true, ((mkRat (118321) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [50, 44, 41, 53, 39, 215, 76], ⟨areaIndex (5, 6, 7), true, ((mkRat (65647) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [251, 250, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (159627) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [63, 25, 250, 2, 13, 254, 234], ⟨areaIndex (3, 5, 9), true, ((mkRat (129747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [63, 25, 250, 2, 237, 224, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (114807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [63, 25, 250, 2, 239, 233, 243], ⟨areaIndex (4, 5, 9), true, ((mkRat (17929) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [64, 253, 10, 2, 238, 33, 245], ⟨areaIndex (4, 5, 8), true, ((mkRat (149849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [221, 228, 18, 2, 9, 247, 222], ⟨areaIndex (3, 4, 5), true, ((mkRat (59353) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 4, false⟩, [66, 36, 23, 229, 257, 248, 78], ⟨areaIndex (2, 4, 9), false, ((mkRat (334333) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [70, 262, 14, 10, 70], ⟨areaIndex (0, 3, 5), false, ((mkRat (660349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [70, 222, 237, 11, 64, 65], ⟨areaIndex (0, 1, 6), false, ((mkRat (756911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [264, 53, 18, 11, 9, 262], ⟨areaIndex (3, 4, 6), true, ((mkRat (19637) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [74, 189, 36, 240, 33, 242, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (123019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [77, 53, 44, 38, 248, 247, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (104013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [77, 53, 44, 38, 240, 254, 230], ⟨areaIndex (1, 6, 9), true, ((mkRat (73747) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [77, 53, 44, 38, 242, 245, 261], ⟨areaIndex (4, 6, 8), true, ((mkRat (21357) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [77, 53, 44, 38, 243, 52, 260], ⟨areaIndex (4, 6, 9), true, ((mkRat (136869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [78, 246, 231, 40, 25, 30, 252], ⟨areaIndex (1, 5, 6), true, ((mkRat (50421) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [78, 60, 189, 243, 25, 30, 252], ⟨areaIndex (1, 5, 9), true, ((mkRat (120213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [263, 271, 48, 40, 41, 189], ⟨areaIndex (2, 6, 7), true, ((mkRat (112341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [82, 61, 58, 258, 247, 30, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (98199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [135, 62, 60, 271, 241, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (64117) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 7, false⟩, [135, 62, 60, 271, 41, 274], ⟨areaIndex (2, 7, 9), true, ((mkRat (113731) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [274, 8, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (298341) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [70, 266, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (148133) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [259, 14, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (300807) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [261, 14, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (335849) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [260, 14, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (41179) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 26, 269], ⟨areaIndex (1, 2, 9), true, ((mkRat (166747) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [38, 40, 266], ⟨areaIndex (2, 3, 4), true, ((mkRat (42887) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 270], ⟨areaIndex (2, 4, 8), true, ((mkRat (39957) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [40, 48, 271], ⟨areaIndex (2, 4, 9), true, ((mkRat (322869) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [44, 274, 256], ⟨areaIndex (2, 5, 7), true, ((mkRat (67327) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 58, 267], ⟨areaIndex (3, 4, 8), true, ((mkRat (309019) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [60, 271, 62], ⟨areaIndex (4, 6, 7), true, ((mkRat (322869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [288, 1, 33, 9, 73], ⟨areaIndex (1, 3, 4), true, ((mkRat (13617) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [41, 30, 251, 249, 83], ⟨areaIndex (1, 2, 4), true, ((mkRat (120219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [37, 14, 251, 10, 84], ⟨areaIndex (0, 2, 5), true, ((mkRat (6201) 62500))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [291, 10, 30, 6, 25, 9, 64], ⟨areaIndex (2, 4, 5), true, ((mkRat (127041) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 15, 287, 1, 27, 14, 68], ⟨areaIndex (1, 5, 7), true, ((mkRat (83529) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 272, 9, 255, 14, 279], ⟨areaIndex (1, 3, 5), true, ((mkRat (146081) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [290, 23, 52, 4, 275, 236, 72], ⟨areaIndex (1, 3, 9), true, ((mkRat (27863) 250000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [50, 44, 41, 53, 39, 259, 76], ⟨areaIndex (5, 6, 7), true, ((mkRat (1313) 10000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [44, 274, 297], ⟨areaIndex (2, 5, 7), true, ((mkRat (336641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [63, 25, 292, 2, 13, 296, 276], ⟨areaIndex (3, 5, 9), true, ((mkRat (129767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [63, 25, 292, 2, 280, 268, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (22963) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [63, 25, 292, 2, 282, 275, 286], ⟨areaIndex (4, 5, 9), true, ((mkRat (71749) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [64, 295, 10, 2, 281, 33, 288], ⟨areaIndex (4, 5, 8), true, ((mkRat (149997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [265, 272, 18, 2, 9, 290, 266], ⟨areaIndex (3, 4, 5), true, ((mkRat (237581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [70, 303, 14, 10, 70], ⟨areaIndex (0, 3, 5), false, ((mkRat (33009) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [70, 266, 280, 11, 64, 65], ⟨areaIndex (0, 1, 6), false, ((mkRat (189157) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [304, 53, 18, 11, 0, 295], ⟨areaIndex (1, 3, 6), true, ((mkRat (59171) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [304, 53, 18, 11, 9, 303], ⟨areaIndex (3, 4, 6), true, ((mkRat (3929) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [74, 277, 36, 283, 33, 285, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (61583) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [77, 53, 44, 38, 291, 290, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (104023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [77, 53, 44, 38, 283, 296, 273], ⟨areaIndex (1, 6, 9), true, ((mkRat (147597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [77, 53, 44, 38, 285, 288, 302], ⟨areaIndex (4, 6, 8), true, ((mkRat (106993) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [77, 53, 44, 38, 286, 52, 301], ⟨areaIndex (4, 6, 9), true, ((mkRat (136907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [78, 289, 274, 40, 25, 30, 294], ⟨areaIndex (1, 5, 6), true, ((mkRat (100843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [78, 60, 277, 286, 25, 30, 294], ⟨areaIndex (1, 5, 9), true, ((mkRat (120229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [82, 61, 58, 299, 290, 30, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (49103) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [135, 62, 60, 312, 284, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (5131) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [70, 307, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (740601) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [300, 14, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (60163) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [302, 14, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (335997) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [301, 14, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (164749) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 26, 310], ⟨areaIndex (1, 2, 9), true, ((mkRat (333597) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 311], ⟨areaIndex (2, 4, 8), true, ((mkRat (199993) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [40, 48, 312], ⟨areaIndex (2, 4, 9), true, ((mkRat (322907) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 58, 308], ⟨areaIndex (3, 4, 8), true, ((mkRat (154583) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [324, 1, 33, 9, 73], ⟨areaIndex (1, 3, 4), true, ((mkRat (136187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [41, 30, 293, 249, 83], ⟨areaIndex (1, 2, 4), true, ((mkRat (6011) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 15, 298, 1, 27, 14, 68], ⟨areaIndex (1, 5, 7), true, ((mkRat (167059) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 313, 9, 306, 14, 317], ⟨areaIndex (1, 3, 5), true, ((mkRat (73049) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [325, 23, 52, 4, 315, 236, 72], ⟨areaIndex (1, 3, 9), true, ((mkRat (3483) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [63, 25, 292, 2, 13, 329, 316], ⟨areaIndex (3, 5, 9), true, ((mkRat (64887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [63, 25, 292, 2, 318, 309, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (114817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [63, 25, 292, 2, 320, 315, 323], ⟨areaIndex (4, 5, 9), true, ((mkRat (71757) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [64, 328, 10, 2, 319, 33, 324], ⟨areaIndex (4, 5, 8), true, ((mkRat (150037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [305, 313, 18, 2, 9, 325, 307], ⟨areaIndex (3, 4, 5), true, ((mkRat (5941) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [70, 334, 14, 10, 70], ⟨areaIndex (0, 3, 5), false, ((mkRat (660121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [70, 307, 318, 11, 64, 65], ⟨areaIndex (0, 1, 6), false, ((mkRat (151313) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [335, 53, 18, 11, 0, 328], ⟨areaIndex (1, 3, 6), true, ((mkRat (23671) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [335, 53, 18, 11, 9, 334], ⟨areaIndex (3, 4, 6), true, ((mkRat (78591) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [74, 277, 36, 321, 33, 322, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (123207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [77, 53, 44, 38, 326, 325, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (52013) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [77, 53, 44, 38, 321, 329, 314], ⟨areaIndex (1, 6, 9), true, ((mkRat (147619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [77, 53, 44, 38, 322, 324, 333], ⟨areaIndex (4, 6, 8), true, ((mkRat (107051) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [77, 53, 44, 38, 323, 52, 332], ⟨areaIndex (4, 6, 9), true, ((mkRat (34229) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [78, 60, 277, 323, 25, 30, 327], ⟨areaIndex (1, 5, 9), true, ((mkRat (120233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [82, 61, 58, 330, 325, 30, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (3069) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [70, 338, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (740579) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [331, 14, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (300817) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [333, 14, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (336037) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [332, 14, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (164757) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 26, 341], ⟨areaIndex (1, 2, 9), true, ((mkRat (333619) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 342], ⟨areaIndex (2, 4, 8), true, ((mkRat (200051) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [40, 48, 343], ⟨areaIndex (2, 4, 9), true, ((mkRat (80729) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 58, 339], ⟨areaIndex (3, 4, 8), true, ((mkRat (309207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [353, 1, 33, 9, 73], ⟨areaIndex (1, 3, 4), true, ((mkRat (136191) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 313, 9, 337, 14, 346], ⟨areaIndex (1, 3, 5), true, ((mkRat (146103) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [354, 23, 52, 4, 345, 236, 72], ⟨areaIndex (1, 3, 9), true, ((mkRat (111457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [63, 25, 292, 2, 347, 340, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (57409) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [63, 25, 292, 2, 349, 345, 352], ⟨areaIndex (4, 5, 9), true, ((mkRat (71759) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [64, 355, 10, 2, 348, 33, 353], ⟨areaIndex (4, 5, 8), true, ((mkRat (150049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [336, 313, 18, 2, 9, 354, 338], ⟨areaIndex (3, 4, 5), true, ((mkRat (118827) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [70, 360, 14, 10, 70], ⟨areaIndex (0, 3, 5), false, ((mkRat (660107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [361, 53, 18, 11, 0, 355], ⟨areaIndex (1, 3, 6), true, ((mkRat (59179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [361, 53, 18, 11, 9, 360], ⟨areaIndex (3, 4, 6), true, ((mkRat (157187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [74, 277, 36, 350, 33, 351, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (61609) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [77, 53, 44, 38, 350, 356, 344], ⟨areaIndex (1, 6, 9), true, ((mkRat (147623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [77, 53, 44, 38, 351, 353, 359], ⟨areaIndex (4, 6, 8), true, ((mkRat (107067) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [77, 53, 44, 38, 352, 52, 358], ⟨areaIndex (4, 6, 9), true, ((mkRat (68459) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [70, 363, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (370287) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [357, 14, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (150409) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [359, 14, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (336049) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [358, 14, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (164759) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 26, 365], ⟨areaIndex (1, 2, 9), true, ((mkRat (333623) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 366], ⟨areaIndex (2, 4, 8), true, ((mkRat (200067) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [40, 48, 367], ⟨areaIndex (2, 4, 9), true, ((mkRat (161459) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 58, 364], ⟨areaIndex (3, 4, 8), true, ((mkRat (154609) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 313, 9, 362, 14, 368], ⟨areaIndex (1, 3, 5), true, ((mkRat (29221) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [63, 25, 292, 2, 371, 345, 374], ⟨areaIndex (4, 5, 9), true, ((mkRat (143519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [64, 376, 10, 2, 370, 33, 375], ⟨areaIndex (4, 5, 8), true, ((mkRat (37513) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [74, 277, 36, 372, 33, 373, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (123221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [77, 53, 44, 38, 372, 356, 344], ⟨areaIndex (1, 6, 9), true, ((mkRat (18453) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [77, 53, 44, 38, 373, 375, 378], ⟨areaIndex (4, 6, 8), true, ((mkRat (214143) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [378, 14, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (84013) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [377, 14, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (329519) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 26, 380], ⟨areaIndex (1, 2, 9), true, ((mkRat (41703) 125000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [36, 380, 62], ⟨areaIndex (1, 6, 7), true, ((mkRat (41703) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 381], ⟨areaIndex (2, 4, 8), true, ((mkRat (400143) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 58, 379], ⟨areaIndex (3, 4, 8), true, ((mkRat (309221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [64, 376, 10, 2, 382, 33, 387], ⟨areaIndex (4, 5, 8), true, ((mkRat (150053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [74, 277, 36, 384, 33, 386, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (61611) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [77, 53, 44, 38, 386, 387, 388], ⟨areaIndex (4, 6, 8), true, ((mkRat (107073) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 390], ⟨areaIndex (2, 4, 8), true, ((mkRat (200073) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 278 (0, 2, 7) true, [((mkRat (-298341) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 41 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 391 (2, 4, 8) false, [((mkRat (-200073) 500000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 33 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 25 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 389 (4, 8, 9) false, [((mkRat (-61611) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 52 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 369 (0, 4, 6) false, [((mkRat (-150409) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 383 (0, 4, 9) false, [((mkRat (-329519) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 385 (1, 6, 7) true, [((mkRat (-41703) 125000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 374 (2, 4, 9) false, [((mkRat (-161459) 500000), []), (-1, [1]), (1, [1, 13]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.relation (.quad (2, 7, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (-1, [1, 5]), (1, [1, 9]), (-1, [4, 11]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 12 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 39 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 50 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 59 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 14 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 36 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 47 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 13 (0, 3, 9) true, [((mkRat (-279) 1000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 56 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 57 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 10 (0, 3, 5) true, [((mkRat (-279) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 11 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩],
    [⟨0, 1, true, ((mkRat (338369) 1000000))⟩,
    ⟨1, 3, false, ((mkRat (150829) 500000))⟩,
    ⟨1, 8, true, ((mkRat (204533) 250000))⟩,
    ⟨2, 10, true, ((mkRat (247767) 500000))⟩,
    ⟨3, 0, false, ((mkRat (973843) 1000000))⟩,
    ⟨4, 5, false, ((mkRat (377261) 500000))⟩,
    ⟨5, 13, false, ((mkRat (421627) 500000))⟩,
    ⟨6, 12, true, ((mkRat (177681) 500000))⟩,
    ⟨7, 6, true, ((mkRat (4884) 15625))⟩,
    ⟨8, 12, true, ((mkRat (44981) 125000))⟩,
    ⟨9, 7, false, ((mkRat (305709) 500000))⟩,
    ⟨10, 12, true, ((mkRat (57049) 125000))⟩,
    ⟨11, 4, false, ((mkRat (265279) 500000))⟩,
    ⟨12, 11, true, ((mkRat (185499) 250000))⟩,
    ⟨13, 3, true, ((mkRat (95497) 1000000))⟩,
    ⟨14, 1, false, ((mkRat (479101) 500000))⟩,
    ⟨1, 8, true, ((mkRat (204557) 250000))⟩,
    ⟨2, 10, true, ((mkRat (495643) 1000000))⟩,
    ⟨15, 9, true, ((mkRat (202657) 500000))⟩,
    ⟨16, 9, false, ((mkRat (440841) 500000))⟩,
    ⟨4, 5, false, ((mkRat (75409) 100000))⟩,
    ⟨5, 13, false, ((mkRat (26351) 31250))⟩,
    ⟨6, 13, true, ((mkRat (79497) 250000))⟩,
    ⟨17, 4, true, ((mkRat (120759) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (419391) 500000))⟩,
    ⟨19, 6, false, ((mkRat (213937) 250000))⟩,
    ⟨20, 13, true, ((mkRat (64641) 200000))⟩,
    ⟨7, 6, true, ((mkRat (31259) 100000))⟩,
    ⟨10, 12, true, ((mkRat (45757) 100000))⟩,
    ⟨21, 2, false, ((mkRat (100193) 250000))⟩,
    ⟨11, 4, false, ((mkRat (52937) 100000))⟩,
    ⟨22, 2, true, ((mkRat (3033) 31250))⟩,
    ⟨12, 11, true, ((mkRat (148421) 200000))⟩,
    ⟨14, 1, false, ((mkRat (958099) 1000000))⟩,
    ⟨23, 10, false, ((mkRat (881473) 1000000))⟩,
    ⟨15, 9, true, ((mkRat (50689) 125000))⟩,
    ⟨3, 0, false, ((mkRat (486889) 500000))⟩,
    ⟨4, 5, false, ((mkRat (94247) 125000))⟩,
    ⟨24, 12, false, ((mkRat (881473) 1000000))⟩,
    ⟨25, 5, true, ((mkRat (1817) 6250))⟩,
    ⟨26, 7, true, ((mkRat (61669) 500000))⟩,
    ⟨18, 13, false, ((mkRat (419319) 500000))⟩,
    ⟨19, 6, false, ((mkRat (855649) 1000000))⟩,
    ⟨20, 13, true, ((mkRat (323409) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (305683) 500000))⟩,
    ⟨10, 12, true, ((mkRat (91521) 200000))⟩,
    ⟨11, 4, false, ((mkRat (264647) 500000))⟩],
    [((mkRat (347) 500), (mkRat (486889) 500000)), ((mkRat (338369) 1000000), (mkRat (958099) 1000000)), ((mkRat (3033) 31250), (mkRat (100193) 250000)), ((mkRat (95497) 1000000), (mkRat (150829) 500000)), ((mkRat (120759) 1000000), (mkRat (264647) 500000)), ((mkRat (1817) 6250), (mkRat (94247) 125000)), ((mkRat (31259) 100000), (mkRat (855649) 1000000)), ((mkRat (61669) 500000), (mkRat (305683) 500000)), ((mkRat (204557) 250000), 1), ((mkRat (50689) 125000), (mkRat (440841) 500000)), ((mkRat (495643) 1000000), (mkRat (881473) 1000000)), ((mkRat (148421) 200000), 1), ((mkRat (91521) 200000), (mkRat (881473) 1000000)), ((mkRat (323409) 1000000), (mkRat (419319) 500000))]⟩⟩

def bittt_node_rmpppmmmmpppmmmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (7465174289) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-32041638793) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-51155784549) 250000000000)),
    .box (1, 5, 8) true ((mkRat (47058112953) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (18603799861) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (2883052737) 100000000000)),
    .box (3, 5, 8) false ((mkRat (13846882923) 500000000000)),
    .box (4, 5, 7) true ((mkRat (1251217803) 15625000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 5, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (31757787) 100000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (338369) 1000000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (109887990003) 125000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (466487864011) 500000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (486889) 500000))),
    (.cap (0, 1, 4) false .box, ((mkRat (73436980981) 250000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (486889) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (429179507497) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (958099) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (422369321259) 500000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (30960357599) 31250000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (23195487953) 31250000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (120159352567) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (162120839763) 200000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (14728368259) 15625000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (10499009049) 15625000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (23717728037) 31250000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (36629118111) 62500000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (54735429419) 62500000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (98247) 125000))),
    (.cap (2, 5, 7) false .box, ((mkRat (48116247141) 62500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (354848285439) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (24092217893) 31250000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (159639234631) 250000000000)))], #[⟨.relation (.fan (2, 4, 7) 6), [77, 40, 46], ⟨areaIndex (4, 6, 7), false, ((mkRat (689767) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [77, 49, 59], ⟨areaIndex (2, 4, 9), false, ((mkRat (689767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [6, 14, 7, 10, 69], ⟨areaIndex (0, 2, 5), true, ((mkRat (52009) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [24, 2, 25, 0, 62], ⟨areaIndex (1, 3, 5), true, ((mkRat (96989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [29, 1, 33, 0, 66], ⟨areaIndex (1, 3, 4), true, ((mkRat (5271) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [27, 30, 25, 32, 74], ⟨areaIndex (1, 2, 4), true, ((mkRat (4357) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 7⟩), [41, 25, 45, 88, 73], ⟨areaIndex (2, 4, 5), true, ((mkRat (100711) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [41, 48, 40, 49, 84], ⟨areaIndex (2, 6, 7), true, ((mkRat (106109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [87, 10, 86, 9, 63], ⟨areaIndex (3, 4, 5), true, ((mkRat (117763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [91, 11, 53, 9, 70], ⟨areaIndex (3, 4, 6), true, ((mkRat (124901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [51, 1, 33, 9, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (33217) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [41, 30, 89, 32, 82], ⟨areaIndex (1, 2, 4), true, ((mkRat (57871) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [41, 33, 58, 94, 78], ⟨areaIndex (1, 4, 7), true, ((mkRat (23953) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 6, 9⟩), [41, 61, 90, 59, 83], ⟨areaIndex (2, 7, 9), true, ((mkRat (107877) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [94, 10, 30, 6, 25, 9, 63], ⟨areaIndex (2, 4, 5), true, ((mkRat (126001) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 14, 37, 1, 25, 9, 67], ⟨areaIndex (1, 3, 5), true, ((mkRat (27899) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 15, 45, 1, 27, 14, 67], ⟨areaIndex (1, 5, 7), true, ((mkRat (161811) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [26, 23, 48, 4, 28, 21, 68], ⟨areaIndex (1, 6, 9), true, ((mkRat (117359) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [40, 22, 47, 15, 42, 21, 68], ⟨areaIndex (4, 6, 8), true, ((mkRat (34459) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [40, 23, 48, 15, 43, 21, 68], ⟨areaIndex (4, 6, 9), true, ((mkRat (117359) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [25, 54, 99, 38, 27, 53, 79], ⟨areaIndex (1, 3, 6), true, ((mkRat (114617) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [98, 16, 10, 33, 2, 51, 63], ⟨areaIndex (4, 5, 8), true, ((mkRat (46629) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [93, 18, 9, 35, 1, 53, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (105529) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [50, 44, 41, 53, 39, 105, 75], ⟨areaIndex (5, 6, 7), true, ((mkRat (132157) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [25, 85, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (145009) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [105, 14, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (291529) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [104, 14, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (139629) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [48, 26, 100], ⟨areaIndex (1, 2, 9), true, ((mkRat (303359) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [36, 100, 61], ⟨areaIndex (1, 6, 7), true, ((mkRat (303359) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [38, 40, 92], ⟨areaIndex (2, 3, 4), true, ((mkRat (310901) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [40, 47, 101], ⟨areaIndex (2, 4, 8), true, ((mkRat (80959) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [40, 48, 102], ⟨areaIndex (2, 4, 9), true, ((mkRat (303359) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [59, 102, 61], ⟨areaIndex (4, 6, 7), true, ((mkRat (303359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [62, 25, 85, 2, 9, 93, 112], ⟨areaIndex (3, 4, 5), true, ((mkRat (9) 40))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [62, 25, 85, 2, 108, 31, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (112789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [62, 25, 85, 2, 17, 34, 114], ⟨areaIndex (4, 5, 9), true, ((mkRat (132509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [63, 98, 10, 2, 109, 33, 51], ⟨areaIndex (4, 5, 8), true, ((mkRat (27489) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [63, 103, 11, 3, 1, 69], ⟨areaIndex (0, 4, 6), false, ((mkRat (385309) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 4, false⟩, [65, 36, 23, 5, 7, 94, 77], ⟨areaIndex (2, 4, 9), false, ((mkRat (665119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [69, 116, 14, 10, 69], ⟨areaIndex (0, 3, 5), false, ((mkRat (168183) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [122, 53, 18, 11, 0, 98], ⟨areaIndex (1, 3, 6), true, ((mkRat (14403) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [122, 53, 18, 11, 9, 116], ⟨areaIndex (3, 4, 6), true, ((mkRat (152633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [120, 117, 18, 14, 13, 52, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (120223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [73, 96, 36, 110, 33, 113, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (57887) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [76, 53, 44, 38, 94, 93, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (20587) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [76, 53, 44, 38, 113, 51, 119], ⟨areaIndex (4, 6, 8), true, ((mkRat (37897) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [76, 53, 44, 38, 114, 52, 118], ⟨areaIndex (4, 6, 9), true, ((mkRat (2653) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [77, 115, 90, 40, 25, 30, 99], ⟨areaIndex (1, 5, 6), true, ((mkRat (100307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [77, 59, 96, 114, 107, 1, 4], ⟨areaIndex (0, 1, 9), true, ((mkRat (322103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [77, 59, 96, 114, 25, 30, 99], ⟨areaIndex (1, 5, 9), true, ((mkRat (23367) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 4, 7, false⟩, [78, 128, 47, 40, 77, 58], ⟨areaIndex (4, 6, 7), false, ((mkRat (328757) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [121, 129, 48, 40, 41, 96], ⟨areaIndex (2, 6, 7), true, ((mkRat (56061) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [121, 129, 48, 40, 39, 50, 56], ⟨areaIndex (3, 6, 7), true, ((mkRat (119007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [80, 59, 56, 52, 123, 127, 111], ⟨areaIndex (1, 6, 9), true, ((mkRat (130809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [81, 60, 57, 125, 93, 30, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (97809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [133, 61, 59, 129, 112, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (6191) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 7, false⟩, [133, 61, 59, 129, 41, 134], ⟨areaIndex (2, 7, 9), true, ((mkRat (114019) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [69, 124, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (745099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [135, 11, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (305007) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [117, 14, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (298789) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [119, 14, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (64689) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [118, 14, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (318509) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 26, 136], ⟨areaIndex (1, 2, 9), true, ((mkRat (316809) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [38, 40, 124], ⟨areaIndex (2, 3, 4), true, ((mkRat (338633) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 128], ⟨areaIndex (2, 4, 8), true, ((mkRat (75097) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [40, 48, 129], ⟨areaIndex (2, 4, 9), true, ((mkRat (6373) 20000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [44, 134, 106], ⟨areaIndex (2, 5, 7), true, ((mkRat (337279) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 57, 126], ⟨areaIndex (3, 4, 8), true, ((mkRat (150887) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [59, 129, 61], ⟨areaIndex (4, 6, 7), true, ((mkRat (6373) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [41, 48, 40, 139, 121], ⟨areaIndex (2, 6, 7), true, ((mkRat (5649) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [150, 1, 33, 9, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (135481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [41, 30, 97, 95, 82], ⟨areaIndex (1, 2, 4), true, ((mkRat (5999) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [41, 33, 58, 154, 78], ⟨areaIndex (1, 4, 7), true, ((mkRat (96313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 6, 9⟩), [41, 61, 152, 59, 133], ⟨areaIndex (2, 7, 9), true, ((mkRat (5707) 50000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [154, 10, 30, 6, 25, 9, 63], ⟨areaIndex (2, 4, 5), true, ((mkRat (25443) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 15, 149, 1, 27, 14, 67], ⟨areaIndex (1, 5, 7), true, ((mkRat (41867) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 130, 9, 123, 14, 140], ⟨areaIndex (1, 3, 5), true, ((mkRat (9021) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [153, 23, 52, 4, 137, 141, 71], ⟨areaIndex (1, 3, 9), true, ((mkRat (111283) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [25, 135, 158, 38, 27, 53, 79], ⟨areaIndex (1, 3, 6), true, ((mkRat (59221) 500000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [50, 44, 41, 53, 39, 117, 75], ⟨areaIndex (5, 6, 7), true, ((mkRat (133047) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [161, 11, 63], ⟨areaIndex (0, 1, 6), false, ((mkRat (23823) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [62, 25, 85, 2, 13, 160, 138], ⟨areaIndex (3, 5, 9), true, ((mkRat (517) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [62, 25, 85, 2, 142, 127, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (5731) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [62, 25, 85, 2, 144, 137, 148], ⟨areaIndex (4, 5, 9), true, ((mkRat (70911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [63, 159, 10, 2, 143, 33, 150], ⟨areaIndex (4, 5, 8), true, ((mkRat (29419) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [163, 130, 18, 2, 9, 153, 124], ⟨areaIndex (3, 4, 5), true, ((mkRat (117709) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 4, false⟩, [65, 36, 23, 131, 7, 154, 77], ⟨areaIndex (2, 4, 9), false, ((mkRat (332357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [69, 168, 14, 10, 69], ⟨areaIndex (0, 3, 5), false, ((mkRat (331157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [69, 124, 142, 11, 63, 64], ⟨areaIndex (0, 1, 6), false, ((mkRat (759923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [170, 53, 18, 11, 9, 168], ⟨areaIndex (3, 4, 6), true, ((mkRat (156497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [73, 156, 36, 145, 33, 147, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (12087) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [76, 53, 44, 38, 154, 153, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (52011) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [76, 53, 44, 38, 145, 160, 132], ⟨areaIndex (1, 6, 9), true, ((mkRat (144777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [76, 53, 44, 38, 147, 150, 167], ⟨areaIndex (4, 6, 8), true, ((mkRat (103941) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [76, 53, 44, 38, 148, 52, 166], ⟨areaIndex (4, 6, 9), true, ((mkRat (68277) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [77, 151, 152, 40, 25, 30, 158], ⟨areaIndex (1, 5, 6), true, ((mkRat (100907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [77, 59, 156, 148, 107, 1, 4], ⟨areaIndex (0, 1, 9), true, ((mkRat (332597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [77, 59, 156, 148, 25, 30, 158], ⟨areaIndex (1, 5, 9), true, ((mkRat (24019) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [169, 177, 48, 40, 41, 156], ⟨areaIndex (2, 6, 7), true, ((mkRat (56533) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [169, 177, 48, 40, 39, 50, 56], ⟨areaIndex (3, 6, 7), true, ((mkRat (119023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [81, 60, 57, 164, 153, 30, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (24531) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [133, 61, 59, 177, 146, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (63871) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 7, false⟩, [133, 61, 59, 177, 41, 181], ⟨areaIndex (2, 7, 9), true, ((mkRat (14269) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [69, 172, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (148247) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [182, 11, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (305023) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [165, 14, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (15031) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [167, 14, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (66619) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [166, 14, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (163911) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 26, 175], ⟨areaIndex (1, 2, 9), true, ((mkRat (330777) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [38, 40, 172], ⟨areaIndex (2, 3, 4), true, ((mkRat (342497) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 176], ⟨areaIndex (2, 4, 8), true, ((mkRat (196941) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [40, 48, 177], ⟨areaIndex (2, 4, 9), true, ((mkRat (161277) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [44, 181, 162], ⟨areaIndex (2, 5, 7), true, ((mkRat (339113) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 57, 173], ⟨areaIndex (3, 4, 8), true, ((mkRat (30687) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [59, 177, 61], ⟨areaIndex (4, 6, 7), true, ((mkRat (161277) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [41, 48, 40, 185, 169], ⟨areaIndex (2, 6, 7), true, ((mkRat (28267) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [196, 1, 33, 9, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (27213) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [41, 30, 157, 155, 82], ⟨areaIndex (1, 2, 4), true, ((mkRat (60131) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [41, 33, 58, 200, 78], ⟨areaIndex (1, 4, 7), true, ((mkRat (48173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 6, 9⟩), [41, 61, 198, 59, 133], ⟨areaIndex (2, 7, 9), true, ((mkRat (114153) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [200, 10, 30, 6, 25, 9, 63], ⟨areaIndex (2, 4, 5), true, ((mkRat (1989) 15625))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 15, 195, 1, 27, 14, 67], ⟨areaIndex (1, 5, 7), true, ((mkRat (83823) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 178, 9, 161, 14, 186], ⟨areaIndex (1, 3, 5), true, ((mkRat (36551) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [199, 23, 52, 4, 183, 187, 71], ⟨areaIndex (1, 3, 9), true, ((mkRat (111441) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [25, 182, 204, 38, 27, 53, 79], ⟨areaIndex (1, 3, 6), true, ((mkRat (23693) 200000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [50, 44, 41, 53, 39, 165, 75], ⟨areaIndex (5, 6, 7), true, ((mkRat (133271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [62, 25, 85, 2, 13, 206, 184], ⟨areaIndex (3, 5, 9), true, ((mkRat (16221) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [62, 25, 85, 2, 188, 174, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (28731) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [62, 25, 85, 2, 190, 183, 194], ⟨areaIndex (4, 5, 9), true, ((mkRat (143391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [63, 205, 10, 2, 189, 33, 196], ⟨areaIndex (4, 5, 8), true, ((mkRat (149473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [171, 178, 18, 2, 9, 199, 172], ⟨areaIndex (3, 4, 5), true, ((mkRat (23723) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 4, false⟩, [65, 36, 23, 179, 7, 200, 77], ⟨areaIndex (2, 4, 9), false, ((mkRat (664687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [69, 213, 14, 10, 69], ⟨areaIndex (0, 3, 5), false, ((mkRat (330251) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [69, 172, 188, 11, 63, 64], ⟨areaIndex (0, 1, 6), false, ((mkRat (6049) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [215, 53, 18, 11, 9, 213], ⟨areaIndex (3, 4, 6), true, ((mkRat (78591) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [73, 202, 36, 191, 33, 193, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (24537) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [76, 53, 44, 38, 200, 199, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (104159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [76, 53, 44, 38, 191, 206, 180], ⟨areaIndex (1, 6, 9), true, ((mkRat (147619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [76, 53, 44, 38, 193, 196, 212], ⟨areaIndex (4, 6, 8), true, ((mkRat (213233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [76, 53, 44, 38, 194, 52, 211], ⟨areaIndex (4, 6, 9), true, ((mkRat (137423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [77, 197, 198, 40, 25, 30, 204], ⟨areaIndex (1, 5, 6), true, ((mkRat (50463) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [77, 59, 202, 194, 25, 30, 204], ⟨areaIndex (1, 5, 9), true, ((mkRat (30123) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [214, 222, 48, 40, 41, 202], ⟨areaIndex (2, 6, 7), true, ((mkRat (113073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [214, 222, 48, 40, 39, 50, 56], ⟨areaIndex (3, 6, 7), true, ((mkRat (7439) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [81, 60, 57, 209, 199, 30, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (49097) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [133, 61, 59, 222, 192, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (128289) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [225, 8, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (299073) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [69, 217, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (14811) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [226, 11, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (4766) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [210, 14, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (75231) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [212, 14, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (335473) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [211, 14, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (329391) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 26, 220], ⟨areaIndex (1, 2, 9), true, ((mkRat (333619) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [38, 40, 217], ⟨areaIndex (2, 3, 4), true, ((mkRat (171591) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 221], ⟨areaIndex (2, 4, 8), true, ((mkRat (399233) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [40, 48, 222], ⟨areaIndex (2, 4, 9), true, ((mkRat (323423) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [44, 225, 208], ⟨areaIndex (2, 5, 7), true, ((mkRat (21209) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 57, 218], ⟨areaIndex (3, 4, 8), true, ((mkRat (61737) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [59, 222, 61], ⟨areaIndex (4, 6, 7), true, ((mkRat (323423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [240, 1, 33, 9, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (68137) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [41, 30, 203, 201, 82], ⟨areaIndex (1, 2, 4), true, ((mkRat (120281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [41, 33, 58, 243, 78], ⟨areaIndex (1, 4, 7), true, ((mkRat (96349) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [243, 10, 30, 6, 25, 9, 63], ⟨areaIndex (2, 4, 5), true, ((mkRat (63651) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 15, 239, 1, 27, 14, 67], ⟨areaIndex (1, 5, 7), true, ((mkRat (41917) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 223, 9, 207, 14, 230], ⟨areaIndex (1, 3, 5), true, ((mkRat (29273) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [242, 23, 52, 4, 227, 231, 71], ⟨areaIndex (1, 3, 9), true, ((mkRat (27871) 250000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [25, 226, 246, 38, 27, 53, 79], ⟨areaIndex (1, 3, 6), true, ((mkRat (29617) 250000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [50, 44, 41, 53, 39, 210, 75], ⟨areaIndex (5, 6, 7), true, ((mkRat (33327) 250000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [44, 225, 250], ⟨areaIndex (2, 5, 7), true, ((mkRat (339381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [62, 25, 85, 2, 13, 248, 228], ⟨areaIndex (3, 5, 9), true, ((mkRat (129857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [62, 25, 85, 2, 232, 219, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (11497) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [62, 25, 85, 2, 234, 227, 238], ⟨areaIndex (4, 5, 9), true, ((mkRat (143691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [63, 247, 10, 2, 233, 33, 240], ⟨areaIndex (4, 5, 8), true, ((mkRat (37511) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [216, 223, 18, 2, 9, 242, 217], ⟨areaIndex (3, 4, 5), true, ((mkRat (59499) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [69, 256, 14, 10, 69], ⟨areaIndex (0, 3, 5), false, ((mkRat (82467) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [69, 217, 232, 11, 63, 64], ⟨areaIndex (0, 1, 6), false, ((mkRat (188863) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [257, 53, 18, 11, 9, 256], ⟨areaIndex (3, 4, 6), true, ((mkRat (4921) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [73, 202, 36, 235, 33, 237, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (123213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [76, 53, 44, 38, 243, 242, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (26049) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [76, 53, 44, 38, 235, 248, 224], ⟨areaIndex (1, 6, 9), true, ((mkRat (74081) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [76, 53, 44, 38, 237, 240, 255], ⟨areaIndex (4, 6, 8), true, ((mkRat (5369) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [76, 53, 44, 38, 238, 52, 254], ⟨areaIndex (4, 6, 9), true, ((mkRat (17201) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [77, 241, 225, 40, 25, 30, 246], ⟨areaIndex (1, 5, 6), true, ((mkRat (100929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [77, 59, 202, 238, 25, 30, 246], ⟨areaIndex (1, 5, 9), true, ((mkRat (4823) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [81, 60, 57, 252, 242, 30, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (4911) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [133, 61, 59, 264, 236, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (64193) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [69, 259, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (37013) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [253, 14, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (30097) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [255, 14, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (84011) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [254, 14, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (329691) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 26, 262], ⟨areaIndex (1, 2, 9), true, ((mkRat (167081) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [38, 40, 259], ⟨areaIndex (2, 3, 4), true, ((mkRat (21467) 62500))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 263], ⟨areaIndex (2, 4, 8), true, ((mkRat (10019) 25000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [40, 48, 264], ⟨areaIndex (2, 4, 9), true, ((mkRat (40451) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 57, 260], ⟨areaIndex (3, 4, 8), true, ((mkRat (309213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [277, 1, 33, 9, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (68167) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [41, 30, 245, 244, 82], ⟨areaIndex (1, 2, 4), true, ((mkRat (60141) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 15, 251, 1, 27, 14, 67], ⟨areaIndex (1, 5, 7), true, ((mkRat (20959) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 265, 9, 249, 14, 269], ⟨areaIndex (1, 3, 5), true, ((mkRat (73213) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [278, 23, 52, 4, 267, 231, 71], ⟨areaIndex (1, 3, 9), true, ((mkRat (55749) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [62, 25, 85, 2, 13, 282, 268], ⟨areaIndex (3, 5, 9), true, ((mkRat (64939) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [62, 25, 85, 2, 270, 261, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (57489) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [62, 25, 85, 2, 272, 267, 276], ⟨areaIndex (4, 5, 9), true, ((mkRat (1797) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [63, 281, 10, 2, 271, 33, 277], ⟨areaIndex (4, 5, 8), true, ((mkRat (30039) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [258, 265, 18, 2, 9, 278, 259], ⟨areaIndex (3, 4, 5), true, ((mkRat (23817) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [69, 287, 14, 10, 69], ⟨areaIndex (0, 3, 5), false, ((mkRat (329781) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [69, 259, 270, 11, 63, 64], ⟨areaIndex (0, 1, 6), false, ((mkRat (755167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [288, 53, 18, 11, 0, 281], ⟨areaIndex (1, 3, 6), true, ((mkRat (59251) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [288, 53, 18, 11, 9, 287], ⟨areaIndex (3, 4, 6), true, ((mkRat (78769) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [73, 202, 36, 273, 33, 275, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (30841) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [76, 53, 44, 38, 279, 278, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (20841) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [76, 53, 44, 38, 273, 282, 266], ⟨areaIndex (1, 6, 9), true, ((mkRat (148271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [76, 53, 44, 38, 275, 277, 286], ⟨areaIndex (4, 6, 8), true, ((mkRat (215189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [76, 53, 44, 38, 276, 52, 285], ⟨areaIndex (4, 6, 9), true, ((mkRat (8603) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [77, 59, 202, 276, 25, 30, 280], ⟨areaIndex (1, 5, 9), true, ((mkRat (7537) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [81, 60, 57, 283, 278, 30, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (98227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [133, 61, 59, 296, 274, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (128427) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [69, 291, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (370097) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [284, 14, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (150489) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [286, 14, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (67239) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [285, 14, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (2061) 6250))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 26, 294], ⟨areaIndex (1, 2, 9), true, ((mkRat (334271) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [38, 40, 291], ⟨areaIndex (2, 3, 4), true, ((mkRat (171769) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 295], ⟨areaIndex (2, 4, 8), true, ((mkRat (401189) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [40, 48, 296], ⟨areaIndex (2, 4, 9), true, ((mkRat (5057) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 57, 292], ⟨areaIndex (3, 4, 8), true, ((mkRat (77341) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [308, 1, 33, 9, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (4261) 31250))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 265, 9, 290, 14, 300], ⟨areaIndex (1, 3, 5), true, ((mkRat (146443) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [309, 23, 52, 4, 298, 231, 71], ⟨areaIndex (1, 3, 9), true, ((mkRat (55751) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [62, 25, 85, 2, 13, 311, 299], ⟨areaIndex (3, 5, 9), true, ((mkRat (25977) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [62, 25, 85, 2, 301, 293, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (5749) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [62, 25, 85, 2, 303, 298, 307], ⟨areaIndex (4, 5, 9), true, ((mkRat (4493) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [63, 310, 10, 2, 302, 33, 308], ⟨areaIndex (4, 5, 8), true, ((mkRat (37559) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [289, 265, 18, 2, 9, 309, 291], ⟨areaIndex (3, 4, 5), true, ((mkRat (23823) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [69, 316, 14, 10, 69], ⟨areaIndex (0, 3, 5), false, ((mkRat (329751) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [69, 291, 301, 11, 63, 64], ⟨areaIndex (0, 1, 6), false, ((mkRat (377551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [317, 53, 18, 11, 0, 310], ⟨areaIndex (1, 3, 6), true, ((mkRat (23703) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [317, 53, 18, 11, 9, 316], ⟨areaIndex (3, 4, 6), true, ((mkRat (157561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [73, 202, 36, 304, 33, 306, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (61703) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [76, 53, 44, 38, 279, 309, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (6513) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [76, 53, 44, 38, 304, 311, 297], ⟨areaIndex (1, 6, 9), true, ((mkRat (74147) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [76, 53, 44, 38, 306, 308, 315], ⟨areaIndex (4, 6, 8), true, ((mkRat (215309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [76, 53, 44, 38, 307, 52, 314], ⟨areaIndex (4, 6, 9), true, ((mkRat (137657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [77, 59, 202, 307, 25, 30, 280], ⟨areaIndex (1, 5, 9), true, ((mkRat (24119) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [81, 60, 57, 312, 309, 30, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (98229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [133, 61, 59, 325, 305, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (32109) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [69, 320, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (740171) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [313, 14, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (15049) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [315, 14, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (84059) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [314, 14, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (20611) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 26, 323], ⟨areaIndex (1, 2, 9), true, ((mkRat (167147) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 324], ⟨areaIndex (2, 4, 8), true, ((mkRat (401309) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [40, 48, 325], ⟨areaIndex (2, 4, 9), true, ((mkRat (323657) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 57, 321], ⟨areaIndex (3, 4, 8), true, ((mkRat (154703) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [336, 1, 33, 9, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (34089) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 265, 9, 319, 14, 329], ⟨areaIndex (1, 3, 5), true, ((mkRat (146449) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [337, 23, 52, 4, 327, 231, 71], ⟨areaIndex (1, 3, 9), true, ((mkRat (111503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [62, 25, 85, 2, 13, 339, 328], ⟨areaIndex (3, 5, 9), true, ((mkRat (129887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [62, 25, 85, 2, 330, 322, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (114981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [62, 25, 85, 2, 332, 327, 335], ⟨areaIndex (4, 5, 9), true, ((mkRat (7189) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [63, 338, 10, 2, 331, 33, 336], ⟨areaIndex (4, 5, 8), true, ((mkRat (18781) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [318, 265, 18, 2, 9, 337, 320], ⟨areaIndex (3, 4, 5), true, ((mkRat (47649) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [69, 344, 14, 10, 69], ⟨areaIndex (0, 3, 5), false, ((mkRat (659487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [345, 53, 18, 11, 0, 338], ⟨areaIndex (1, 3, 6), true, ((mkRat (118519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [345, 53, 18, 11, 9, 344], ⟨areaIndex (3, 4, 6), true, ((mkRat (157567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [73, 202, 36, 333, 33, 334, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (61709) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [76, 53, 44, 38, 333, 339, 326], ⟨areaIndex (1, 6, 9), true, ((mkRat (148299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [76, 53, 44, 38, 334, 336, 343], ⟨areaIndex (4, 6, 8), true, ((mkRat (215343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [76, 53, 44, 38, 335, 52, 342], ⟨areaIndex (4, 6, 9), true, ((mkRat (137659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [77, 59, 202, 335, 25, 30, 280], ⟨areaIndex (1, 5, 9), true, ((mkRat (30149) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [81, 60, 57, 340, 337, 30, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (9823) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [69, 347, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (148033) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [341, 14, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (300981) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [343, 14, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (42031) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [342, 14, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (16489) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 26, 349], ⟨areaIndex (1, 2, 9), true, ((mkRat (334299) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 350], ⟨areaIndex (2, 4, 8), true, ((mkRat (401343) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [40, 48, 351], ⟨areaIndex (2, 4, 9), true, ((mkRat (323659) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 57, 348], ⟨areaIndex (3, 4, 8), true, ((mkRat (154709) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 265, 9, 346, 14, 354], ⟨areaIndex (1, 3, 5), true, ((mkRat (146451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [62, 25, 85, 2, 357, 353, 360], ⟨areaIndex (4, 5, 9), true, ((mkRat (71891) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [63, 362, 10, 2, 356, 33, 361], ⟨areaIndex (4, 5, 8), true, ((mkRat (37563) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [73, 202, 36, 358, 33, 359, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (123421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [76, 53, 44, 38, 358, 339, 352], ⟨areaIndex (1, 6, 9), true, ((mkRat (1483) 10000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [76, 53, 44, 38, 359, 361, 364], ⟨areaIndex (4, 6, 8), true, ((mkRat (215353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [76, 53, 44, 38, 360, 52, 363], ⟨areaIndex (4, 6, 9), true, ((mkRat (6883) 50000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [36, 366, 61], ⟨areaIndex (1, 6, 7), true, ((mkRat (3343) 10000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 367], ⟨areaIndex (2, 4, 8), true, ((mkRat (401353) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [40, 48, 368], ⟨areaIndex (2, 4, 9), true, ((mkRat (16183) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 57, 365], ⟨areaIndex (3, 4, 8), true, ((mkRat (309421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [76, 53, 44, 38, 370, 372, 364], ⟨areaIndex (4, 6, 8), true, ((mkRat (43071) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 47, 373], ⟨areaIndex (2, 4, 8), true, ((mkRat (80271) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 229 (0, 2, 7) true, [((mkRat (-299073) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 41 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 374 (2, 4, 8) false, [((mkRat (-80271) 200000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 50 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 33 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 25 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 36 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 355 (0, 4, 6) false, [((mkRat (-300981) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 369 (1, 6, 7) true, [((mkRat (-3343) 10000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 371 (2, 4, 9) false, [((mkRat (-16183) 50000), []), (-1, [1]), (1, [1, 13]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.relation (.quad (2, 7, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (-1, [1, 5]), (1, [1, 9]), (-1, [4, 11]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 12 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 39 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 11 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 47 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 13 (0, 3, 9) true, [((mkRat (-279) 1000), []), (-1, [2, 12]), (1, [13])]⟩],
    [⟨0, 2, true, ((mkRat (97067) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (339207) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (37693) 125000))⟩,
    ⟨2, 8, true, ((mkRat (204583) 250000))⟩,
    ⟨3, 10, true, ((mkRat (124213) 250000))⟩,
    ⟨4, 9, true, ((mkRat (405523) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (973733) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (753937) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (838611) 1000000))⟩,
    ⟨8, 6, true, ((mkRat (312759) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (152661) 250000))⟩,
    ⟨10, 12, true, ((mkRat (458489) 1000000))⟩,
    ⟨11, 4, false, ((mkRat (26429) 50000))⟩,
    ⟨12, 11, true, ((mkRat (742227) 1000000))⟩,
    ⟨13, 3, true, ((mkRat (23877) 250000))⟩,
    ⟨14, 1, false, ((mkRat (239503) 250000))⟩,
    ⟨3, 10, true, ((mkRat (496863) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (97367) 100000))⟩,
    ⟨6, 5, false, ((mkRat (376931) 500000))⟩,
    ⟨15, 7, true, ((mkRat (61679) 500000))⟩,
    ⟨7, 13, false, ((mkRat (167699) 200000))⟩,
    ⟨16, 6, false, ((mkRat (855571) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (20219) 62500))⟩,
    ⟨9, 7, false, ((mkRat (3053) 5000))⟩,
    ⟨10, 12, true, ((mkRat (229263) 500000))⟩,
    ⟨11, 4, false, ((mkRat (264261) 500000))⟩],
    [((mkRat (347) 500), (mkRat (97367) 100000)), ((mkRat (339207) 1000000), (mkRat (239503) 250000)), ((mkRat (97067) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (37693) 125000)), ((mkRat (120759) 1000000), (mkRat (264261) 500000)), ((mkRat (1817) 6250), (mkRat (376931) 500000)), ((mkRat (312759) 1000000), (mkRat (855571) 1000000)), ((mkRat (61679) 500000), (mkRat (3053) 5000)), ((mkRat (204583) 250000), 1), ((mkRat (405523) 1000000), (mkRat (440841) 500000)), ((mkRat (496863) 1000000), (mkRat (881473) 1000000)), ((mkRat (742227) 1000000), 1), ((mkRat (229263) 500000), (mkRat (881473) 1000000)), ((mkRat (20219) 62500), (mkRat (167699) 200000))]⟩⟩

def bittt_node_rmpppmmmmpppmmmmmmStage0Input : Box := [((mkRat (347) 500), (mkRat (487437) 500000)), ((mkRat (4988) 15625), (mkRat (960089) 1000000)), ((mkRat (48429) 500000), (mkRat (100211) 250000)), ((mkRat (23847) 250000), (mkRat (12169) 40000)), ((mkRat (60363) 500000), (mkRat (530633) 1000000)), ((mkRat (290689) 1000000), (mkRat (755423) 1000000)), ((mkRat (312561) 1000000), (mkRat (857403) 1000000)), ((mkRat (61637) 500000), (mkRat (155579) 250000)), ((mkRat (203967) 250000), 1), ((mkRat (405277) 1000000), (mkRat (881701) 1000000)), ((mkRat (30963) 62500), (mkRat (88151) 100000)), ((mkRat (23187) 31250), 1), ((mkRat (355333) 1000000), (mkRat (88151) 100000)), ((mkRat (317961) 1000000), (mkRat (421637) 500000))]

def bittt_node_rmpppmmmmpppmmmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))

def bittt_node_rmpppmmmmpppmmmmmmStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmmmmStage0Facts1 : List SFact := bittt_node_rmpppmmmmpppmmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmStage0Facts0
theorem bittt_node_rmpppmmmmpppmmmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts0 bittt_node_rmpppmmmmpppmmmmmmStage0SignData1 = some bittt_node_rmpppmmmmpppmmmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmmmmStage0Facts2 : List SFact := bittt_node_rmpppmmmmpppmmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmStage0Facts1
theorem bittt_node_rmpppmmmmpppmmmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts1 bittt_node_rmpppmmmmpppmmmmmmStage0SignData2 = some bittt_node_rmpppmmmmpppmmmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmmmmStage0Facts3 : List SFact := bittt_node_rmpppmmmmpppmmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmStage0Facts2
theorem bittt_node_rmpppmmmmpppmmmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts2 bittt_node_rmpppmmmmpppmmmmmmStage0SignData3 = some bittt_node_rmpppmmmmpppmmmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmmmmStage0Facts4 : List SFact := bittt_node_rmpppmmmmpppmmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmStage0Facts3
theorem bittt_node_rmpppmmmmpppmmmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts3 bittt_node_rmpppmmmmpppmmmmmmStage0SignData4 = some bittt_node_rmpppmmmmpppmmmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmStage0.signs.drop 32).take 6
def bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 : List SFact := bittt_node_rmpppmmmmpppmmmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmStage0Facts4
theorem bittt_node_rmpppmmmmpppmmmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts4 bittt_node_rmpppmmmmpppmmmmmmStage0SignData5 = some bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts0 bittt_node_rmpppmmmmpppmmmmmmStage0.signs = some bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppmmmmmmStage0SignData1 ++ (bittt_node_rmpppmmmmpppmmmmmmStage0SignData2 ++ (bittt_node_rmpppmmmmpppmmmmmmStage0SignData3 ++ (bittt_node_rmpppmmmmpppmmmmmmStage0SignData4 ++ (bittt_node_rmpppmmmmpppmmmmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts0 steps = some bittt_node_rmpppmmmmpppmmmmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmStage0Signs4_checked (bittt_node_rmpppmmmmpppmmmmmmStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Seeds9_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage0.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Seeds10_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage0.area.seeds (80,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Seeds_checked : bittt_node_rmpppmmmmpppmmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmStage0Seeds0_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Seeds1_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Seeds2_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Seeds3_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Seeds4_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Seeds5_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Seeds6_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Seeds7_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Seeds8_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Seeds9_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Seeds10_checked]

def bittt_node_rmpppmmmmpppmmmmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (4988) 15625))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (8780532341) 10000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨257, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (467982901893) 500000000000))⟩,
    ⟨13, false, ((mkRat (487437) 500000))⟩,
    ⟨14, false, ((mkRat (5931620853) 20000000000))⟩,
    ⟨17, false, ((mkRat (487437) 500000))⟩,
    ⟨18, false, ((mkRat (42968058987) 50000000000))⟩,
    ⟨24, false, ((mkRat (960089) 1000000))⟩,
    ⟨27, false, ((mkRat (846511431389) 1000000000000))⟩,
    ⟨34, false, ((mkRat (123845113637) 125000000000))⟩,
    ⟨35, false, ((mkRat (185932430273) 250000000000))⟩,
    ⟨47, false, ((mkRat (240335359381) 250000000000))⟩,
    ⟨48, false, ((mkRat (3166928243) 3906250000))⟩,
    ⟨127, false, ((mkRat (7383829663) 7812500000))⟩,
    ⟨157, false, ((mkRat (336468298201) 500000000000))⟩,
    ⟨234, false, ((mkRat (48155907771) 62500000000))⟩,
    ⟨235, false, ((mkRat (74229717991) 125000000000))⟩,
    ⟨247, false, ((mkRat (219532869661) 250000000000))⟩,
    ⟨248, false, ((mkRat (393061) 500000))⟩,
    ⟨257, false, ((mkRat (96277110477) 125000000000))⟩,
    ⟨347, false, ((mkRat (177494598979) 250000000000))⟩,
    ⟨358, false, ((mkRat (385571121859) 500000000000))⟩,
    ⟨457, false, ((mkRat (63865378227) 100000000000))⟩,
    ⟨345, false, ((mkRat (618761) 1000000))⟩,
    ⟨467, false, ((mkRat (173033) 250000))⟩,
    ⟨249, false, ((mkRat (173033) 250000))⟩,
    ⟨25, true, ((mkRat (789) 8000))⟩,
    ⟨135, true, ((mkRat (96679) 1000000))⟩,
    ⟨134, true, ((mkRat (105297) 1000000))⟩,
    ⟨124, true, ((mkRat (108763) 1000000))⟩,
    ⟨245, true, ((mkRat (20079) 200000))⟩,
    ⟨267, true, ((mkRat (105747) 1000000))⟩,
    ⟨345, true, ((mkRat (29303) 250000))⟩,
    ⟨346, true, ((mkRat (124453) 1000000))⟩,
    ⟨134, true, ((mkRat (66363) 500000))⟩,
    ⟨124, true, ((mkRat (57839) 500000))⟩,
    ⟨147, true, ((mkRat (47893) 500000))⟩,
    ⟨279, true, ((mkRat (107459) 1000000))⟩,
    ⟨245, true, ((mkRat (125741) 1000000))⟩,
    ⟨135, true, ((mkRat (4347) 31250))⟩,
    ⟨157, true, ((mkRat (6459) 40000))⟩,
    ⟨169, true, ((mkRat (117113) 1000000))⟩,
    ⟨468, true, ((mkRat (34387) 250000))⟩,
    ⟨469, true, ((mkRat (117113) 1000000))⟩,
    ⟨136, true, ((mkRat (114523) 1000000))⟩,
    ⟨458, true, ((mkRat (93041) 1000000))⟩,
    ⟨456, true, ((mkRat (105297) 1000000))⟩,
    ⟨567, true, ((mkRat (16269) 125000))⟩,
    ⟨12, true, ((mkRat (2277) 8000))⟩,
    ⟨46, true, ((mkRat (291297) 1000000))⟩,
    ⟨48, true, ((mkRat (279041) 1000000))⟩,
    ⟨129, true, ((mkRat (303113) 1000000))⟩,
    ⟨167, true, ((mkRat (303113) 1000000))⟩,
    ⟨234, true, ((mkRat (310453) 1000000))⟩,
    ⟨248, true, ((mkRat (80887) 250000))⟩,
    ⟨249, true, ((mkRat (303113) 1000000))⟩,
    ⟨467, true, ((mkRat (303113) 1000000))⟩,
    ⟨345, true, ((mkRat (224443) 1000000))⟩,
    ⟨456, true, ((mkRat (112703) 1000000))⟩,
    ⟨459, true, ((mkRat (66179) 500000))⟩,
    ⟨458, true, ((mkRat (137289) 1000000))⟩,
    ⟨46, false, ((mkRat (154197) 200000))⟩,
    ⟨249, false, ((mkRat (669101) 1000000))⟩,
    ⟨35, false, ((mkRat (336659) 500000))⟩,
    ⟨136, true, ((mkRat (115069) 1000000))⟩,
    ⟨346, true, ((mkRat (76139) 500000))⟩,
    ⟨359, true, ((mkRat (120189) 1000000))⟩,
    ⟨489, true, ((mkRat (23137) 200000))⟩,
    ⟨146, true, ((mkRat (25693) 250000))⟩,
    ⟨468, true, ((mkRat (188651) 1000000))⟩,
    ⟨469, true, ((mkRat (132069) 1000000))⟩,
    ⟨156, true, ((mkRat (100251) 1000000))⟩,
    ⟨19, true, ((mkRat (320747) 1000000))⟩,
    ⟨159, true, ((mkRat (29159) 250000))⟩,
    ⟨467, false, ((mkRat (4121) 6250))⟩,
    ⟨267, true, ((mkRat (27849) 250000))⟩,
    ⟨367, true, ((mkRat (29713) 250000))⟩,
    ⟨169, true, ((mkRat (209) 1600))⟩,
    ⟨149, true, ((mkRat (9779) 100000))⟩,
    ⟨239, true, ((mkRat (12367) 100000))⟩,
    ⟨279, true, ((mkRat (113597) 1000000))⟩,
    ⟨46, false, ((mkRat (745483) 1000000))⟩,
    ⟨37, true, ((mkRat (76213) 250000))⟩,
    ⟨46, true, ((mkRat (298703) 1000000))⟩,
    ⟨48, true, ((mkRat (323289) 1000000))⟩,
    ⟨49, true, ((mkRat (159179) 500000))⟩,
    ⟨129, true, ((mkRat (2533) 8000))⟩,
    ⟨234, true, ((mkRat (169139) 500000))⟩,
    ⟨248, true, ((mkRat (374651) 1000000))⟩,
    ⟨249, true, ((mkRat (318069) 1000000))⟩,
    ⟨257, true, ((mkRat (83637) 250000))⟩,
    ⟨348, true, ((mkRat (60337) 200000))⟩,
    ⟨467, true, ((mkRat (318069) 1000000))⟩,
    ⟨267, true, ((mkRat (112249) 1000000))⟩,
    ⟨134, true, ((mkRat (4229) 31250))⟩,
    ⟨124, true, ((mkRat (59959) 500000))⟩,
    ⟨147, true, ((mkRat (3009) 31250))⟩,
    ⟨25, true, ((mkRat (9863) 100000))⟩,
    ⟨279, true, ((mkRat (56859) 500000))⟩,
    ⟨245, true, ((mkRat (63477) 500000))⟩,
    ⟨157, true, ((mkRat (20857) 125000))⟩,
    ⟨135, true, ((mkRat (28807) 200000))⟩,
    ⟨139, true, ((mkRat (111239) 1000000))⟩,
    ⟨136, true, ((mkRat (23659) 200000))⟩,
    ⟨567, true, ((mkRat (65523) 500000))⟩,
    ⟨12, true, ((mkRat (28463) 100000))⟩,
    ⟨16, false, ((mkRat (763579) 1000000))⟩,
    ⟨359, true, ((mkRat (129143) 1000000))⟩,
    ⟨456, true, ((mkRat (28617) 250000))⟩,
    ⟨459, true, ((mkRat (141593) 1000000))⟩,
    ⟨458, true, ((mkRat (36733) 250000))⟩,
    ⟨345, true, ((mkRat (46981) 200000))⟩,
    ⟨249, false, ((mkRat (83587) 125000))⟩,
    ⟨35, false, ((mkRat (82857) 125000))⟩,
    ⟨16, false, ((mkRat (761369) 1000000))⟩,
    ⟨346, true, ((mkRat (3123) 20000))⟩,
    ⟨489, true, ((mkRat (60357) 500000))⟩,
    ⟨146, true, ((mkRat (25961) 250000))⟩,
    ⟨169, true, ((mkRat (144249) 1000000))⟩,
    ⟨468, true, ((mkRat (20683) 100000))⟩,
    ⟨469, true, ((mkRat (135857) 1000000))⟩,
    ⟨156, true, ((mkRat (100821) 1000000))⟩,
    ⟨19, true, ((mkRat (330983) 1000000))⟩,
    ⟨159, true, ((mkRat (119751) 1000000))⟩,
    ⟨267, true, ((mkRat (56167) 500000))⟩,
    ⟨367, true, ((mkRat (29717) 250000))⟩,
    ⟨149, true, ((mkRat (12263) 125000))⟩,
    ⟨239, true, ((mkRat (25519) 200000))⟩,
    ⟨279, true, ((mkRat (11373) 100000))⟩,
    ⟨46, false, ((mkRat (741611) 1000000))⟩,
    ⟨37, true, ((mkRat (76217) 250000))⟩,
    ⟨46, true, ((mkRat (75117) 250000))⟩,
    ⟨48, true, ((mkRat (83233) 250000))⟩,
    ⟨49, true, ((mkRat (327593) 1000000))⟩,
    ⟨129, true, ((mkRat (330249) 1000000))⟩,
    ⟨234, true, ((mkRat (6843) 20000))⟩,
    ⟨248, true, ((mkRat (39283) 100000))⟩,
    ⟨249, true, ((mkRat (321857) 1000000))⟩,
    ⟨257, true, ((mkRat (16819) 50000))⟩,
    ⟨348, true, ((mkRat (153357) 500000))⟩,
    ⟨467, true, ((mkRat (321857) 1000000))⟩,
    ⟨267, true, ((mkRat (7021) 62500))⟩,
    ⟨134, true, ((mkRat (27181) 200000))⟩,
    ⟨124, true, ((mkRat (120199) 1000000))⟩,
    ⟨147, true, ((mkRat (96321) 1000000))⟩,
    ⟨25, true, ((mkRat (99177) 1000000))⟩,
    ⟨245, true, ((mkRat (25407) 200000))⟩,
    ⟨157, true, ((mkRat (167033) 1000000))⟩,
    ⟨135, true, ((mkRat (145867) 1000000))⟩,
    ⟨139, true, ((mkRat (27849) 250000))⟩,
    ⟨136, true, ((mkRat (59159) 500000))⟩,
    ⟨567, true, ((mkRat (131259) 1000000))⟩,
    ⟨12, true, ((mkRat (285177) 1000000))⟩,
    ⟨359, true, ((mkRat (129659) 1000000))⟩,
    ⟨456, true, ((mkRat (114763) 1000000))⟩,
    ⟨459, true, ((mkRat (143139) 1000000))⟩,
    ⟨458, true, ((mkRat (149287) 1000000))⟩,
    ⟨345, true, ((mkRat (236653) 1000000))⟩,
    ⟨249, false, ((mkRat (668669) 1000000))⟩,
    ⟨35, false, ((mkRat (165277) 250000))⟩,
    ⟨16, false, ((mkRat (757559) 1000000))⟩,
    ⟨346, true, ((mkRat (19601) 125000))⟩,
    ⟨489, true, ((mkRat (122503) 1000000))⟩,
    ⟨146, true, ((mkRat (51989) 500000))⟩,
    ⟨169, true, ((mkRat (73489) 500000))⟩,
    ⟨468, true, ((mkRat (106041) 500000))⟩,
    ⟨469, true, ((mkRat (136693) 1000000))⟩,
    ⟨156, true, ((mkRat (2521) 25000))⟩,
    ⟨19, true, ((mkRat (166817) 500000))⟩,
    ⟨159, true, ((mkRat (60067) 500000))⟩,
    ⟨267, true, ((mkRat (5617) 50000))⟩,
    ⟨367, true, ((mkRat (118869) 1000000))⟩,
    ⟨149, true, ((mkRat (49087) 500000))⟩,
    ⟨239, true, ((mkRat (128141) 1000000))⟩,
    ⟨46, false, ((mkRat (740953) 1000000))⟩,
    ⟨37, true, ((mkRat (304869) 1000000))⟩,
    ⟨46, true, ((mkRat (300763) 1000000))⟩,
    ⟨48, true, ((mkRat (335287) 1000000))⟩,
    ⟨49, true, ((mkRat (329139) 1000000))⟩,
    ⟨129, true, ((mkRat (166489) 500000))⟩,
    ⟨234, true, ((mkRat (42851) 125000))⟩,
    ⟨248, true, ((mkRat (199041) 500000))⟩,
    ⟨249, true, ((mkRat (322693) 1000000))⟩,
    ⟨257, true, ((mkRat (336599) 1000000))⟩,
    ⟨348, true, ((mkRat (308503) 1000000))⟩,
    ⟨467, true, ((mkRat (322693) 1000000))⟩,
    ⟨134, true, ((mkRat (13611) 100000))⟩,
    ⟨124, true, ((mkRat (60109) 500000))⟩,
    ⟨147, true, ((mkRat (96323) 1000000))⟩,
    ⟨25, true, ((mkRat (49607) 500000))⟩,
    ⟨245, true, ((mkRat (397) 3125))⟩,
    ⟨157, true, ((mkRat (33411) 200000))⟩,
    ⟨135, true, ((mkRat (73011) 500000))⟩,
    ⟨139, true, ((mkRat (55719) 500000))⟩,
    ⟨136, true, ((mkRat (118321) 1000000))⟩,
    ⟨567, true, ((mkRat (65647) 500000))⟩,
    ⟨24, true, ((mkRat (159627) 500000))⟩,
    ⟨359, true, ((mkRat (129747) 1000000))⟩,
    ⟨456, true, ((mkRat (114807) 1000000))⟩,
    ⟨459, true, ((mkRat (17929) 125000))⟩,
    ⟨458, true, ((mkRat (149849) 1000000))⟩,
    ⟨345, true, ((mkRat (59353) 250000))⟩,
    ⟨249, false, ((mkRat (334333) 500000))⟩,
    ⟨35, false, ((mkRat (660349) 1000000))⟩,
    ⟨16, false, ((mkRat (756911) 1000000))⟩,
    ⟨346, true, ((mkRat (19637) 125000))⟩,
    ⟨489, true, ((mkRat (123019) 1000000))⟩,
    ⟨146, true, ((mkRat (104013) 1000000))⟩,
    ⟨169, true, ((mkRat (73747) 500000))⟩,
    ⟨468, true, ((mkRat (21357) 100000))⟩,
    ⟨469, true, ((mkRat (136869) 1000000))⟩,
    ⟨156, true, ((mkRat (50421) 500000))⟩,
    ⟨159, true, ((mkRat (120213) 1000000))⟩,
    ⟨267, true, ((mkRat (112341) 1000000))⟩,
    ⟨149, true, ((mkRat (98199) 1000000))⟩,
    ⟨239, true, ((mkRat (64117) 500000))⟩,
    ⟨279, true, ((mkRat (113731) 1000000))⟩,
    ⟨27, true, ((mkRat (298341) 1000000))⟩,
    ⟨46, false, ((mkRat (148133) 200000))⟩,
    ⟨46, true, ((mkRat (300807) 1000000))⟩,
    ⟨48, true, ((mkRat (335849) 1000000))⟩,
    ⟨49, true, ((mkRat (41179) 125000))⟩,
    ⟨129, true, ((mkRat (166747) 500000))⟩,
    ⟨234, true, ((mkRat (42887) 125000))⟩,
    ⟨248, true, ((mkRat (39957) 100000))⟩,
    ⟨249, true, ((mkRat (322869) 1000000))⟩,
    ⟨257, true, ((mkRat (67327) 200000))⟩,
    ⟨348, true, ((mkRat (309019) 1000000))⟩,
    ⟨467, true, ((mkRat (322869) 1000000))⟩,
    ⟨134, true, ((mkRat (13617) 100000))⟩,
    ⟨124, true, ((mkRat (120219) 1000000))⟩,
    ⟨25, true, ((mkRat (6201) 62500))⟩,
    ⟨245, true, ((mkRat (127041) 1000000))⟩,
    ⟨157, true, ((mkRat (83529) 500000))⟩,
    ⟨135, true, ((mkRat (146081) 1000000))⟩,
    ⟨139, true, ((mkRat (27863) 250000))⟩,
    ⟨567, true, ((mkRat (1313) 10000))⟩,
    ⟨257, true, ((mkRat (336641) 1000000))⟩,
    ⟨359, true, ((mkRat (129767) 1000000))⟩,
    ⟨456, true, ((mkRat (22963) 200000))⟩,
    ⟨459, true, ((mkRat (71749) 500000))⟩,
    ⟨458, true, ((mkRat (149997) 1000000))⟩,
    ⟨345, true, ((mkRat (237581) 1000000))⟩,
    ⟨35, false, ((mkRat (33009) 50000))⟩,
    ⟨16, false, ((mkRat (189157) 250000))⟩,
    ⟨136, true, ((mkRat (59171) 500000))⟩,
    ⟨346, true, ((mkRat (3929) 25000))⟩,
    ⟨489, true, ((mkRat (61583) 500000))⟩,
    ⟨146, true, ((mkRat (104023) 1000000))⟩,
    ⟨169, true, ((mkRat (147597) 1000000))⟩,
    ⟨468, true, ((mkRat (106993) 500000))⟩,
    ⟨469, true, ((mkRat (136907) 1000000))⟩,
    ⟨156, true, ((mkRat (100843) 1000000))⟩,
    ⟨159, true, ((mkRat (120229) 1000000))⟩,
    ⟨149, true, ((mkRat (49103) 500000))⟩,
    ⟨239, true, ((mkRat (5131) 40000))⟩,
    ⟨46, false, ((mkRat (740601) 1000000))⟩,
    ⟨46, true, ((mkRat (60163) 200000))⟩,
    ⟨48, true, ((mkRat (335997) 1000000))⟩,
    ⟨49, true, ((mkRat (164749) 500000))⟩,
    ⟨129, true, ((mkRat (333597) 1000000))⟩,
    ⟨248, true, ((mkRat (199993) 500000))⟩,
    ⟨249, true, ((mkRat (322907) 1000000))⟩,
    ⟨348, true, ((mkRat (154583) 500000))⟩,
    ⟨134, true, ((mkRat (136187) 1000000))⟩,
    ⟨124, true, ((mkRat (6011) 50000))⟩,
    ⟨157, true, ((mkRat (167059) 1000000))⟩,
    ⟨135, true, ((mkRat (73049) 500000))⟩,
    ⟨139, true, ((mkRat (3483) 31250))⟩,
    ⟨359, true, ((mkRat (64887) 500000))⟩,
    ⟨456, true, ((mkRat (114817) 1000000))⟩,
    ⟨459, true, ((mkRat (71757) 500000))⟩,
    ⟨458, true, ((mkRat (150037) 1000000))⟩,
    ⟨345, true, ((mkRat (5941) 25000))⟩,
    ⟨35, false, ((mkRat (660121) 1000000))⟩,
    ⟨16, false, ((mkRat (151313) 200000))⟩,
    ⟨136, true, ((mkRat (23671) 200000))⟩,
    ⟨346, true, ((mkRat (78591) 500000))⟩,
    ⟨489, true, ((mkRat (123207) 1000000))⟩,
    ⟨146, true, ((mkRat (52013) 500000))⟩,
    ⟨169, true, ((mkRat (147619) 1000000))⟩,
    ⟨468, true, ((mkRat (107051) 500000))⟩,
    ⟨469, true, ((mkRat (34229) 250000))⟩,
    ⟨159, true, ((mkRat (120233) 1000000))⟩,
    ⟨149, true, ((mkRat (3069) 31250))⟩,
    ⟨46, false, ((mkRat (740579) 1000000))⟩,
    ⟨46, true, ((mkRat (300817) 1000000))⟩,
    ⟨48, true, ((mkRat (336037) 1000000))⟩,
    ⟨49, true, ((mkRat (164757) 500000))⟩,
    ⟨129, true, ((mkRat (333619) 1000000))⟩,
    ⟨248, true, ((mkRat (200051) 500000))⟩,
    ⟨249, true, ((mkRat (80729) 250000))⟩,
    ⟨348, true, ((mkRat (309207) 1000000))⟩,
    ⟨134, true, ((mkRat (136191) 1000000))⟩,
    ⟨135, true, ((mkRat (146103) 1000000))⟩,
    ⟨139, true, ((mkRat (111457) 1000000))⟩,
    ⟨456, true, ((mkRat (57409) 500000))⟩,
    ⟨459, true, ((mkRat (71759) 500000))⟩,
    ⟨458, true, ((mkRat (150049) 1000000))⟩,
    ⟨345, true, ((mkRat (118827) 500000))⟩,
    ⟨35, false, ((mkRat (660107) 1000000))⟩,
    ⟨136, true, ((mkRat (59179) 500000))⟩,
    ⟨346, true, ((mkRat (157187) 1000000))⟩,
    ⟨489, true, ((mkRat (61609) 500000))⟩,
    ⟨169, true, ((mkRat (147623) 1000000))⟩,
    ⟨468, true, ((mkRat (107067) 500000))⟩,
    ⟨469, true, ((mkRat (68459) 500000))⟩,
    ⟨46, false, ((mkRat (370287) 500000))⟩,
    ⟨46, true, ((mkRat (150409) 500000))⟩,
    ⟨48, true, ((mkRat (336049) 1000000))⟩,
    ⟨49, true, ((mkRat (164759) 500000))⟩,
    ⟨129, true, ((mkRat (333623) 1000000))⟩,
    ⟨248, true, ((mkRat (200067) 500000))⟩,
    ⟨249, true, ((mkRat (161459) 500000))⟩,
    ⟨348, true, ((mkRat (154609) 500000))⟩,
    ⟨135, true, ((mkRat (29221) 200000))⟩,
    ⟨459, true, ((mkRat (143519) 1000000))⟩,
    ⟨458, true, ((mkRat (37513) 250000))⟩,
    ⟨489, true, ((mkRat (123221) 1000000))⟩,
    ⟨169, true, ((mkRat (18453) 125000))⟩,
    ⟨468, true, ((mkRat (214143) 1000000))⟩,
    ⟨48, true, ((mkRat (84013) 250000))⟩,
    ⟨49, true, ((mkRat (329519) 1000000))⟩,
    ⟨129, true, ((mkRat (41703) 125000))⟩,
    ⟨167, true, ((mkRat (41703) 125000))⟩,
    ⟨248, true, ((mkRat (400143) 1000000))⟩,
    ⟨348, true, ((mkRat (309221) 1000000))⟩,
    ⟨458, true, ((mkRat (150053) 1000000))⟩,
    ⟨489, true, ((mkRat (61611) 500000))⟩,
    ⟨468, true, ((mkRat (107073) 500000))⟩,
    ⟨248, true, ((mkRat (200073) 500000))⟩]
theorem bittt_node_rmpppmmmmpppmmmmmmStage0Records_eq : bittt_node_rmpppmmmmpppmmmmmmStage0Records = bittt_node_rmpppmmmmpppmmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area0_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area1_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area2_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area3_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area4_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area5_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area6_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area7_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area8_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area9_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area10_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area11_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area12_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area13_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area14_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area15_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area16_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area17_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area18_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area19_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area20_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area21_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area22_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area23_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area24_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area25_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records (300,8) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Area_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.area.check .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 8)] bittt_node_rmpppmmmmpppmmmmmmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmStage0Area0_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area1_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area2_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area3_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area4_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area5_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area6_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area7_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area8_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area9_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area10_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area11_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area12_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area13_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area14_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area15_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area16_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area17_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area18_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area19_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area20_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area21_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area22_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area23_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area24_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Area25_checked]

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors (24,3)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Factors_checked : bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmStage0Factors0_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Factors1_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Factors2_checked, bittt_node_rmpppmmmmpppmmmmmmStage0Factors3_checked]

def bittt_node_rmpppmmmmpppmmmmmmStage0CutData1 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmmmmmmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (973843) 1000000)), ((mkRat (338369) 1000000), (mkRat (960089) 1000000)), ((mkRat (48429) 500000), (mkRat (100211) 250000)), ((mkRat (23847) 250000), (mkRat (150829) 500000)), ((mkRat (60363) 500000), (mkRat (530633) 1000000)), ((mkRat (290689) 1000000), (mkRat (755423) 1000000)), ((mkRat (312561) 1000000), (mkRat (857403) 1000000)), ((mkRat (61637) 500000), (mkRat (155579) 250000)), ((mkRat (204533) 250000), 1), ((mkRat (405277) 1000000), (mkRat (881701) 1000000)), ((mkRat (247767) 500000), (mkRat (88151) 100000)), ((mkRat (23187) 31250), 1), ((mkRat (355333) 1000000), (mkRat (88151) 100000)), ((mkRat (317961) 1000000), (mkRat (421637) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0CutData1 = some bittt_node_rmpppmmmmpppmmmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage0CutData2 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppmmmmmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (973843) 1000000)), ((mkRat (338369) 1000000), (mkRat (960089) 1000000)), ((mkRat (48429) 500000), (mkRat (100211) 250000)), ((mkRat (23847) 250000), (mkRat (150829) 500000)), ((mkRat (60363) 500000), (mkRat (530633) 1000000)), ((mkRat (290689) 1000000), (mkRat (377261) 500000)), ((mkRat (4884) 15625), (mkRat (857403) 1000000)), ((mkRat (61637) 500000), (mkRat (155579) 250000)), ((mkRat (204533) 250000), 1), ((mkRat (405277) 1000000), (mkRat (881701) 1000000)), ((mkRat (247767) 500000), (mkRat (88151) 100000)), ((mkRat (23187) 31250), 1), ((mkRat (44981) 125000), (mkRat (88151) 100000)), ((mkRat (317961) 1000000), (mkRat (421627) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage0CutBox1 bittt_node_rmpppmmmmpppmmmmmmStage0CutData2 = some bittt_node_rmpppmmmmpppmmmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage0CutData3 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppmmmmmmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (973843) 1000000)), ((mkRat (338369) 1000000), (mkRat (960089) 1000000)), ((mkRat (48429) 500000), (mkRat (100211) 250000)), ((mkRat (95497) 1000000), (mkRat (150829) 500000)), ((mkRat (60363) 500000), (mkRat (265279) 500000)), ((mkRat (290689) 1000000), (mkRat (377261) 500000)), ((mkRat (4884) 15625), (mkRat (857403) 1000000)), ((mkRat (61637) 500000), (mkRat (305709) 500000)), ((mkRat (204533) 250000), 1), ((mkRat (405277) 1000000), (mkRat (881701) 1000000)), ((mkRat (247767) 500000), (mkRat (88151) 100000)), ((mkRat (185499) 250000), 1), ((mkRat (57049) 125000), (mkRat (88151) 100000)), ((mkRat (317961) 1000000), (mkRat (421627) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage0CutBox2 bittt_node_rmpppmmmmpppmmmmmmStage0CutData3 = some bittt_node_rmpppmmmmpppmmmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage0CutData4 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppmmmmmmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (973843) 1000000)), ((mkRat (338369) 1000000), (mkRat (479101) 500000)), ((mkRat (48429) 500000), (mkRat (100211) 250000)), ((mkRat (95497) 1000000), (mkRat (150829) 500000)), ((mkRat (60363) 500000), (mkRat (265279) 500000)), ((mkRat (290689) 1000000), (mkRat (377261) 500000)), ((mkRat (4884) 15625), (mkRat (857403) 1000000)), ((mkRat (61637) 500000), (mkRat (305709) 500000)), ((mkRat (204557) 250000), 1), ((mkRat (202657) 500000), (mkRat (440841) 500000)), ((mkRat (495643) 1000000), (mkRat (88151) 100000)), ((mkRat (185499) 250000), 1), ((mkRat (57049) 125000), (mkRat (88151) 100000)), ((mkRat (317961) 1000000), (mkRat (421627) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage0CutBox3 bittt_node_rmpppmmmmpppmmmmmmStage0CutData4 = some bittt_node_rmpppmmmmpppmmmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage0CutData5 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppmmmmmmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (973843) 1000000)), ((mkRat (338369) 1000000), (mkRat (479101) 500000)), ((mkRat (48429) 500000), (mkRat (100211) 250000)), ((mkRat (95497) 1000000), (mkRat (150829) 500000)), ((mkRat (120759) 1000000), (mkRat (265279) 500000)), ((mkRat (290689) 1000000), (mkRat (75409) 100000)), ((mkRat (4884) 15625), (mkRat (857403) 1000000)), ((mkRat (61637) 500000), (mkRat (305709) 500000)), ((mkRat (204557) 250000), 1), ((mkRat (202657) 500000), (mkRat (440841) 500000)), ((mkRat (495643) 1000000), (mkRat (88151) 100000)), ((mkRat (185499) 250000), 1), ((mkRat (57049) 125000), (mkRat (88151) 100000)), ((mkRat (79497) 250000), (mkRat (419391) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage0CutBox4 bittt_node_rmpppmmmmpppmmmmmmStage0CutData5 = some bittt_node_rmpppmmmmpppmmmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage0CutData6 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmpppmmmmmmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (973843) 1000000)), ((mkRat (338369) 1000000), (mkRat (479101) 500000)), ((mkRat (48429) 500000), (mkRat (100193) 250000)), ((mkRat (95497) 1000000), (mkRat (150829) 500000)), ((mkRat (120759) 1000000), (mkRat (265279) 500000)), ((mkRat (290689) 1000000), (mkRat (75409) 100000)), ((mkRat (31259) 100000), (mkRat (213937) 250000)), ((mkRat (61637) 500000), (mkRat (305709) 500000)), ((mkRat (204557) 250000), 1), ((mkRat (202657) 500000), (mkRat (440841) 500000)), ((mkRat (495643) 1000000), (mkRat (88151) 100000)), ((mkRat (185499) 250000), 1), ((mkRat (45757) 100000), (mkRat (88151) 100000)), ((mkRat (64641) 200000), (mkRat (419391) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage0CutBox5 bittt_node_rmpppmmmmpppmmmmmmStage0CutData6 = some bittt_node_rmpppmmmmpppmmmmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage0CutData7 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmpppmmmmmmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (973843) 1000000)), ((mkRat (338369) 1000000), (mkRat (958099) 1000000)), ((mkRat (3033) 31250), (mkRat (100193) 250000)), ((mkRat (95497) 1000000), (mkRat (150829) 500000)), ((mkRat (120759) 1000000), (mkRat (52937) 100000)), ((mkRat (290689) 1000000), (mkRat (75409) 100000)), ((mkRat (31259) 100000), (mkRat (213937) 250000)), ((mkRat (61637) 500000), (mkRat (305709) 500000)), ((mkRat (204557) 250000), 1), ((mkRat (202657) 500000), (mkRat (440841) 500000)), ((mkRat (495643) 1000000), (mkRat (881473) 1000000)), ((mkRat (148421) 200000), 1), ((mkRat (45757) 100000), (mkRat (88151) 100000)), ((mkRat (64641) 200000), (mkRat (419391) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage0CutBox6 bittt_node_rmpppmmmmpppmmmmmmStage0CutData7 = some bittt_node_rmpppmmmmpppmmmmmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage0CutData8 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmpppmmmmmmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (486889) 500000)), ((mkRat (338369) 1000000), (mkRat (958099) 1000000)), ((mkRat (3033) 31250), (mkRat (100193) 250000)), ((mkRat (95497) 1000000), (mkRat (150829) 500000)), ((mkRat (120759) 1000000), (mkRat (52937) 100000)), ((mkRat (1817) 6250), (mkRat (94247) 125000)), ((mkRat (31259) 100000), (mkRat (213937) 250000)), ((mkRat (61637) 500000), (mkRat (305709) 500000)), ((mkRat (204557) 250000), 1), ((mkRat (50689) 125000), (mkRat (440841) 500000)), ((mkRat (495643) 1000000), (mkRat (881473) 1000000)), ((mkRat (148421) 200000), 1), ((mkRat (45757) 100000), (mkRat (881473) 1000000)), ((mkRat (64641) 200000), (mkRat (419391) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage0CutBox7 bittt_node_rmpppmmmmpppmmmmmmStage0CutData8 = some bittt_node_rmpppmmmmpppmmmmmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage0CutData9 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmpppmmmmmmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (486889) 500000)), ((mkRat (338369) 1000000), (mkRat (958099) 1000000)), ((mkRat (3033) 31250), (mkRat (100193) 250000)), ((mkRat (95497) 1000000), (mkRat (150829) 500000)), ((mkRat (120759) 1000000), (mkRat (52937) 100000)), ((mkRat (1817) 6250), (mkRat (94247) 125000)), ((mkRat (31259) 100000), (mkRat (855649) 1000000)), ((mkRat (61669) 500000), (mkRat (305683) 500000)), ((mkRat (204557) 250000), 1), ((mkRat (50689) 125000), (mkRat (440841) 500000)), ((mkRat (495643) 1000000), (mkRat (881473) 1000000)), ((mkRat (148421) 200000), 1), ((mkRat (45757) 100000), (mkRat (881473) 1000000)), ((mkRat (323409) 1000000), (mkRat (419319) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage0CutBox8 bittt_node_rmpppmmmmpppmmmmmmStage0CutData9 = some bittt_node_rmpppmmmmpppmmmmmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage0CutData10 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.updates.drop 45).take 2
def bittt_node_rmpppmmmmpppmmmmmmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (486889) 500000)), ((mkRat (338369) 1000000), (mkRat (958099) 1000000)), ((mkRat (3033) 31250), (mkRat (100193) 250000)), ((mkRat (95497) 1000000), (mkRat (150829) 500000)), ((mkRat (120759) 1000000), (mkRat (264647) 500000)), ((mkRat (1817) 6250), (mkRat (94247) 125000)), ((mkRat (31259) 100000), (mkRat (855649) 1000000)), ((mkRat (61669) 500000), (mkRat (305683) 500000)), ((mkRat (204557) 250000), 1), ((mkRat (50689) 125000), (mkRat (440841) 500000)), ((mkRat (495643) 1000000), (mkRat (881473) 1000000)), ((mkRat (148421) 200000), 1), ((mkRat (91521) 200000), (mkRat (881473) 1000000)), ((mkRat (323409) 1000000), (mkRat (419319) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage0CutBox9 bittt_node_rmpppmmmmpppmmmmmmStage0CutData10 = some bittt_node_rmpppmmmmpppmmmmmmStage0CutBox10 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.updates = some bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmmmmmmStage0CutData1 ++ (bittt_node_rmpppmmmmpppmmmmmmStage0CutData2 ++ (bittt_node_rmpppmmmmpppmmmmmmStage0CutData3 ++ (bittt_node_rmpppmmmmpppmmmmmmStage0CutData4 ++ (bittt_node_rmpppmmmmpppmmmmmmStage0CutData5 ++ (bittt_node_rmpppmmmmpppmmmmmmStage0CutData6 ++ (bittt_node_rmpppmmmmpppmmmmmmStage0CutData7 ++ (bittt_node_rmpppmmmmpppmmmmmmStage0CutData8 ++ (bittt_node_rmpppmmmmpppmmmmmmStage0CutData9 ++ (bittt_node_rmpppmmmmpppmmmmmmStage0CutData10)))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmmmmmmStage0CutBox10 = bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage0Input updates = some bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmStage0Cut9_checked (bittt_node_rmpppmmmmpppmmmmmmStage0Cut10_checked)))))))))))

theorem bittt_node_rmpppmmmmpppmmmmmmStage0Coordinate_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage0.coordinate.check .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmmmmmStage0Factors_checked bittt_node_rmpppmmmmpppmmmmmmStage0Cuts_checked

theorem bittt_node_rmpppmmmmpppmmmmmmStage0_checked : bittt_node_rmpppmmmmpppmmmmmmStage0.check .bittt bittt_node_rmpppmmmmpppmmmmmmStage0Input (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmmmmmStage0Signs_checked bittt_node_rmpppmmmmpppmmmmmmStage0Area_checked (bittt_node_rmpppmmmmpppmmmmmmStage0Records_eq ▸ bittt_node_rmpppmmmmpppmmmmmmStage0Coordinate_checked)

def bittt_node_rmpppmmmmpppmmmmmmStage1Input : Box := [((mkRat (347) 500), (mkRat (486889) 500000)), ((mkRat (338369) 1000000), (mkRat (958099) 1000000)), ((mkRat (3033) 31250), (mkRat (100193) 250000)), ((mkRat (95497) 1000000), (mkRat (150829) 500000)), ((mkRat (120759) 1000000), (mkRat (264647) 500000)), ((mkRat (1817) 6250), (mkRat (94247) 125000)), ((mkRat (31259) 100000), (mkRat (855649) 1000000)), ((mkRat (61669) 500000), (mkRat (305683) 500000)), ((mkRat (204557) 250000), 1), ((mkRat (50689) 125000), (mkRat (440841) 500000)), ((mkRat (495643) 1000000), (mkRat (881473) 1000000)), ((mkRat (148421) 200000), 1), ((mkRat (91521) 200000), (mkRat (881473) 1000000)), ((mkRat (323409) 1000000), (mkRat (419319) 500000))]

def bittt_node_rmpppmmmmpppmmmmmmStage1Facts0 : List SFact := (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))

def bittt_node_rmpppmmmmpppmmmmmmStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmmmmStage1Facts1 : List SFact := bittt_node_rmpppmmmmpppmmmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmStage1Facts0
theorem bittt_node_rmpppmmmmpppmmmmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts0 bittt_node_rmpppmmmmpppmmmmmmStage1SignData1 = some bittt_node_rmpppmmmmpppmmmmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmmmmStage1Facts2 : List SFact := bittt_node_rmpppmmmmpppmmmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmStage1Facts1
theorem bittt_node_rmpppmmmmpppmmmmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts1 bittt_node_rmpppmmmmpppmmmmmmStage1SignData2 = some bittt_node_rmpppmmmmpppmmmmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmmmmStage1Facts3 : List SFact := bittt_node_rmpppmmmmpppmmmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmStage1Facts2
theorem bittt_node_rmpppmmmmpppmmmmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts2 bittt_node_rmpppmmmmpppmmmmmmStage1SignData3 = some bittt_node_rmpppmmmmpppmmmmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmmmmStage1Facts4 : List SFact := bittt_node_rmpppmmmmpppmmmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmStage1Facts3
theorem bittt_node_rmpppmmmmpppmmmmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts3 bittt_node_rmpppmmmmpppmmmmmmStage1SignData4 = some bittt_node_rmpppmmmmpppmmmmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmStage1.signs.drop 32).take 6
def bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 : List SFact := bittt_node_rmpppmmmmpppmmmmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmStage1Facts4
theorem bittt_node_rmpppmmmmpppmmmmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts4 bittt_node_rmpppmmmmpppmmmmmmStage1SignData5 = some bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts0 bittt_node_rmpppmmmmpppmmmmmmStage1.signs = some bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppmmmmmmStage1SignData1 ++ (bittt_node_rmpppmmmmpppmmmmmmStage1SignData2 ++ (bittt_node_rmpppmmmmpppmmmmmmStage1SignData3 ++ (bittt_node_rmpppmmmmpppmmmmmmStage1SignData4 ++ (bittt_node_rmpppmmmmpppmmmmmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts0 steps = some bittt_node_rmpppmmmmpppmmmmmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmStage1Signs4_checked (bittt_node_rmpppmmmmpppmmmmmmStage1Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage1.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Seeds9_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage1.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Seeds10_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage1.area.seeds (80,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Seeds_checked : bittt_node_rmpppmmmmpppmmmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmStage1Seeds0_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Seeds1_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Seeds2_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Seeds3_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Seeds4_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Seeds5_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Seeds6_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Seeds7_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Seeds8_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Seeds9_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Seeds10_checked]

def bittt_node_rmpppmmmmpppmmmmmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (31757787) 100000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (338369) 1000000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (109887990003) 125000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨257, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (466487864011) 500000000000))⟩,
    ⟨13, false, ((mkRat (486889) 500000))⟩,
    ⟨14, false, ((mkRat (73436980981) 250000000000))⟩,
    ⟨17, false, ((mkRat (486889) 500000))⟩,
    ⟨18, false, ((mkRat (429179507497) 500000000000))⟩,
    ⟨24, false, ((mkRat (958099) 1000000))⟩,
    ⟨27, false, ((mkRat (422369321259) 500000000000))⟩,
    ⟨34, false, ((mkRat (30960357599) 31250000000))⟩,
    ⟨35, false, ((mkRat (23195487953) 31250000000))⟩,
    ⟨47, false, ((mkRat (120159352567) 125000000000))⟩,
    ⟨48, false, ((mkRat (162120839763) 200000000000))⟩,
    ⟨127, false, ((mkRat (14728368259) 15625000000))⟩,
    ⟨157, false, ((mkRat (10499009049) 15625000000))⟩,
    ⟨234, false, ((mkRat (23717728037) 31250000000))⟩,
    ⟨235, false, ((mkRat (36629118111) 62500000000))⟩,
    ⟨247, false, ((mkRat (54735429419) 62500000000))⟩,
    ⟨248, false, ((mkRat (98247) 125000))⟩,
    ⟨257, false, ((mkRat (48116247141) 62500000000))⟩,
    ⟨347, false, ((mkRat (354848285439) 500000000000))⟩,
    ⟨358, false, ((mkRat (24092217893) 31250000000))⟩,
    ⟨457, false, ((mkRat (159639234631) 250000000000))⟩,
    ⟨467, false, ((mkRat (689767) 1000000))⟩,
    ⟨249, false, ((mkRat (689767) 1000000))⟩,
    ⟨25, true, ((mkRat (52009) 500000))⟩,
    ⟨135, true, ((mkRat (96989) 1000000))⟩,
    ⟨134, true, ((mkRat (5271) 50000))⟩,
    ⟨124, true, ((mkRat (4357) 40000))⟩,
    ⟨245, true, ((mkRat (100711) 1000000))⟩,
    ⟨267, true, ((mkRat (106109) 1000000))⟩,
    ⟨345, true, ((mkRat (117763) 1000000))⟩,
    ⟨346, true, ((mkRat (124901) 1000000))⟩,
    ⟨134, true, ((mkRat (33217) 250000))⟩,
    ⟨124, true, ((mkRat (57871) 500000))⟩,
    ⟨147, true, ((mkRat (23953) 250000))⟩,
    ⟨279, true, ((mkRat (107877) 1000000))⟩,
    ⟨245, true, ((mkRat (126001) 1000000))⟩,
    ⟨135, true, ((mkRat (27899) 200000))⟩,
    ⟨157, true, ((mkRat (161811) 1000000))⟩,
    ⟨169, true, ((mkRat (117359) 1000000))⟩,
    ⟨468, true, ((mkRat (34459) 250000))⟩,
    ⟨469, true, ((mkRat (117359) 1000000))⟩,
    ⟨136, true, ((mkRat (114617) 1000000))⟩,
    ⟨458, true, ((mkRat (46629) 500000))⟩,
    ⟨456, true, ((mkRat (105529) 1000000))⟩,
    ⟨567, true, ((mkRat (132157) 1000000))⟩,
    ⟨12, true, ((mkRat (145009) 500000))⟩,
    ⟨46, true, ((mkRat (291529) 1000000))⟩,
    ⟨48, true, ((mkRat (139629) 500000))⟩,
    ⟨129, true, ((mkRat (303359) 1000000))⟩,
    ⟨167, true, ((mkRat (303359) 1000000))⟩,
    ⟨234, true, ((mkRat (310901) 1000000))⟩,
    ⟨248, true, ((mkRat (80959) 250000))⟩,
    ⟨249, true, ((mkRat (303359) 1000000))⟩,
    ⟨467, true, ((mkRat (303359) 1000000))⟩,
    ⟨345, true, ((mkRat (9) 40))⟩,
    ⟨456, true, ((mkRat (112789) 1000000))⟩,
    ⟨459, true, ((mkRat (132509) 1000000))⟩,
    ⟨458, true, ((mkRat (27489) 200000))⟩,
    ⟨46, false, ((mkRat (385309) 500000))⟩,
    ⟨249, false, ((mkRat (665119) 1000000))⟩,
    ⟨35, false, ((mkRat (168183) 250000))⟩,
    ⟨136, true, ((mkRat (14403) 125000))⟩,
    ⟨346, true, ((mkRat (152633) 1000000))⟩,
    ⟨359, true, ((mkRat (120223) 1000000))⟩,
    ⟨489, true, ((mkRat (57887) 500000))⟩,
    ⟨146, true, ((mkRat (20587) 200000))⟩,
    ⟨468, true, ((mkRat (37897) 200000))⟩,
    ⟨469, true, ((mkRat (2653) 20000))⟩,
    ⟨156, true, ((mkRat (100307) 1000000))⟩,
    ⟨19, true, ((mkRat (322103) 1000000))⟩,
    ⟨159, true, ((mkRat (23367) 200000))⟩,
    ⟨467, false, ((mkRat (328757) 500000))⟩,
    ⟨267, true, ((mkRat (56061) 500000))⟩,
    ⟨367, true, ((mkRat (119007) 1000000))⟩,
    ⟨169, true, ((mkRat (130809) 1000000))⟩,
    ⟨149, true, ((mkRat (97809) 1000000))⟩,
    ⟨239, true, ((mkRat (6191) 50000))⟩,
    ⟨279, true, ((mkRat (114019) 1000000))⟩,
    ⟨46, false, ((mkRat (745099) 1000000))⟩,
    ⟨37, true, ((mkRat (305007) 1000000))⟩,
    ⟨46, true, ((mkRat (298789) 1000000))⟩,
    ⟨48, true, ((mkRat (64689) 200000))⟩,
    ⟨49, true, ((mkRat (318509) 1000000))⟩,
    ⟨129, true, ((mkRat (316809) 1000000))⟩,
    ⟨234, true, ((mkRat (338633) 1000000))⟩,
    ⟨248, true, ((mkRat (75097) 200000))⟩,
    ⟨249, true, ((mkRat (6373) 20000))⟩,
    ⟨257, true, ((mkRat (337279) 1000000))⟩,
    ⟨348, true, ((mkRat (150887) 500000))⟩,
    ⟨467, true, ((mkRat (6373) 20000))⟩,
    ⟨267, true, ((mkRat (5649) 50000))⟩,
    ⟨134, true, ((mkRat (135481) 1000000))⟩,
    ⟨124, true, ((mkRat (5999) 50000))⟩,
    ⟨147, true, ((mkRat (96313) 1000000))⟩,
    ⟨279, true, ((mkRat (5707) 50000))⟩,
    ⟨245, true, ((mkRat (25443) 200000))⟩,
    ⟨157, true, ((mkRat (41867) 250000))⟩,
    ⟨135, true, ((mkRat (9021) 62500))⟩,
    ⟨139, true, ((mkRat (111283) 1000000))⟩,
    ⟨136, true, ((mkRat (59221) 500000))⟩,
    ⟨567, true, ((mkRat (133047) 1000000))⟩,
    ⟨16, false, ((mkRat (23823) 31250))⟩,
    ⟨359, true, ((mkRat (517) 4000))⟩,
    ⟨456, true, ((mkRat (5731) 50000))⟩,
    ⟨459, true, ((mkRat (70911) 500000))⟩,
    ⟨458, true, ((mkRat (29419) 200000))⟩,
    ⟨345, true, ((mkRat (117709) 500000))⟩,
    ⟨249, false, ((mkRat (332357) 500000))⟩,
    ⟨35, false, ((mkRat (331157) 500000))⟩,
    ⟨16, false, ((mkRat (759923) 1000000))⟩,
    ⟨346, true, ((mkRat (156497) 1000000))⟩,
    ⟨489, true, ((mkRat (12087) 100000))⟩,
    ⟨146, true, ((mkRat (52011) 500000))⟩,
    ⟨169, true, ((mkRat (144777) 1000000))⟩,
    ⟨468, true, ((mkRat (103941) 500000))⟩,
    ⟨469, true, ((mkRat (68277) 500000))⟩,
    ⟨156, true, ((mkRat (100907) 1000000))⟩,
    ⟨19, true, ((mkRat (332597) 1000000))⟩,
    ⟨159, true, ((mkRat (24019) 200000))⟩,
    ⟨267, true, ((mkRat (56533) 500000))⟩,
    ⟨367, true, ((mkRat (119023) 1000000))⟩,
    ⟨149, true, ((mkRat (24531) 250000))⟩,
    ⟨239, true, ((mkRat (63871) 500000))⟩,
    ⟨279, true, ((mkRat (14269) 125000))⟩,
    ⟨46, false, ((mkRat (148247) 200000))⟩,
    ⟨37, true, ((mkRat (305023) 1000000))⟩,
    ⟨46, true, ((mkRat (15031) 50000))⟩,
    ⟨48, true, ((mkRat (66619) 200000))⟩,
    ⟨49, true, ((mkRat (163911) 500000))⟩,
    ⟨129, true, ((mkRat (330777) 1000000))⟩,
    ⟨234, true, ((mkRat (342497) 1000000))⟩,
    ⟨248, true, ((mkRat (196941) 500000))⟩,
    ⟨249, true, ((mkRat (161277) 500000))⟩,
    ⟨257, true, ((mkRat (339113) 1000000))⟩,
    ⟨348, true, ((mkRat (30687) 100000))⟩,
    ⟨467, true, ((mkRat (161277) 500000))⟩,
    ⟨267, true, ((mkRat (28267) 250000))⟩,
    ⟨134, true, ((mkRat (27213) 200000))⟩,
    ⟨124, true, ((mkRat (60131) 500000))⟩,
    ⟨147, true, ((mkRat (48173) 500000))⟩,
    ⟨279, true, ((mkRat (114153) 1000000))⟩,
    ⟨245, true, ((mkRat (1989) 15625))⟩,
    ⟨157, true, ((mkRat (83823) 500000))⟩,
    ⟨135, true, ((mkRat (36551) 250000))⟩,
    ⟨139, true, ((mkRat (111441) 1000000))⟩,
    ⟨136, true, ((mkRat (23693) 200000))⟩,
    ⟨567, true, ((mkRat (133271) 1000000))⟩,
    ⟨359, true, ((mkRat (16221) 125000))⟩,
    ⟨456, true, ((mkRat (28731) 250000))⟩,
    ⟨459, true, ((mkRat (143391) 1000000))⟩,
    ⟨458, true, ((mkRat (149473) 1000000))⟩,
    ⟨345, true, ((mkRat (23723) 100000))⟩,
    ⟨249, false, ((mkRat (664687) 1000000))⟩,
    ⟨35, false, ((mkRat (330251) 500000))⟩,
    ⟨16, false, ((mkRat (6049) 8000))⟩,
    ⟨346, true, ((mkRat (78591) 500000))⟩,
    ⟨489, true, ((mkRat (24537) 200000))⟩,
    ⟨146, true, ((mkRat (104159) 1000000))⟩,
    ⟨169, true, ((mkRat (147619) 1000000))⟩,
    ⟨468, true, ((mkRat (213233) 1000000))⟩,
    ⟨469, true, ((mkRat (137423) 1000000))⟩,
    ⟨156, true, ((mkRat (50463) 500000))⟩,
    ⟨159, true, ((mkRat (30123) 250000))⟩,
    ⟨267, true, ((mkRat (113073) 1000000))⟩,
    ⟨367, true, ((mkRat (7439) 62500))⟩,
    ⟨149, true, ((mkRat (49097) 500000))⟩,
    ⟨239, true, ((mkRat (128289) 1000000))⟩,
    ⟨27, true, ((mkRat (299073) 1000000))⟩,
    ⟨46, false, ((mkRat (14811) 20000))⟩,
    ⟨37, true, ((mkRat (4766) 15625))⟩,
    ⟨46, true, ((mkRat (75231) 250000))⟩,
    ⟨48, true, ((mkRat (335473) 1000000))⟩,
    ⟨49, true, ((mkRat (329391) 1000000))⟩,
    ⟨129, true, ((mkRat (333619) 1000000))⟩,
    ⟨234, true, ((mkRat (171591) 500000))⟩,
    ⟨248, true, ((mkRat (399233) 1000000))⟩,
    ⟨249, true, ((mkRat (323423) 1000000))⟩,
    ⟨257, true, ((mkRat (21209) 62500))⟩,
    ⟨348, true, ((mkRat (61737) 200000))⟩,
    ⟨467, true, ((mkRat (323423) 1000000))⟩,
    ⟨134, true, ((mkRat (68137) 500000))⟩,
    ⟨124, true, ((mkRat (120281) 1000000))⟩,
    ⟨147, true, ((mkRat (96349) 1000000))⟩,
    ⟨245, true, ((mkRat (63651) 500000))⟩,
    ⟨157, true, ((mkRat (41917) 250000))⟩,
    ⟨135, true, ((mkRat (29273) 200000))⟩,
    ⟨139, true, ((mkRat (27871) 250000))⟩,
    ⟨136, true, ((mkRat (29617) 250000))⟩,
    ⟨567, true, ((mkRat (33327) 250000))⟩,
    ⟨257, true, ((mkRat (339381) 1000000))⟩,
    ⟨359, true, ((mkRat (129857) 1000000))⟩,
    ⟨456, true, ((mkRat (11497) 100000))⟩,
    ⟨459, true, ((mkRat (143691) 1000000))⟩,
    ⟨458, true, ((mkRat (37511) 250000))⟩,
    ⟨345, true, ((mkRat (59499) 250000))⟩,
    ⟨35, false, ((mkRat (82467) 125000))⟩,
    ⟨16, false, ((mkRat (188863) 250000))⟩,
    ⟨346, true, ((mkRat (4921) 31250))⟩,
    ⟨489, true, ((mkRat (123213) 1000000))⟩,
    ⟨146, true, ((mkRat (26049) 250000))⟩,
    ⟨169, true, ((mkRat (74081) 500000))⟩,
    ⟨468, true, ((mkRat (5369) 25000))⟩,
    ⟨469, true, ((mkRat (17201) 125000))⟩,
    ⟨156, true, ((mkRat (100929) 1000000))⟩,
    ⟨159, true, ((mkRat (4823) 40000))⟩,
    ⟨149, true, ((mkRat (4911) 50000))⟩,
    ⟨239, true, ((mkRat (64193) 500000))⟩,
    ⟨46, false, ((mkRat (37013) 50000))⟩,
    ⟨46, true, ((mkRat (30097) 100000))⟩,
    ⟨48, true, ((mkRat (84011) 250000))⟩,
    ⟨49, true, ((mkRat (329691) 1000000))⟩,
    ⟨129, true, ((mkRat (167081) 500000))⟩,
    ⟨234, true, ((mkRat (21467) 62500))⟩,
    ⟨248, true, ((mkRat (10019) 25000))⟩,
    ⟨249, true, ((mkRat (40451) 125000))⟩,
    ⟨348, true, ((mkRat (309213) 1000000))⟩,
    ⟨134, true, ((mkRat (68167) 500000))⟩,
    ⟨124, true, ((mkRat (60141) 500000))⟩,
    ⟨157, true, ((mkRat (20959) 125000))⟩,
    ⟨135, true, ((mkRat (73213) 500000))⟩,
    ⟨139, true, ((mkRat (55749) 500000))⟩,
    ⟨359, true, ((mkRat (64939) 500000))⟩,
    ⟨456, true, ((mkRat (57489) 500000))⟩,
    ⟨459, true, ((mkRat (1797) 12500))⟩,
    ⟨458, true, ((mkRat (30039) 200000))⟩,
    ⟨345, true, ((mkRat (23817) 100000))⟩,
    ⟨35, false, ((mkRat (329781) 500000))⟩,
    ⟨16, false, ((mkRat (755167) 1000000))⟩,
    ⟨136, true, ((mkRat (59251) 500000))⟩,
    ⟨346, true, ((mkRat (78769) 500000))⟩,
    ⟨489, true, ((mkRat (30841) 250000))⟩,
    ⟨146, true, ((mkRat (20841) 200000))⟩,
    ⟨169, true, ((mkRat (148271) 1000000))⟩,
    ⟨468, true, ((mkRat (215189) 1000000))⟩,
    ⟨469, true, ((mkRat (8603) 62500))⟩,
    ⟨159, true, ((mkRat (7537) 62500))⟩,
    ⟨149, true, ((mkRat (98227) 1000000))⟩,
    ⟨239, true, ((mkRat (128427) 1000000))⟩,
    ⟨46, false, ((mkRat (370097) 500000))⟩,
    ⟨46, true, ((mkRat (150489) 500000))⟩,
    ⟨48, true, ((mkRat (67239) 200000))⟩,
    ⟨49, true, ((mkRat (2061) 6250))⟩,
    ⟨129, true, ((mkRat (334271) 1000000))⟩,
    ⟨234, true, ((mkRat (171769) 500000))⟩,
    ⟨248, true, ((mkRat (401189) 1000000))⟩,
    ⟨249, true, ((mkRat (5057) 15625))⟩,
    ⟨348, true, ((mkRat (77341) 250000))⟩,
    ⟨134, true, ((mkRat (4261) 31250))⟩,
    ⟨135, true, ((mkRat (146443) 1000000))⟩,
    ⟨139, true, ((mkRat (55751) 500000))⟩,
    ⟨359, true, ((mkRat (25977) 200000))⟩,
    ⟨456, true, ((mkRat (5749) 50000))⟩,
    ⟨459, true, ((mkRat (4493) 31250))⟩,
    ⟨458, true, ((mkRat (37559) 250000))⟩,
    ⟨345, true, ((mkRat (23823) 100000))⟩,
    ⟨35, false, ((mkRat (329751) 500000))⟩,
    ⟨16, false, ((mkRat (377551) 500000))⟩,
    ⟨136, true, ((mkRat (23703) 200000))⟩,
    ⟨346, true, ((mkRat (157561) 1000000))⟩,
    ⟨489, true, ((mkRat (61703) 500000))⟩,
    ⟨146, true, ((mkRat (6513) 62500))⟩,
    ⟨169, true, ((mkRat (74147) 500000))⟩,
    ⟨468, true, ((mkRat (215309) 1000000))⟩,
    ⟨469, true, ((mkRat (137657) 1000000))⟩,
    ⟨159, true, ((mkRat (24119) 200000))⟩,
    ⟨149, true, ((mkRat (98229) 1000000))⟩,
    ⟨239, true, ((mkRat (32109) 250000))⟩,
    ⟨46, false, ((mkRat (740171) 1000000))⟩,
    ⟨46, true, ((mkRat (15049) 50000))⟩,
    ⟨48, true, ((mkRat (84059) 250000))⟩,
    ⟨49, true, ((mkRat (20611) 62500))⟩,
    ⟨129, true, ((mkRat (167147) 500000))⟩,
    ⟨248, true, ((mkRat (401309) 1000000))⟩,
    ⟨249, true, ((mkRat (323657) 1000000))⟩,
    ⟨348, true, ((mkRat (154703) 500000))⟩,
    ⟨134, true, ((mkRat (34089) 250000))⟩,
    ⟨135, true, ((mkRat (146449) 1000000))⟩,
    ⟨139, true, ((mkRat (111503) 1000000))⟩,
    ⟨359, true, ((mkRat (129887) 1000000))⟩,
    ⟨456, true, ((mkRat (114981) 1000000))⟩,
    ⟨459, true, ((mkRat (7189) 50000))⟩,
    ⟨458, true, ((mkRat (18781) 125000))⟩,
    ⟨345, true, ((mkRat (47649) 200000))⟩,
    ⟨35, false, ((mkRat (659487) 1000000))⟩,
    ⟨136, true, ((mkRat (118519) 1000000))⟩,
    ⟨346, true, ((mkRat (157567) 1000000))⟩,
    ⟨489, true, ((mkRat (61709) 500000))⟩,
    ⟨169, true, ((mkRat (148299) 1000000))⟩,
    ⟨468, true, ((mkRat (215343) 1000000))⟩,
    ⟨469, true, ((mkRat (137659) 1000000))⟩,
    ⟨159, true, ((mkRat (30149) 250000))⟩,
    ⟨149, true, ((mkRat (9823) 100000))⟩,
    ⟨46, false, ((mkRat (148033) 200000))⟩,
    ⟨46, true, ((mkRat (300981) 1000000))⟩,
    ⟨48, true, ((mkRat (42031) 125000))⟩,
    ⟨49, true, ((mkRat (16489) 50000))⟩,
    ⟨129, true, ((mkRat (334299) 1000000))⟩,
    ⟨248, true, ((mkRat (401343) 1000000))⟩,
    ⟨249, true, ((mkRat (323659) 1000000))⟩,
    ⟨348, true, ((mkRat (154709) 500000))⟩,
    ⟨135, true, ((mkRat (146451) 1000000))⟩,
    ⟨459, true, ((mkRat (71891) 500000))⟩,
    ⟨458, true, ((mkRat (37563) 250000))⟩,
    ⟨489, true, ((mkRat (123421) 1000000))⟩,
    ⟨169, true, ((mkRat (1483) 10000))⟩,
    ⟨468, true, ((mkRat (215353) 1000000))⟩,
    ⟨469, true, ((mkRat (6883) 50000))⟩,
    ⟨167, true, ((mkRat (3343) 10000))⟩,
    ⟨248, true, ((mkRat (401353) 1000000))⟩,
    ⟨249, true, ((mkRat (16183) 50000))⟩,
    ⟨348, true, ((mkRat (309421) 1000000))⟩,
    ⟨468, true, ((mkRat (43071) 200000))⟩,
    ⟨248, true, ((mkRat (80271) 200000))⟩]
theorem bittt_node_rmpppmmmmpppmmmmmmStage1Records_eq : bittt_node_rmpppmmmmpppmmmmmmStage1Records = bittt_node_rmpppmmmmpppmmmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area0_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area1_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area2_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area3_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area4_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area5_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area6_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area7_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area8_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area9_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area10_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area11_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area12_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area13_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area14_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area15_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area16_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area17_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area18_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area19_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area20_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area21_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area22_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area23_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area24_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records (288,4) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Area_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.area.check .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 4)] bittt_node_rmpppmmmmpppmmmmmmStage1Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmStage1Area0_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area1_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area2_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area3_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area4_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area5_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area6_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area7_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area8_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area9_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area10_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area11_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area12_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area13_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area14_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area15_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area16_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area17_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area18_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area19_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area20_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area21_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area22_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area23_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Area24_checked]

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.factors (16,2)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Factors_checked : bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmStage1Factors0_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Factors1_checked, bittt_node_rmpppmmmmpppmmmmmmStage1Factors2_checked]

def bittt_node_rmpppmmmmpppmmmmmmStage1CutData1 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmmmmmmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (486889) 500000)), ((mkRat (339207) 1000000), (mkRat (958099) 1000000)), ((mkRat (97067) 1000000), (mkRat (100193) 250000)), ((mkRat (95497) 1000000), (mkRat (37693) 125000)), ((mkRat (120759) 1000000), (mkRat (264647) 500000)), ((mkRat (1817) 6250), (mkRat (94247) 125000)), ((mkRat (31259) 100000), (mkRat (855649) 1000000)), ((mkRat (61669) 500000), (mkRat (305683) 500000)), ((mkRat (204583) 250000), 1), ((mkRat (50689) 125000), (mkRat (440841) 500000)), ((mkRat (124213) 250000), (mkRat (881473) 1000000)), ((mkRat (148421) 200000), 1), ((mkRat (91521) 200000), (mkRat (881473) 1000000)), ((mkRat (323409) 1000000), (mkRat (419319) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1CutData1 = some bittt_node_rmpppmmmmpppmmmmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage1CutData2 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppmmmmmmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (973733) 1000000)), ((mkRat (339207) 1000000), (mkRat (958099) 1000000)), ((mkRat (97067) 1000000), (mkRat (100193) 250000)), ((mkRat (95497) 1000000), (mkRat (37693) 125000)), ((mkRat (120759) 1000000), (mkRat (264647) 500000)), ((mkRat (1817) 6250), (mkRat (753937) 1000000)), ((mkRat (312759) 1000000), (mkRat (855649) 1000000)), ((mkRat (61669) 500000), (mkRat (305683) 500000)), ((mkRat (204583) 250000), 1), ((mkRat (405523) 1000000), (mkRat (440841) 500000)), ((mkRat (124213) 250000), (mkRat (881473) 1000000)), ((mkRat (148421) 200000), 1), ((mkRat (91521) 200000), (mkRat (881473) 1000000)), ((mkRat (323409) 1000000), (mkRat (838611) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmmStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage1CutBox1 bittt_node_rmpppmmmmpppmmmmmmStage1CutData2 = some bittt_node_rmpppmmmmpppmmmmmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage1CutData3 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppmmmmmmStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (973733) 1000000)), ((mkRat (339207) 1000000), (mkRat (958099) 1000000)), ((mkRat (97067) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (37693) 125000)), ((mkRat (120759) 1000000), (mkRat (26429) 50000)), ((mkRat (1817) 6250), (mkRat (753937) 1000000)), ((mkRat (312759) 1000000), (mkRat (855649) 1000000)), ((mkRat (61669) 500000), (mkRat (152661) 250000)), ((mkRat (204583) 250000), 1), ((mkRat (405523) 1000000), (mkRat (440841) 500000)), ((mkRat (124213) 250000), (mkRat (881473) 1000000)), ((mkRat (742227) 1000000), 1), ((mkRat (458489) 1000000), (mkRat (881473) 1000000)), ((mkRat (323409) 1000000), (mkRat (838611) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmmStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage1CutBox2 bittt_node_rmpppmmmmpppmmmmmmStage1CutData3 = some bittt_node_rmpppmmmmpppmmmmmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage1CutData4 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppmmmmmmStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (97367) 100000)), ((mkRat (339207) 1000000), (mkRat (239503) 250000)), ((mkRat (97067) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (37693) 125000)), ((mkRat (120759) 1000000), (mkRat (26429) 50000)), ((mkRat (1817) 6250), (mkRat (376931) 500000)), ((mkRat (312759) 1000000), (mkRat (855649) 1000000)), ((mkRat (61679) 500000), (mkRat (152661) 250000)), ((mkRat (204583) 250000), 1), ((mkRat (405523) 1000000), (mkRat (440841) 500000)), ((mkRat (496863) 1000000), (mkRat (881473) 1000000)), ((mkRat (742227) 1000000), 1), ((mkRat (458489) 1000000), (mkRat (881473) 1000000)), ((mkRat (323409) 1000000), (mkRat (838611) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmmStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage1CutBox3 bittt_node_rmpppmmmmpppmmmmmmStage1CutData4 = some bittt_node_rmpppmmmmpppmmmmmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage1CutData5 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppmmmmmmStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (97367) 100000)), ((mkRat (339207) 1000000), (mkRat (239503) 250000)), ((mkRat (97067) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (37693) 125000)), ((mkRat (120759) 1000000), (mkRat (26429) 50000)), ((mkRat (1817) 6250), (mkRat (376931) 500000)), ((mkRat (312759) 1000000), (mkRat (855571) 1000000)), ((mkRat (61679) 500000), (mkRat (3053) 5000)), ((mkRat (204583) 250000), 1), ((mkRat (405523) 1000000), (mkRat (440841) 500000)), ((mkRat (496863) 1000000), (mkRat (881473) 1000000)), ((mkRat (742227) 1000000), 1), ((mkRat (229263) 500000), (mkRat (881473) 1000000)), ((mkRat (20219) 62500), (mkRat (167699) 200000))]
theorem bittt_node_rmpppmmmmpppmmmmmmStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage1CutBox4 bittt_node_rmpppmmmmpppmmmmmmStage1CutData5 = some bittt_node_rmpppmmmmpppmmmmmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmStage1CutData6 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.updates.drop 25).take 1
def bittt_node_rmpppmmmmpppmmmmmmStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (97367) 100000)), ((mkRat (339207) 1000000), (mkRat (239503) 250000)), ((mkRat (97067) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (37693) 125000)), ((mkRat (120759) 1000000), (mkRat (264261) 500000)), ((mkRat (1817) 6250), (mkRat (376931) 500000)), ((mkRat (312759) 1000000), (mkRat (855571) 1000000)), ((mkRat (61679) 500000), (mkRat (3053) 5000)), ((mkRat (204583) 250000), 1), ((mkRat (405523) 1000000), (mkRat (440841) 500000)), ((mkRat (496863) 1000000), (mkRat (881473) 1000000)), ((mkRat (742227) 1000000), 1), ((mkRat (229263) 500000), (mkRat (881473) 1000000)), ((mkRat (20219) 62500), (mkRat (167699) 200000))]
theorem bittt_node_rmpppmmmmpppmmmmmmStage1Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage1CutBox5 bittt_node_rmpppmmmmpppmmmmmmStage1CutData6 = some bittt_node_rmpppmmmmpppmmmmmmStage1CutBox6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.updates = some bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmmmmmmStage1CutData1 ++ (bittt_node_rmpppmmmmpppmmmmmmStage1CutData2 ++ (bittt_node_rmpppmmmmpppmmmmmmStage1CutData3 ++ (bittt_node_rmpppmmmmpppmmmmmmStage1CutData4 ++ (bittt_node_rmpppmmmmpppmmmmmmStage1CutData5 ++ (bittt_node_rmpppmmmmpppmmmmmmStage1CutData6)))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmmmmmmStage1CutBox6 = bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage1Input updates = some bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmStage1Cut5_checked (bittt_node_rmpppmmmmpppmmmmmmStage1Cut6_checked)))))))

theorem bittt_node_rmpppmmmmpppmmmmmmStage1Coordinate_checked :
    bittt_node_rmpppmmmmpppmmmmmmStage1.coordinate.check .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmmmmmStage1Factors_checked bittt_node_rmpppmmmmpppmmmmmmStage1Cuts_checked

theorem bittt_node_rmpppmmmmpppmmmmmmStage1_checked : bittt_node_rmpppmmmmpppmmmmmmStage1.check .bittt bittt_node_rmpppmmmmpppmmmmmmStage1Input (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmmmmmStage1Signs_checked bittt_node_rmpppmmmmpppmmmmmmStage1Area_checked (bittt_node_rmpppmmmmpppmmmmmmStage1Records_eq ▸ bittt_node_rmpppmmmmpppmmmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
