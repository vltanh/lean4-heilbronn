module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmpppmmmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-36669423061) 200000000000)),
    .box (0, 3, 6) true ((mkRat (-37558948383) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-14726577467) 50000000000)),
    .box (0, 4, 6) false ((mkRat (-39309594753) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-31242803497) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-4457924657) 125000000000)),
    .box (1, 3, 5) false ((mkRat (-16113095971) 200000000000)),
    .box (1, 5, 6) true ((mkRat (1797542601) 100000000000)),
    .box (1, 5, 7) true ((mkRat (-21934400521) 200000000000)),
    .box (1, 5, 8) true ((mkRat (-31974128033) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-10519243241) 250000000000)),
    .box (1, 6, 7) true ((mkRat (32635102321) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-78145963203) 500000000000)),
    .box (1, 8, 9) false ((mkRat (-7116360061) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-4296363893) 62500000000)),
    .box (2, 5, 6) false ((mkRat (19568067047) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-37376015289) 200000000000)),
    .box (2, 5, 8) false ((mkRat (-115005889551) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-12673058763) 125000000000)),
    .box (3, 4, 5) true ((mkRat (-45513395169) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-419272291547) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (-24605745539) 500000000000)),
    .box (3, 6, 8) false ((mkRat (44867248067) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-5456660997) 25000000000)),
    .box (4, 5, 9) true ((mkRat (-6092802483) 100000000000)),
    .box (4, 6, 7) true ((mkRat (58593322297) 1000000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (170006272733) 250000000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (458484907283) 500000000000))),
    (.floor (0, 3, 5) true, ((mkRat (36669423061) 200000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (362500261633) 500000000000))),
    (.floor (0, 3, 9) true, ((mkRat (14726577467) 50000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (28067723747) 200000000000))),
    (.floor (1, 3, 4) true, ((mkRat (89490494563) 500000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (184218534549) 500000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (3, 4, 5) true, ((mkRat (45513395169) 125000000000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (178373) 200000))),
    (.cap (0, 1, 5) false .box, ((mkRat (7286358677) 40000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (178373) 200000))),
    (.cap (0, 1, 8) false .box, ((mkRat (78412235681) 100000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (988511745849) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (120335290539) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (79425841473) 100000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (943479605327) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (951020992747) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (784126634981) 1000000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (73235650407) 125000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (409645960137) 500000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (165937295193) 250000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (30997) 40000))),
    (.cap (3, 4, 7) false .box, ((mkRat (689545368303) 1000000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (170006272733) 250000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (192988914233) 250000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (146463515759) 250000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (691156875703) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [55, 6, 10], ⟨areaIndex (3, 4, 5), false, ((mkRat (142433) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [61, 35, 22], ⟨areaIndex (1, 5, 6), false, ((mkRat (199943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 8⟩), [3, 14, 2, 17, 54], ⟨areaIndex (0, 5, 7), true, ((mkRat (115401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 14, 8, 10, 60], ⟨areaIndex (0, 3, 5), true, ((mkRat (194743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 14, 8, 10, 56], ⟨areaIndex (0, 4, 8), true, ((mkRat (63449) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [20, 7, 22, 5, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (114281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 20, 9, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (5931) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [75, 73, 35, 5, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (30199) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [36, 22, 35, 23, 61], ⟨areaIndex (3, 6, 8), true, ((mkRat (33729) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [31, 25, 43, 19, 64], ⟨areaIndex (1, 4, 7), true, ((mkRat (10013) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [32, 14, 36, 10, 56], ⟨areaIndex (4, 5, 8), true, ((mkRat (204437) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [21, 74, 36, 1, 23, 10, 55], ⟨areaIndex (1, 5, 8), true, ((mkRat (94747) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [21, 12, 37, 1, 76, 10, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (58077) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [46, 77, 40, 13, 36, 16, 66], ⟨areaIndex (0, 6, 8), true, ((mkRat (169579) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [21, 16, 35, 3, 22, 72, 57], ⟨areaIndex (1, 5, 6), true, ((mkRat (127441) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [32, 16, 35, 11, 75, 72, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (70249) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [21, 45, 36, 26, 81, 34, 62], ⟨areaIndex (4, 5, 9), true, ((mkRat (131957) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [73, 50, 14, 41, 8, 47, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (15251) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [84, 2, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (313441) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [82, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (151077) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [28, 53, 87], ⟨areaIndex (0, 1, 9), false, ((mkRat (676857) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [55, 73, 10], ⟨areaIndex (3, 4, 5), false, ((mkRat (700769) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [80, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (390437) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [86, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (317957) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [87, 18, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (38501) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 22, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (313441) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [95, 68], ⟨areaIndex (1, 5, 9), true, ((mkRat (66969) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [46, 63], ⟨areaIndex (1, 7, 8), true, ((mkRat (97977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [51, 95, 73, 2, 92, 25, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (216927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [51, 95, 73, 2, 93, 26, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (172059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 22, 77, 88, 5, 20], ⟨areaIndex (3, 4, 6), true, ((mkRat (125919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [53, 28, 87, 89, 92, 25, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (24803) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [54, 81, 14, 2, 3, 94], ⟨areaIndex (0, 5, 7), true, ((mkRat (59421) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [90, 96, 15, 2, 16, 27, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (29639) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [57, 38, 16, 77, 14, 36, 46], ⟨areaIndex (5, 6, 8), true, ((mkRat (198731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [57, 38, 16, 77, 15, 37, 47], ⟨areaIndex (5, 6, 9), true, ((mkRat (57389) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [58, 78, 83, 77, 1, 20, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (54227) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [60, 98, 14, 10, 53, 79, 97], ⟨areaIndex (1, 5, 7), false, ((mkRat (656813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [107, 47, 28, 96, 52, 53], ⟨areaIndex (0, 1, 9), false, ((mkRat (133019) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [91, 85, 35, 100, 5, 73], ⟨areaIndex (0, 3, 6), true, ((mkRat (31337) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 44, 41, 34, 22, 106, 27], ⟨areaIndex (1, 6, 9), true, ((mkRat (12017) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [67, 104, 78, 35, 5, 10, 92], ⟨areaIndex (0, 4, 6), true, ((mkRat (170477) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [67, 104, 78, 35, 20, 24, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (57567) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [67, 48, 42, 37, 20, 24, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (51679) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [69, 47, 44, 99, 111, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (126363) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 1, 5), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 8) true .box), ((mkRat (409645960137) 500000000000))⟩, ⟨.seed (.cost (1, 3, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 5, 8) true .box), ((mkRat (606867855071) 1000000000000))⟩⟩) ⟨areaIndex (3, 5, 8), areaIndex (1, 3, 5), areaIndex (1, 3, 8), (mkRat (20164) 15625)⟩, [36, 61], ⟨areaIndex (1, 3, 8), true, ((mkRat (378923) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [39, 109, 114], ⟨areaIndex (0, 3, 9), true, ((mkRat (23503) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [98, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (402927) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [99, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (358059) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 110, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (30617) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 42, 101], ⟨areaIndex (3, 4, 8), true, ((mkRat (62003) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [35, 39, 105], ⟨areaIndex (3, 5, 9), true, ((mkRat (150389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [20, 109, 22, 5, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (127061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [122, 73, 35, 5, 91], ⟨areaIndex (0, 3, 6), true, ((mkRat (78501) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [36, 22, 35, 115, 61], ⟨areaIndex (3, 6, 8), true, ((mkRat (170309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [35, 119, 22, 103, 71], ⟨areaIndex (3, 6, 7), true, ((mkRat (12347) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [43, 3, 79, 94, 59], ⟨areaIndex (1, 7, 8), true, ((mkRat (20059) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [95, 16, 35, 3, 22, 102, 57], ⟨areaIndex (1, 5, 6), true, ((mkRat (32969) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [32, 16, 35, 11, 122, 102, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (28581) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [34, 2, 118, 95, 116, 24, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (157663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [127, 2, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (79469) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [129, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (343663) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 22, 127], ⟨areaIndex (1, 3, 5), true, ((mkRat (79469) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [51, 132, 73, 2, 117, 25, 120], ⟨areaIndex (4, 5, 8), true, ((mkRat (56523) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [51, 132, 73, 2, 118, 113, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (189733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 22, 123, 130, 5, 20], ⟨areaIndex (3, 4, 6), true, ((mkRat (1017) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [53, 28, 87, 131, 117, 25, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (125317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [108, 129, 15, 2, 16, 119, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (122807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [57, 125, 16, 123, 14, 36, 46], ⟨areaIndex (5, 6, 8), true, ((mkRat (100069) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [57, 125, 16, 123, 15, 121, 47], ⟨areaIndex (5, 6, 9), true, ((mkRat (7333) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [60, 133, 14, 10, 53, 79, 126], ⟨areaIndex (1, 5, 7), false, ((mkRat (328269) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [140, 47, 28, 129, 52, 53], ⟨areaIndex (0, 1, 9), false, ((mkRat (133) 200))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [91, 128, 35, 135, 5, 73], ⟨areaIndex (0, 3, 6), true, ((mkRat (7851) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 44, 41, 34, 22, 112, 119], ⟨areaIndex (1, 6, 9), true, ((mkRat (24947) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [67, 138, 124, 35, 5, 10, 117], ⟨areaIndex (0, 4, 6), true, ((mkRat (343961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [67, 138, 124, 35, 20, 24, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (115291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [69, 47, 44, 134, 144, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (7923) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [39, 142, 146], ⟨areaIndex (0, 3, 9), true, ((mkRat (94197) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [133, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (103023) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [134, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (375733) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 143, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (62147) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 42, 136], ⟨areaIndex (3, 4, 8), true, ((mkRat (311317) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [35, 39, 139], ⟨areaIndex (3, 5, 9), true, ((mkRat (9479) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [20, 142, 22, 5, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (15891) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [153, 73, 35, 5, 91], ⟨areaIndex (0, 3, 6), true, ((mkRat (157021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [35, 150, 22, 137, 71], ⟨areaIndex (3, 6, 7), true, ((mkRat (100827) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [132, 16, 35, 3, 22, 102, 57], ⟨areaIndex (1, 5, 6), true, ((mkRat (33099) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [34, 2, 149, 132, 147, 24, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (82511) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [156, 2, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (79599) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [157, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (175511) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 22, 156], ⟨areaIndex (1, 3, 5), true, ((mkRat (79599) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [51, 160, 73, 2, 148, 25, 151], ⟨areaIndex (4, 5, 8), true, ((mkRat (229681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [51, 160, 73, 2, 149, 113, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (196197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 22, 154, 158, 5, 20], ⟨areaIndex (3, 4, 6), true, ((mkRat (127129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [53, 28, 87, 159, 148, 25, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (126273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [141, 157, 15, 2, 16, 150, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (2469) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [57, 155, 16, 154, 14, 36, 46], ⟨areaIndex (5, 6, 8), true, ((mkRat (100071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [57, 155, 16, 154, 15, 152, 47], ⟨areaIndex (5, 6, 9), true, ((mkRat (117627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 44, 41, 34, 22, 145, 150], ⟨areaIndex (1, 6, 9), true, ((mkRat (31343) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [67, 166, 124, 35, 5, 10, 148], ⟨areaIndex (0, 4, 6), true, ((mkRat (345069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [69, 47, 44, 162, 169, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (126917) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [39, 154, 170], ⟨areaIndex (0, 3, 9), true, ((mkRat (188469) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [161, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (415681) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [162, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (382197) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 168, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (77843) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [29, 30, 163], ⟨areaIndex (2, 3, 4), true, ((mkRat (313129) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 42, 164], ⟨areaIndex (3, 4, 8), true, ((mkRat (312273) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [35, 39, 167], ⟨areaIndex (3, 5, 9), true, ((mkRat (303627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [35, 174, 22, 165, 71], ⟨areaIndex (3, 6, 7), true, ((mkRat (25281) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [160, 16, 35, 3, 22, 102, 57], ⟨areaIndex (1, 5, 6), true, ((mkRat (132457) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [34, 2, 173, 160, 171, 24, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (41829) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [180, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (88329) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 22, 179], ⟨areaIndex (1, 3, 5), true, ((mkRat (318457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [51, 182, 73, 2, 172, 25, 176], ⟨areaIndex (4, 5, 8), true, ((mkRat (57771) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [51, 182, 73, 2, 173, 113, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (49631) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [53, 28, 87, 181, 172, 25, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (126647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [141, 180, 15, 2, 16, 174, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (123539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [57, 178, 16, 154, 15, 177, 47], ⟨areaIndex (5, 6, 9), true, ((mkRat (58831) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 44, 41, 34, 22, 145, 174], ⟨areaIndex (1, 6, 9), true, ((mkRat (62729) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [67, 166, 124, 35, 5, 10, 172], ⟨areaIndex (0, 4, 6), true, ((mkRat (345501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [69, 47, 44, 184, 189, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (5079) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [39, 154, 190], ⟨areaIndex (0, 3, 9), true, ((mkRat (94249) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [183, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (104271) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [184, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (96131) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 188, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (155729) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 42, 185], ⟨areaIndex (3, 4, 8), true, ((mkRat (312647) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [35, 39, 187], ⟨areaIndex (3, 5, 9), true, ((mkRat (151831) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [35, 194, 22, 186, 71], ⟨areaIndex (3, 6, 7), true, ((mkRat (20233) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [182, 16, 35, 3, 22, 102, 57], ⟨areaIndex (1, 5, 6), true, ((mkRat (8279) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [34, 2, 193, 182, 191, 24, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (33619) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [199, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (70819) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 22, 198], ⟨areaIndex (1, 3, 5), true, ((mkRat (4976) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [51, 201, 73, 2, 192, 25, 195], ⟨areaIndex (4, 5, 8), true, ((mkRat (115813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [51, 201, 73, 2, 193, 113, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (99679) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [53, 28, 87, 200, 192, 25, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (63397) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [141, 199, 15, 2, 16, 194, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (123551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [57, 197, 16, 154, 15, 196, 47], ⟨areaIndex (5, 6, 9), true, ((mkRat (58833) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 44, 41, 34, 22, 145, 194], ⟨areaIndex (1, 6, 9), true, ((mkRat (12547) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [67, 166, 124, 35, 5, 10, 192], ⟨areaIndex (0, 4, 6), true, ((mkRat (34567) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [69, 47, 44, 203, 208, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (63499) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [39, 154, 209], ⟨areaIndex (0, 3, 9), true, ((mkRat (377019) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [202, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (208813) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [203, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (192679) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 207, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (31147) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 42, 204], ⟨areaIndex (3, 4, 8), true, ((mkRat (156397) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [35, 39, 206], ⟨areaIndex (3, 5, 9), true, ((mkRat (151833) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [35, 213, 22, 205, 71], ⟨areaIndex (3, 6, 7), true, ((mkRat (101171) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [201, 16, 35, 3, 22, 102, 57], ⟨areaIndex (1, 5, 6), true, ((mkRat (26493) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [34, 2, 212, 201, 210, 24, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (10523) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [218, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (5537) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 22, 217], ⟨areaIndex (1, 3, 5), true, ((mkRat (63693) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [51, 220, 73, 2, 211, 25, 214], ⟨areaIndex (4, 5, 8), true, ((mkRat (46367) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [51, 220, 73, 2, 212, 113, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (24957) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [53, 28, 87, 219, 211, 25, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (2537) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 44, 41, 34, 22, 145, 213], ⟨areaIndex (1, 6, 9), true, ((mkRat (125471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [67, 166, 124, 35, 5, 10, 211], ⟨areaIndex (0, 4, 6), true, ((mkRat (43217) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [69, 47, 44, 222, 225, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (127007) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [39, 154, 226], ⟨areaIndex (0, 3, 9), true, ((mkRat (94257) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [221, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (83567) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [222, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (48207) 125000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 224, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (311471) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 42, 223], ⟨areaIndex (3, 4, 8), true, ((mkRat (6257) 20000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [34, 2, 229, 220, 227, 24, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (33693) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [232, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (70893) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [51, 220, 73, 2, 228, 25, 231], ⟨areaIndex (4, 5, 8), true, ((mkRat (57979) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [51, 220, 73, 2, 229, 113, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (99881) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [53, 28, 87, 233, 228, 25, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (15859) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [141, 232, 15, 2, 16, 230, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (123553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [67, 166, 124, 35, 5, 10, 228], ⟨areaIndex (0, 4, 6), true, ((mkRat (345761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [69, 47, 44, 235, 238, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (12701) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [39, 154, 239], ⟨areaIndex (0, 3, 9), true, ((mkRat (377031) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [234, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (104479) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [235, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (192881) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 42, 236], ⟨areaIndex (3, 4, 8), true, ((mkRat (39109) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 216, 237], ⟨areaIndex (3, 5, 7), true, ((mkRat (79431) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [34, 2, 242, 220, 240, 24, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (337) 2000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [245, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (709) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [51, 220, 73, 2, 241, 25, 243], ⟨areaIndex (4, 5, 8), true, ((mkRat (231947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [51, 220, 73, 2, 242, 113, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (999) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [53, 28, 87, 246, 241, 25, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (793) 6250))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [247, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (417947) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [248, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (1929) 5000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 42, 249], ⟨areaIndex (3, 4, 8), true, ((mkRat (3911) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [51, 220, 73, 2, 250, 25, 252], ⟨areaIndex (4, 5, 8), true, ((mkRat (231959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [51, 220, 73, 2, 251, 113, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (99907) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [253, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (417959) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [254, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (192907) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [67, 166, 124, 35, 5, 10, 255], ⟨areaIndex (0, 4, 6), true, ((mkRat (21611) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 1, 7) false, [((mkRat (-347) 500), []), (1, [0, 8])]⟩,
    ⟨.endpoint 255 (0, 4, 8) false, [((mkRat (-417959) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 175 (2, 3, 4) true, [((mkRat (686871) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 31 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 244 (3, 5, 7) false, [((mkRat (-79431) 250000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 257 (0, 4, 6) false, [((mkRat (-21611) 62500), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 256 (0, 4, 9) false, [((mkRat (-192907) 500000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 220 (1, 3, 5) false, [((mkRat (-63693) 200000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 124 (3, 6, 8) false, [((mkRat (-170309) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 35 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 22 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 215 (3, 5, 9) false, [((mkRat (-151833) 500000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩],
    [⟨0, 8, true, ((mkRat (24317) 31250))⟩,
    ⟨1, 10, true, ((mkRat (256513) 500000))⟩,
    ⟨2, 1, false, ((mkRat (421999) 500000))⟩,
    ⟨3, 3, false, ((mkRat (144011) 500000))⟩,
    ⟨3, 8, true, ((mkRat (419149) 500000))⟩,
    ⟨4, 9, true, ((mkRat (234927) 500000))⟩,
    ⟨5, 6, true, ((mkRat (4639) 12500))⟩,
    ⟨6, 12, true, ((mkRat (217631) 500000))⟩,
    ⟨7, 5, false, ((mkRat (61769) 125000))⟩,
    ⟨8, 6, false, ((mkRat (395281) 500000))⟩,
    ⟨9, 2, true, ((mkRat (110189) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (58733) 125000))⟩,
    ⟨10, 7, true, ((mkRat (243099) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (546707) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (474259) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (178373) 200000)), ((mkRat (43783) 100000), (mkRat (421999) 500000)), ((mkRat (110189) 1000000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (144011) 500000)), ((mkRat (29159) 250000), (mkRat (40849) 200000)), ((mkRat (226731) 1000000), (mkRat (61769) 125000)), ((mkRat (4639) 12500), (mkRat (395281) 500000)), ((mkRat (243099) 1000000), (mkRat (546707) 1000000)), ((mkRat (419149) 500000), 1), ((mkRat (58733) 125000), (mkRat (109999) 125000)), ((mkRat (256513) 500000), (mkRat (439597) 500000)), ((mkRat (911751) 1000000), 1), ((mkRat (217631) 500000), (mkRat (42303) 50000)), ((mkRat (474259) 1000000), (mkRat (396849) 500000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-36669423061) 200000000000)),
    .box (0, 3, 6) true ((mkRat (-37587467509) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-14727327467) 50000000000)),
    .box (0, 4, 6) false ((mkRat (-106828178223) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-51664878661) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-17868157421) 500000000000)),
    .box (1, 3, 5) false ((mkRat (-16121504461) 200000000000)),
    .box (1, 5, 6) true ((mkRat (3585336997) 200000000000)),
    .box (1, 5, 7) true ((mkRat (-15219190173) 125000000000)),
    .box (1, 5, 8) true ((mkRat (-31981206421) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-42105239631) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (26858988559) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-78188444869) 500000000000)),
    .box (1, 8, 9) false ((mkRat (-142497047) 20000000000)),
    .box (2, 4, 5) true ((mkRat (-8594395591) 125000000000)),
    .box (2, 5, 6) false ((mkRat (78150294909) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-50137923137) 250000000000)),
    .box (2, 5, 8) false ((mkRat (-230020621611) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-20286181231) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-22758999397) 62500000000)),
    .box (3, 5, 8) false ((mkRat (-209651379983) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-24628503191) 500000000000)),
    .box (3, 6, 8) false ((mkRat (5586921797) 125000000000)),
    .box (4, 5, 7) true ((mkRat (-36051240533) 125000000000)),
    .box (4, 5, 9) true ((mkRat (-45882211087) 500000000000)),
    .box (4, 6, 7) true ((mkRat (31098418351) 1000000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (170004064323) 250000000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (469410479479) 500000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (362500261633) 500000000000))),
    (.floor (0, 3, 9) true, ((mkRat (14727327467) 50000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (28067723747) 200000000000))),
    (.floor (1, 3, 4) true, ((mkRat (89490494563) 500000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (92115891951) 250000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (3, 4, 5) true, ((mkRat (22758999397) 62500000000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (178373) 200000))),
    (.cap (0, 1, 5) false .box, ((mkRat (7286358677) 40000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (178373) 200000))),
    (.cap (0, 1, 8) false .box, ((mkRat (78412235681) 100000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (988510703159) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (120324998949) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (393810390839) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (471735089043) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (118875968823) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (784126634981) 1000000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (73235650407) 125000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (409641564167) 500000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (165937295193) 250000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (30997) 40000))),
    (.cap (3, 4, 5) true .box, ((mkRat (2746295563) 3906250000))),
    (.cap (3, 4, 7) false .box, ((mkRat (689536410993) 1000000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (170004064323) 250000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (96493503919) 125000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (146461692199) 250000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (691156875703) 1000000000000)))], #[⟨.relation (.fan (1, 3, 5) 6), [60, 34, 21], ⟨areaIndex (1, 5, 6), false, ((mkRat (199943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 8⟩), [3, 13, 2, 16, 53], ⟨areaIndex (0, 5, 7), true, ((mkRat (115401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 13, 7, 9, 59], ⟨areaIndex (0, 3, 5), true, ((mkRat (98667) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 13, 7, 9, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (160747) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [19, 6, 21, 5, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (116559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 19, 8, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (118623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [74, 72, 34, 5, 64], ⟨areaIndex (0, 3, 6), true, ((mkRat (156903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [35, 21, 34, 22, 60], ⟨areaIndex (3, 6, 8), true, ((mkRat (168649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [30, 24, 42, 18, 63], ⟨areaIndex (1, 4, 7), true, ((mkRat (10013) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [31, 13, 35, 9, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (204461) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [20, 73, 35, 1, 22, 9, 54], ⟨areaIndex (1, 5, 8), true, ((mkRat (23837) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [20, 11, 36, 1, 75, 9, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (58077) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [45, 76, 39, 12, 35, 15, 66], ⟨areaIndex (0, 6, 8), true, ((mkRat (86003) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [20, 15, 34, 3, 21, 71, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (25703) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [31, 15, 34, 10, 74, 71, 56], ⟨areaIndex (4, 5, 6), true, ((mkRat (7101) 50000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [20, 44, 35, 25, 80, 33, 61], ⟨areaIndex (4, 5, 9), true, ((mkRat (26419) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [72, 49, 13, 40, 7, 46, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (122321) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [83, 2, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (62903) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [81, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (151077) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [27, 52, 86], ⟨areaIndex (0, 1, 9), false, ((mkRat (10571) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [54, 72, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (698177) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [79, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (390461) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [85, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (63619) 200000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [86, 17, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (308321) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 21, 83], ⟨areaIndex (1, 3, 5), true, ((mkRat (62903) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [94, 68], ⟨areaIndex (1, 5, 9), true, ((mkRat (84) 625))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [45, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (97977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [50, 94, 72, 2, 5, 19], ⟨areaIndex (3, 4, 5), true, ((mkRat (14827) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 94, 72, 2, 91, 24, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (108647) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 94, 72, 2, 92, 25, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (172379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 76, 87, 5, 19], ⟨areaIndex (3, 4, 6), true, ((mkRat (129383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 27, 86, 88, 91, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (62009) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [53, 80, 13, 2, 3, 93], ⟨areaIndex (0, 5, 7), true, ((mkRat (118879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [89, 95, 14, 2, 15, 26, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (14821) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [56, 37, 15, 76, 13, 35, 45], ⟨areaIndex (5, 6, 8), true, ((mkRat (201017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [56, 37, 15, 76, 14, 36, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (57481) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [57, 77, 82, 76, 1, 19, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (4347) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [59, 98, 13, 9, 52, 78, 96], ⟨areaIndex (1, 5, 7), false, ((mkRat (656813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [107, 46, 27, 95, 51, 52], ⟨areaIndex (0, 1, 9), false, ((mkRat (133019) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [90, 84, 34, 100, 5, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (161623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 43, 40, 33, 21, 106, 26], ⟨areaIndex (1, 6, 9), true, ((mkRat (601) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [67, 104, 77, 34, 5, 9, 91], ⟨areaIndex (0, 4, 6), true, ((mkRat (34909) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [67, 104, 77, 34, 19, 23, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (115389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [67, 47, 41, 36, 19, 23, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (51679) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [69, 46, 43, 99, 111, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (63729) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 109, 114], ⟨areaIndex (0, 3, 9), true, ((mkRat (382081) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [98, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (201647) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [99, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (358379) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 110, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (1531) 5000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 101], ⟨areaIndex (3, 4, 8), true, ((mkRat (155009) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 38, 105], ⟨areaIndex (3, 5, 9), true, ((mkRat (150481) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [19, 109, 21, 5, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (130331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 19, 115, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (16809) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [121, 72, 34, 5, 90], ⟨areaIndex (0, 3, 6), true, ((mkRat (161891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [34, 118, 21, 103, 70], ⟨areaIndex (3, 6, 7), true, ((mkRat (49393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [42, 3, 78, 93, 58], ⟨areaIndex (1, 7, 8), true, ((mkRat (100329) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [94, 15, 34, 3, 21, 102, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (133119) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [97, 15, 34, 10, 121, 102, 56], ⟨areaIndex (4, 5, 6), true, ((mkRat (29077) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 117, 94, 115, 23, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (158721) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [126, 2, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (319119) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [128, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (344721) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 21, 126], ⟨areaIndex (1, 3, 5), true, ((mkRat (319119) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [40, 122, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (40059) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 124, 103], ⟨areaIndex (3, 5, 7), true, ((mkRat (155177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [50, 131, 72, 2, 5, 19], ⟨areaIndex (3, 4, 5), true, ((mkRat (375521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 131, 72, 2, 116, 24, 119], ⟨areaIndex (4, 5, 8), true, ((mkRat (7083) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 131, 72, 2, 117, 113, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (190247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 123, 129, 5, 19], ⟨areaIndex (3, 4, 6), true, ((mkRat (8149) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 27, 86, 130, 116, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (31339) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [108, 128, 14, 2, 15, 118, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (122811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [56, 124, 15, 123, 13, 35, 45], ⟨areaIndex (5, 6, 8), true, ((mkRat (40439) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [56, 124, 15, 123, 14, 120, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (23511) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [59, 135, 13, 9, 52, 78, 125], ⟨areaIndex (1, 5, 7), false, ((mkRat (328267) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [60, 34, 126, 21, 132, 133], ⟨areaIndex (3, 6, 7), true, ((mkRat (100133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [142, 46, 27, 128, 51, 52], ⟨areaIndex (0, 1, 9), false, ((mkRat (332499) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [90, 127, 34, 137, 5, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (80953) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [90, 127, 34, 137, 119, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (170899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 43, 40, 33, 21, 112, 118], ⟨areaIndex (1, 6, 9), true, ((mkRat (62387) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [67, 140, 146, 34, 5, 9, 116], ⟨areaIndex (0, 4, 6), true, ((mkRat (175963) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [67, 140, 146, 34, 19, 23, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (361) 3125))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [69, 46, 43, 136, 148, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (799) 6250))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 145, 150], ⟨areaIndex (0, 3, 9), true, ((mkRat (191373) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [135, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (25791) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [136, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (376247) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 147, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (155387) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 138], ⟨areaIndex (3, 4, 8), true, ((mkRat (77839) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 143, 139], ⟨areaIndex (3, 5, 7), true, ((mkRat (39493) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 38, 141], ⟨areaIndex (3, 5, 9), true, ((mkRat (60711) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [19, 145, 21, 5, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (130387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 19, 151, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (2103) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [158, 72, 34, 5, 90], ⟨areaIndex (0, 3, 6), true, ((mkRat (161907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [156, 21, 34, 132, 60], ⟨areaIndex (3, 6, 7), true, ((mkRat (5051) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [131, 15, 34, 3, 21, 102, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (133663) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [134, 15, 34, 10, 158, 102, 56], ⟨areaIndex (4, 5, 6), true, ((mkRat (29193) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 153, 131, 151, 23, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [162, 2, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (319663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [164, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (352221) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 21, 162], ⟨areaIndex (1, 3, 5), true, ((mkRat (319663) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [40, 159, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (20037) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 161, 139], ⟨areaIndex (3, 5, 7), true, ((mkRat (316831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 167, 72, 2, 152, 24, 155], ⟨areaIndex (4, 5, 8), true, ((mkRat (11517) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 167, 72, 2, 153, 113, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (196813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 160, 165, 5, 19], ⟨areaIndex (3, 4, 6), true, ((mkRat (32597) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 27, 86, 166, 152, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (31583) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [144, 164, 14, 2, 15, 154, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (24691) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [56, 161, 15, 160, 13, 35, 45], ⟨areaIndex (5, 6, 8), true, ((mkRat (202199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [56, 161, 15, 160, 14, 157, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (117861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [60, 34, 162, 21, 168, 169], ⟨areaIndex (3, 6, 7), true, ((mkRat (5059) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [90, 163, 34, 172, 155, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (171081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 43, 40, 33, 21, 149, 154], ⟨areaIndex (1, 6, 9), true, ((mkRat (125409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [67, 175, 178, 34, 5, 9, 152], ⟨areaIndex (0, 4, 6), true, ((mkRat (353059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [67, 175, 178, 34, 19, 23, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (115521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [69, 46, 43, 171, 180, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (15999) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 160, 182], ⟨areaIndex (0, 3, 9), true, ((mkRat (382899) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [170, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (20817) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [171, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (382813) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 179, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (311409) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [28, 29, 172], ⟨areaIndex (2, 3, 4), true, ((mkRat (79097) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 173], ⟨areaIndex (3, 4, 8), true, ((mkRat (78083) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 177, 174], ⟨areaIndex (3, 5, 7), true, ((mkRat (63527) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 38, 176], ⟨areaIndex (3, 5, 9), true, ((mkRat (303861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 19, 183, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (6731) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [189, 21, 34, 168, 60], ⟨areaIndex (3, 6, 7), true, ((mkRat (25327) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [188, 34, 172, 35, 90], ⟨areaIndex (3, 6, 8), true, ((mkRat (171211) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [167, 15, 34, 3, 21, 102, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (133727) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 185, 167, 183, 23, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (84283) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [195, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (177283) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 21, 194], ⟨areaIndex (1, 3, 5), true, ((mkRat (319727) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [40, 191, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (16031) 50000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 192, 174], ⟨areaIndex (3, 5, 7), true, ((mkRat (317763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 197, 72, 2, 184, 24, 188], ⟨areaIndex (4, 5, 8), true, ((mkRat (115893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 197, 72, 2, 185, 113, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (199187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 27, 86, 196, 184, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (31679) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [144, 195, 14, 2, 15, 186, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (15443) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [56, 192, 15, 160, 14, 190, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (117897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [60, 34, 194, 21, 198, 199], ⟨areaIndex (3, 6, 7), true, ((mkRat (101333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 43, 40, 33, 21, 181, 186], ⟨areaIndex (1, 6, 9), true, ((mkRat (25099) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [67, 175, 193, 34, 5, 9, 184], ⟨areaIndex (0, 4, 6), true, ((mkRat (176751) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [69, 46, 43, 201, 207, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (32013) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 160, 208], ⟨areaIndex (0, 3, 9), true, ((mkRat (382959) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [200, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (208893) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [201, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (385187) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 206, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (62299) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 202], ⟨areaIndex (3, 4, 8), true, ((mkRat (78179) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 205, 203], ⟨areaIndex (3, 5, 7), true, ((mkRat (317877) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 38, 204], ⟨areaIndex (3, 5, 9), true, ((mkRat (303897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 19, 209, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (134631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [214, 21, 34, 198, 60], ⟨areaIndex (3, 6, 7), true, ((mkRat (101351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [213, 34, 172, 35, 90], ⟨areaIndex (3, 6, 8), true, ((mkRat (85631) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [197, 15, 34, 3, 21, 102, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (66867) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 211, 197, 209, 23, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (42341) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [220, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (88841) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 21, 219], ⟨areaIndex (1, 3, 5), true, ((mkRat (159867) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [40, 216, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (320631) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 217, 203], ⟨areaIndex (3, 5, 7), true, ((mkRat (63579) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 222, 72, 2, 210, 24, 213], ⟨areaIndex (4, 5, 8), true, ((mkRat (232347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 222, 72, 2, 211, 113, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (5001) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 27, 86, 221, 210, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (126867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [144, 220, 14, 2, 15, 212, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (30889) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [56, 217, 15, 160, 14, 215, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (58951) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [60, 34, 219, 21, 223, 224], ⟨areaIndex (3, 6, 7), true, ((mkRat (20271) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 43, 40, 33, 21, 181, 212], ⟨areaIndex (1, 6, 9), true, ((mkRat (62753) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [67, 175, 218, 34, 5, 9, 210], ⟨areaIndex (0, 4, 6), true, ((mkRat (353677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [69, 46, 43, 226, 232, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (5123) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 160, 233], ⟨areaIndex (0, 3, 9), true, ((mkRat (191491) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [225, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (418347) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [226, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (9651) 25000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 231, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (155753) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 227], ⟨areaIndex (3, 4, 8), true, ((mkRat (312867) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 230, 228], ⟨areaIndex (3, 5, 7), true, ((mkRat (317911) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 38, 229], ⟨areaIndex (3, 5, 9), true, ((mkRat (151951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 19, 234, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (26927) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [239, 21, 34, 223, 60], ⟨areaIndex (3, 6, 7), true, ((mkRat (50679) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [238, 34, 172, 35, 90], ⟨areaIndex (3, 6, 8), true, ((mkRat (171283) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [222, 15, 34, 3, 21, 102, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (26747) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 236, 222, 234, 23, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (33929) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [245, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (71129) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 21, 244], ⟨areaIndex (1, 3, 5), true, ((mkRat (63947) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [40, 241, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (64127) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 242, 228], ⟨areaIndex (3, 5, 7), true, ((mkRat (158957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 247, 72, 2, 235, 24, 238], ⟨areaIndex (4, 5, 8), true, ((mkRat (58141) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 247, 72, 2, 236, 113, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (200347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 27, 86, 246, 235, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (5077) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [144, 245, 14, 2, 15, 237, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (61779) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [60, 34, 244, 21, 248, 249], ⟨areaIndex (3, 6, 7), true, ((mkRat (101359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [67, 175, 243, 34, 5, 9, 235], ⟨areaIndex (0, 4, 6), true, ((mkRat (22109) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [69, 46, 43, 251, 255, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (32021) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 160, 256], ⟨areaIndex (0, 3, 9), true, ((mkRat (382991) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [250, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (104641) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [251, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (386347) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 252], ⟨areaIndex (3, 4, 8), true, ((mkRat (12517) 40000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 254, 253], ⟨areaIndex (3, 5, 7), true, ((mkRat (317917) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [261, 21, 34, 248, 60], ⟨areaIndex (3, 6, 7), true, ((mkRat (1267) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [260, 34, 172, 35, 90], ⟨areaIndex (3, 6, 8), true, ((mkRat (17129) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 259, 247, 257, 23, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (84873) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [264, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (177873) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 262, 253], ⟨areaIndex (3, 5, 7), true, ((mkRat (158959) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 247, 72, 2, 258, 24, 260], ⟨areaIndex (4, 5, 8), true, ((mkRat (29081) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 247, 72, 2, 259, 113, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (200457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 27, 86, 265, 258, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (31737) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [67, 175, 263, 34, 5, 9, 258], ⟨areaIndex (0, 4, 6), true, ((mkRat (35377) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [69, 46, 43, 268, 270, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (16011) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 160, 271], ⟨areaIndex (0, 3, 9), true, ((mkRat (76599) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [267, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (52331) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [268, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (386457) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 269], ⟨areaIndex (3, 4, 8), true, ((mkRat (78237) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 274, 247, 272, 23, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (84891) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [276, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (177891) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 247, 72, 2, 273, 24, 275], ⟨areaIndex (4, 5, 8), true, ((mkRat (5817) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 247, 72, 2, 274, 113, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (12531) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 27, 86, 277, 273, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (126957) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [278, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (10467) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [279, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (6039) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 280], ⟨areaIndex (3, 4, 8), true, ((mkRat (312957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [283, 34, 172, 35, 90], ⟨areaIndex (3, 6, 8), true, ((mkRat (34259) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 247, 72, 2, 281, 24, 283], ⟨areaIndex (4, 5, 8), true, ((mkRat (58173) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 247, 72, 2, 282, 113, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (20051) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [285, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (104673) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [286, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (38651) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [67, 175, 284, 34, 5, 9, 287], ⟨areaIndex (0, 4, 6), true, ((mkRat (176893) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 287 (0, 4, 8) false, [((mkRat (-104673) 250000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 187 (2, 3, 4) true, [((mkRat (170903) 250000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 266 (3, 5, 7) false, [((mkRat (-158959) 500000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 289 (0, 4, 6) false, [((mkRat (-176893) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 288 (0, 4, 9) false, [((mkRat (-38651) 100000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 247 (1, 3, 5) false, [((mkRat (-63947) 200000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 240 (3, 5, 9) false, [((mkRat (-151951) 500000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 284 (3, 6, 8) false, [((mkRat (-34259) 200000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 39 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 42 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 24 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 41 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 34 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 13 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 21 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 27 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 35 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩],
    [⟨0, 10, true, ((mkRat (513759) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (41993) 50000))⟩,
    ⟨2, 9, true, ((mkRat (470083) 1000000))⟩,
    ⟨3, 6, true, ((mkRat (379133) 1000000))⟩,
    ⟨4, 12, true, ((mkRat (10899) 25000))⟩,
    ⟨5, 5, false, ((mkRat (246441) 500000))⟩,
    ⟨6, 13, true, ((mkRat (237263) 500000))⟩,
    ⟨7, 6, false, ((mkRat (789449) 1000000))⟩,
    ⟨8, 2, true, ((mkRat (27683) 250000))⟩,
    ⟨9, 10, false, ((mkRat (175821) 200000))⟩,
    ⟨10, 9, false, ((mkRat (35199) 40000))⟩,
    ⟨11, 0, false, ((mkRat (891851) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (235313) 500000))⟩,
    ⟨12, 12, false, ((mkRat (845963) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (243659) 1000000))⟩,
    ⟨14, 5, true, ((mkRat (56689) 250000))⟩,
    ⟨15, 7, false, ((mkRat (541253) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (396837) 500000))⟩,
    ⟨3, 6, true, ((mkRat (47399) 125000))⟩,
    ⟨4, 12, true, ((mkRat (108997) 250000))⟩,
    ⟨5, 5, false, ((mkRat (492869) 1000000))⟩,
    ⟨17, 4, false, ((mkRat (20381) 100000))⟩,
    ⟨17, 11, true, ((mkRat (912243) 1000000))⟩,
    ⟨6, 13, true, ((mkRat (474991) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (157861) 200000))⟩,
    ⟨0, 10, true, ((mkRat (51381) 100000))⟩,
    ⟨11, 0, false, ((mkRat (111473) 125000))⟩,
    ⟨12, 12, false, ((mkRat (845899) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (60921) 250000))⟩,
    ⟨14, 5, true, ((mkRat (113411) 500000))⟩,
    ⟨15, 7, false, ((mkRat (135293) 250000))⟩,
    ⟨16, 13, false, ((mkRat (198409) 250000))⟩,
    ⟨4, 12, true, ((mkRat (109009) 250000))⟩,
    ⟨5, 5, false, ((mkRat (49281) 100000))⟩,
    ⟨17, 2, false, ((mkRat (212393) 1000000))⟩,
    ⟨6, 13, true, ((mkRat (475011) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (43783) 100000), (mkRat (41993) 50000)), ((mkRat (27683) 250000), (mkRat (212393) 1000000)), ((mkRat (104269) 1000000), (mkRat (144011) 500000)), ((mkRat (29159) 250000), (mkRat (20381) 100000)), ((mkRat (113411) 500000), (mkRat (49281) 100000)), ((mkRat (47399) 125000), (mkRat (157861) 200000)), ((mkRat (60921) 250000), (mkRat (135293) 250000)), ((mkRat (419149) 500000), 1), ((mkRat (235313) 500000), (mkRat (35199) 40000)), ((mkRat (51381) 100000), (mkRat (175821) 200000)), ((mkRat (912243) 1000000), 1), ((mkRat (109009) 250000), (mkRat (845899) 1000000)), ((mkRat (475011) 1000000), (mkRat (198409) 250000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmmmStage0Input : Box := [((mkRat (347) 500), (mkRat (178373) 200000)), ((mkRat (43783) 100000), (mkRat (844059) 1000000)), ((mkRat (110179) 1000000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (195447) 500000)), ((mkRat (29159) 250000), (mkRat (40849) 200000)), ((mkRat (226731) 1000000), (mkRat (30887) 62500)), ((mkRat (18549) 50000), (mkRat (395347) 500000)), ((mkRat (24307) 100000), (mkRat (273401) 500000)), ((mkRat (77813) 100000), 1), ((mkRat (469737) 1000000), (mkRat (109999) 125000)), ((mkRat (512987) 1000000), (mkRat (439597) 500000)), ((mkRat (911751) 1000000), 1), ((mkRat (435223) 1000000), (mkRat (42303) 50000)), ((mkRat (118561) 250000), (mkRat (396849) 500000))]

def bittt_node_rmmppppmmmmpppmmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmStage0Facts0
theorem bittt_node_rmmppppmmmmpppmmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts0 bittt_node_rmmppppmmmmpppmmmmmStage0SignData1 = some bittt_node_rmmppppmmmmpppmmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmStage0Facts1
theorem bittt_node_rmmppppmmmmpppmmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts1 bittt_node_rmmppppmmmmpppmmmmmStage0SignData2 = some bittt_node_rmmppppmmmmpppmmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmStage0Facts2
theorem bittt_node_rmmppppmmmmpppmmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts2 bittt_node_rmmppppmmmmpppmmmmmStage0SignData3 = some bittt_node_rmmppppmmmmpppmmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmStage0Facts3
theorem bittt_node_rmmppppmmmmpppmmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts3 bittt_node_rmmppppmmmmpppmmmmmStage0SignData4 = some bittt_node_rmmppppmmmmpppmmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmStage0Facts4
theorem bittt_node_rmmppppmmmmpppmmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts4 bittt_node_rmmppppmmmmpppmmmmmStage0SignData5 = some bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts0 bittt_node_rmmppppmmmmpppmmmmmStage0.signs = some bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmStage0SignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmStage0SignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmStage0SignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmStage0SignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts0 steps = some bittt_node_rmmppppmmmmpppmmmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmStage0Signs4_checked (bittt_node_rmmppppmmmmpppmmmmmStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage0.area.seeds (64,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Seeds_checked : bittt_node_rmmppppmmmmpppmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmStage0Seeds0_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Seeds1_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Seeds2_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Seeds3_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Seeds4_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Seeds5_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Seeds6_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Seeds7_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Seeds8_checked]

def bittt_node_rmmppppmmmmpppmmmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (458484907283) 500000000000))⟩,
    ⟨35, true, ((mkRat (36669423061) 200000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (362500261633) 500000000000))⟩,
    ⟨39, true, ((mkRat (14726577467) 50000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (28067723747) 200000000000))⟩,
    ⟨134, true, ((mkRat (89490494563) 500000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (184218534549) 500000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨345, true, ((mkRat (45513395169) 125000000000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (178373) 200000))⟩,
    ⟨15, false, ((mkRat (7286358677) 40000000000))⟩,
    ⟨17, false, ((mkRat (178373) 200000))⟩,
    ⟨18, false, ((mkRat (78412235681) 100000000000))⟩,
    ⟨34, false, ((mkRat (988511745849) 1000000000000))⟩,
    ⟨35, false, ((mkRat (120335290539) 250000000000))⟩,
    ⟨37, false, ((mkRat (79425841473) 100000000000))⟩,
    ⟨38, false, ((mkRat (943479605327) 1000000000000))⟩,
    ⟨47, false, ((mkRat (951020992747) 1000000000000))⟩,
    ⟨48, false, ((mkRat (784126634981) 1000000000000))⟩,
    ⟨135, false, ((mkRat (73235650407) 125000000000))⟩,
    ⟨138, false, ((mkRat (409645960137) 500000000000))⟩,
    ⟨157, false, ((mkRat (165937295193) 250000000000))⟩,
    ⟨248, false, ((mkRat (30997) 40000))⟩,
    ⟨347, false, ((mkRat (689545368303) 1000000000000))⟩,
    ⟨357, false, ((mkRat (170006272733) 250000000000))⟩,
    ⟨358, false, ((mkRat (192988914233) 250000000000))⟩,
    ⟨359, false, ((mkRat (146463515759) 250000000000))⟩,
    ⟨457, false, ((mkRat (691156875703) 1000000000000))⟩,
    ⟨345, false, ((mkRat (142433) 200000))⟩,
    ⟨156, false, ((mkRat (199943) 500000))⟩,
    ⟨57, true, ((mkRat (115401) 1000000))⟩,
    ⟨35, true, ((mkRat (194743) 1000000))⟩,
    ⟨48, true, ((mkRat (63449) 200000))⟩,
    ⟨346, true, ((mkRat (114281) 1000000))⟩,
    ⟨139, true, ((mkRat (5931) 50000))⟩,
    ⟨36, true, ((mkRat (30199) 200000))⟩,
    ⟨368, true, ((mkRat (33729) 200000))⟩,
    ⟨147, true, ((mkRat (10013) 100000))⟩,
    ⟨458, true, ((mkRat (204437) 1000000))⟩,
    ⟨158, true, ((mkRat (94747) 500000))⟩,
    ⟨159, true, ((mkRat (58077) 500000))⟩,
    ⟨68, true, ((mkRat (169579) 1000000))⟩,
    ⟨156, true, ((mkRat (127441) 1000000))⟩,
    ⟨456, true, ((mkRat (70249) 500000))⟩,
    ⟨459, true, ((mkRat (131957) 1000000))⟩,
    ⟨79, true, ((mkRat (15251) 125000))⟩,
    ⟨16, true, ((mkRat (313441) 1000000))⟩,
    ⟨19, true, ((mkRat (151077) 500000))⟩,
    ⟨19, false, ((mkRat (676857) 1000000))⟩,
    ⟨345, false, ((mkRat (700769) 1000000))⟩,
    ⟨48, true, ((mkRat (390437) 1000000))⟩,
    ⟨49, true, ((mkRat (317957) 1000000))⟩,
    ⟨78, true, ((mkRat (38501) 125000))⟩,
    ⟨135, true, ((mkRat (313441) 1000000))⟩,
    ⟨159, true, ((mkRat (66969) 500000))⟩,
    ⟨178, true, ((mkRat (97977) 1000000))⟩,
    ⟨458, true, ((mkRat (216927) 1000000))⟩,
    ⟨459, true, ((mkRat (172059) 1000000))⟩,
    ⟨346, true, ((mkRat (125919) 1000000))⟩,
    ⟨489, true, ((mkRat (24803) 200000))⟩,
    ⟨57, true, ((mkRat (59421) 500000))⟩,
    ⟨567, true, ((mkRat (29639) 250000))⟩,
    ⟨568, true, ((mkRat (198731) 1000000))⟩,
    ⟨569, true, ((mkRat (57389) 500000))⟩,
    ⟨146, true, ((mkRat (54227) 500000))⟩,
    ⟨157, false, ((mkRat (656813) 1000000))⟩,
    ⟨19, false, ((mkRat (133019) 200000))⟩,
    ⟨36, true, ((mkRat (31337) 200000))⟩,
    ⟨169, true, ((mkRat (12017) 100000))⟩,
    ⟨46, true, ((mkRat (170477) 500000))⟩,
    ⟨146, true, ((mkRat (57567) 500000))⟩,
    ⟨149, true, ((mkRat (51679) 500000))⟩,
    ⟨69, true, ((mkRat (126363) 1000000))⟩,
    ⟨138, true, ((mkRat (378923) 1000000))⟩,
    ⟨39, true, ((mkRat (23503) 62500))⟩,
    ⟨48, true, ((mkRat (402927) 1000000))⟩,
    ⟨49, true, ((mkRat (358059) 1000000))⟩,
    ⟨167, true, ((mkRat (30617) 100000))⟩,
    ⟨348, true, ((mkRat (62003) 200000))⟩,
    ⟨359, true, ((mkRat (150389) 500000))⟩,
    ⟨346, true, ((mkRat (127061) 1000000))⟩,
    ⟨36, true, ((mkRat (78501) 500000))⟩,
    ⟨368, true, ((mkRat (170309) 1000000))⟩,
    ⟨367, true, ((mkRat (12347) 125000))⟩,
    ⟨178, true, ((mkRat (20059) 200000))⟩,
    ⟨156, true, ((mkRat (32969) 250000))⟩,
    ⟨456, true, ((mkRat (28581) 200000))⟩,
    ⟨159, true, ((mkRat (157663) 1000000))⟩,
    ⟨16, true, ((mkRat (79469) 250000))⟩,
    ⟨19, true, ((mkRat (343663) 1000000))⟩,
    ⟨135, true, ((mkRat (79469) 250000))⟩,
    ⟨458, true, ((mkRat (56523) 250000))⟩,
    ⟨459, true, ((mkRat (189733) 1000000))⟩,
    ⟨346, true, ((mkRat (1017) 8000))⟩,
    ⟨489, true, ((mkRat (125317) 1000000))⟩,
    ⟨567, true, ((mkRat (122807) 1000000))⟩,
    ⟨568, true, ((mkRat (100069) 500000))⟩,
    ⟨569, true, ((mkRat (7333) 62500))⟩,
    ⟨157, false, ((mkRat (328269) 500000))⟩,
    ⟨19, false, ((mkRat (133) 200))⟩,
    ⟨36, true, ((mkRat (7851) 50000))⟩,
    ⟨169, true, ((mkRat (24947) 200000))⟩,
    ⟨46, true, ((mkRat (343961) 1000000))⟩,
    ⟨146, true, ((mkRat (115291) 1000000))⟩,
    ⟨69, true, ((mkRat (7923) 62500))⟩,
    ⟨39, true, ((mkRat (94197) 250000))⟩,
    ⟨48, true, ((mkRat (103023) 250000))⟩,
    ⟨49, true, ((mkRat (375733) 1000000))⟩,
    ⟨167, true, ((mkRat (62147) 200000))⟩,
    ⟨348, true, ((mkRat (311317) 1000000))⟩,
    ⟨359, true, ((mkRat (9479) 31250))⟩,
    ⟨346, true, ((mkRat (15891) 125000))⟩,
    ⟨36, true, ((mkRat (157021) 1000000))⟩,
    ⟨367, true, ((mkRat (100827) 1000000))⟩,
    ⟨156, true, ((mkRat (33099) 250000))⟩,
    ⟨159, true, ((mkRat (82511) 500000))⟩,
    ⟨16, true, ((mkRat (79599) 250000))⟩,
    ⟨19, true, ((mkRat (175511) 500000))⟩,
    ⟨135, true, ((mkRat (79599) 250000))⟩,
    ⟨458, true, ((mkRat (229681) 1000000))⟩,
    ⟨459, true, ((mkRat (196197) 1000000))⟩,
    ⟨346, true, ((mkRat (127129) 1000000))⟩,
    ⟨489, true, ((mkRat (126273) 1000000))⟩,
    ⟨567, true, ((mkRat (2469) 20000))⟩,
    ⟨568, true, ((mkRat (100071) 500000))⟩,
    ⟨569, true, ((mkRat (117627) 1000000))⟩,
    ⟨169, true, ((mkRat (31343) 250000))⟩,
    ⟨46, true, ((mkRat (345069) 1000000))⟩,
    ⟨69, true, ((mkRat (126917) 1000000))⟩,
    ⟨39, true, ((mkRat (188469) 500000))⟩,
    ⟨48, true, ((mkRat (415681) 1000000))⟩,
    ⟨49, true, ((mkRat (382197) 1000000))⟩,
    ⟨167, true, ((mkRat (77843) 250000))⟩,
    ⟨234, true, ((mkRat (313129) 1000000))⟩,
    ⟨348, true, ((mkRat (312273) 1000000))⟩,
    ⟨359, true, ((mkRat (303627) 1000000))⟩,
    ⟨367, true, ((mkRat (25281) 250000))⟩,
    ⟨156, true, ((mkRat (132457) 1000000))⟩,
    ⟨159, true, ((mkRat (41829) 250000))⟩,
    ⟨19, true, ((mkRat (88329) 250000))⟩,
    ⟨135, true, ((mkRat (318457) 1000000))⟩,
    ⟨458, true, ((mkRat (57771) 250000))⟩,
    ⟨459, true, ((mkRat (49631) 250000))⟩,
    ⟨489, true, ((mkRat (126647) 1000000))⟩,
    ⟨567, true, ((mkRat (123539) 1000000))⟩,
    ⟨569, true, ((mkRat (58831) 500000))⟩,
    ⟨169, true, ((mkRat (62729) 500000))⟩,
    ⟨46, true, ((mkRat (345501) 1000000))⟩,
    ⟨69, true, ((mkRat (5079) 40000))⟩,
    ⟨39, true, ((mkRat (94249) 250000))⟩,
    ⟨48, true, ((mkRat (104271) 250000))⟩,
    ⟨49, true, ((mkRat (96131) 250000))⟩,
    ⟨167, true, ((mkRat (155729) 500000))⟩,
    ⟨348, true, ((mkRat (312647) 1000000))⟩,
    ⟨359, true, ((mkRat (151831) 500000))⟩,
    ⟨367, true, ((mkRat (20233) 200000))⟩,
    ⟨156, true, ((mkRat (8279) 62500))⟩,
    ⟨159, true, ((mkRat (33619) 200000))⟩,
    ⟨19, true, ((mkRat (70819) 200000))⟩,
    ⟨135, true, ((mkRat (4976) 15625))⟩,
    ⟨458, true, ((mkRat (115813) 500000))⟩,
    ⟨459, true, ((mkRat (99679) 500000))⟩,
    ⟨489, true, ((mkRat (63397) 500000))⟩,
    ⟨567, true, ((mkRat (123551) 1000000))⟩,
    ⟨569, true, ((mkRat (58833) 500000))⟩,
    ⟨169, true, ((mkRat (12547) 100000))⟩,
    ⟨46, true, ((mkRat (34567) 100000))⟩,
    ⟨69, true, ((mkRat (63499) 500000))⟩,
    ⟨39, true, ((mkRat (377019) 1000000))⟩,
    ⟨48, true, ((mkRat (208813) 500000))⟩,
    ⟨49, true, ((mkRat (192679) 500000))⟩,
    ⟨167, true, ((mkRat (31147) 100000))⟩,
    ⟨348, true, ((mkRat (156397) 500000))⟩,
    ⟨359, true, ((mkRat (151833) 500000))⟩,
    ⟨367, true, ((mkRat (101171) 1000000))⟩,
    ⟨156, true, ((mkRat (26493) 200000))⟩,
    ⟨159, true, ((mkRat (10523) 62500))⟩,
    ⟨19, true, ((mkRat (5537) 15625))⟩,
    ⟨135, true, ((mkRat (63693) 200000))⟩,
    ⟨458, true, ((mkRat (46367) 200000))⟩,
    ⟨459, true, ((mkRat (24957) 125000))⟩,
    ⟨489, true, ((mkRat (2537) 20000))⟩,
    ⟨169, true, ((mkRat (125471) 1000000))⟩,
    ⟨46, true, ((mkRat (43217) 125000))⟩,
    ⟨69, true, ((mkRat (127007) 1000000))⟩,
    ⟨39, true, ((mkRat (94257) 250000))⟩,
    ⟨48, true, ((mkRat (83567) 200000))⟩,
    ⟨49, true, ((mkRat (48207) 125000))⟩,
    ⟨167, true, ((mkRat (311471) 1000000))⟩,
    ⟨348, true, ((mkRat (6257) 20000))⟩,
    ⟨159, true, ((mkRat (33693) 200000))⟩,
    ⟨19, true, ((mkRat (70893) 200000))⟩,
    ⟨458, true, ((mkRat (57979) 250000))⟩,
    ⟨459, true, ((mkRat (99881) 500000))⟩,
    ⟨489, true, ((mkRat (15859) 125000))⟩,
    ⟨567, true, ((mkRat (123553) 1000000))⟩,
    ⟨46, true, ((mkRat (345761) 1000000))⟩,
    ⟨69, true, ((mkRat (12701) 100000))⟩,
    ⟨39, true, ((mkRat (377031) 1000000))⟩,
    ⟨48, true, ((mkRat (104479) 250000))⟩,
    ⟨49, true, ((mkRat (192881) 500000))⟩,
    ⟨348, true, ((mkRat (39109) 125000))⟩,
    ⟨357, true, ((mkRat (79431) 250000))⟩,
    ⟨159, true, ((mkRat (337) 2000))⟩,
    ⟨19, true, ((mkRat (709) 2000))⟩,
    ⟨458, true, ((mkRat (231947) 1000000))⟩,
    ⟨459, true, ((mkRat (999) 5000))⟩,
    ⟨489, true, ((mkRat (793) 6250))⟩,
    ⟨48, true, ((mkRat (417947) 1000000))⟩,
    ⟨49, true, ((mkRat (1929) 5000))⟩,
    ⟨348, true, ((mkRat (3911) 12500))⟩,
    ⟨458, true, ((mkRat (231959) 1000000))⟩,
    ⟨459, true, ((mkRat (99907) 500000))⟩,
    ⟨48, true, ((mkRat (417959) 1000000))⟩,
    ⟨49, true, ((mkRat (192907) 500000))⟩,
    ⟨46, true, ((mkRat (21611) 62500))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmmStage0Records_eq : bittt_node_rmmppppmmmmpppmmmmmStage0Records = bittt_node_rmmppppmmmmpppmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Area0_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Area1_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Area2_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Area3_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Area4_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Area5_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Area6_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Area7_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Area8_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Area9_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Area10_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Area11_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Area12_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Area13_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Area14_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Area15_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records (180,8) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Area_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 8)] bittt_node_rmmppppmmmmpppmmmmmStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmStage0Area0_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Area1_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Area2_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Area3_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Area4_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Area5_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Area6_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Area7_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Area8_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Area9_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Area10_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Area11_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Area12_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Area13_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Area14_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Area15_checked]

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.factors (8,5)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Factors_checked : bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmStage0Factors0_checked, bittt_node_rmmppppmmmmpppmmmmmStage0Factors1_checked]

def bittt_node_rmmppppmmmmpppmmmmmStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmmmmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (178373) 200000)), ((mkRat (43783) 100000), (mkRat (421999) 500000)), ((mkRat (110179) 1000000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (144011) 500000)), ((mkRat (29159) 250000), (mkRat (40849) 200000)), ((mkRat (226731) 1000000), (mkRat (30887) 62500)), ((mkRat (18549) 50000), (mkRat (395347) 500000)), ((mkRat (24307) 100000), (mkRat (273401) 500000)), ((mkRat (419149) 500000), 1), ((mkRat (469737) 1000000), (mkRat (109999) 125000)), ((mkRat (256513) 500000), (mkRat (439597) 500000)), ((mkRat (911751) 1000000), 1), ((mkRat (435223) 1000000), (mkRat (42303) 50000)), ((mkRat (118561) 250000), (mkRat (396849) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0CutData1 = some bittt_node_rmmppppmmmmpppmmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmmmmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (178373) 200000)), ((mkRat (43783) 100000), (mkRat (421999) 500000)), ((mkRat (110179) 1000000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (144011) 500000)), ((mkRat (29159) 250000), (mkRat (40849) 200000)), ((mkRat (226731) 1000000), (mkRat (61769) 125000)), ((mkRat (4639) 12500), (mkRat (395281) 500000)), ((mkRat (24307) 100000), (mkRat (273401) 500000)), ((mkRat (419149) 500000), 1), ((mkRat (234927) 500000), (mkRat (109999) 125000)), ((mkRat (256513) 500000), (mkRat (439597) 500000)), ((mkRat (911751) 1000000), 1), ((mkRat (217631) 500000), (mkRat (42303) 50000)), ((mkRat (118561) 250000), (mkRat (396849) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmStage0CutBox1 bittt_node_rmmppppmmmmpppmmmmmStage0CutData2 = some bittt_node_rmmppppmmmmpppmmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmmmmmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (178373) 200000)), ((mkRat (43783) 100000), (mkRat (421999) 500000)), ((mkRat (110189) 1000000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (144011) 500000)), ((mkRat (29159) 250000), (mkRat (40849) 200000)), ((mkRat (226731) 1000000), (mkRat (61769) 125000)), ((mkRat (4639) 12500), (mkRat (395281) 500000)), ((mkRat (243099) 1000000), (mkRat (546707) 1000000)), ((mkRat (419149) 500000), 1), ((mkRat (58733) 125000), (mkRat (109999) 125000)), ((mkRat (256513) 500000), (mkRat (439597) 500000)), ((mkRat (911751) 1000000), 1), ((mkRat (217631) 500000), (mkRat (42303) 50000)), ((mkRat (474259) 1000000), (mkRat (396849) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmStage0CutBox2 bittt_node_rmmppppmmmmpppmmmmmStage0CutData3 = some bittt_node_rmmppppmmmmpppmmmmmStage0CutBox3 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmStage0CutData1 ++ (bittt_node_rmmppppmmmmpppmmmmmStage0CutData2 ++ (bittt_node_rmmppppmmmmpppmmmmmStage0CutData3))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmmmmStage0CutBox3 = bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmStage0Input updates = some bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmStage0Cut2_checked (bittt_node_rmmppppmmmmpppmmmmmStage0Cut3_checked))))

theorem bittt_node_rmmppppmmmmpppmmmmmStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmStage0Factors_checked bittt_node_rmmppppmmmmpppmmmmmStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmmmStage0_checked : bittt_node_rmmppppmmmmpppmmmmmStage0.check .bittt bittt_node_rmmppppmmmmpppmmmmmStage0Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmStage0Signs_checked bittt_node_rmmppppmmmmpppmmmmmStage0Area_checked (bittt_node_rmmppppmmmmpppmmmmmStage0Records_eq ▸ bittt_node_rmmppppmmmmpppmmmmmStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppmmmmmStage1Input : Box := [((mkRat (347) 500), (mkRat (178373) 200000)), ((mkRat (43783) 100000), (mkRat (421999) 500000)), ((mkRat (110189) 1000000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (144011) 500000)), ((mkRat (29159) 250000), (mkRat (40849) 200000)), ((mkRat (226731) 1000000), (mkRat (61769) 125000)), ((mkRat (4639) 12500), (mkRat (395281) 500000)), ((mkRat (243099) 1000000), (mkRat (546707) 1000000)), ((mkRat (419149) 500000), 1), ((mkRat (58733) 125000), (mkRat (109999) 125000)), ((mkRat (256513) 500000), (mkRat (439597) 500000)), ((mkRat (911751) 1000000), 1), ((mkRat (217631) 500000), (mkRat (42303) 50000)), ((mkRat (474259) 1000000), (mkRat (396849) 500000))]

def bittt_node_rmmppppmmmmpppmmmmmStage1Facts0 : List SFact := (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmStage1Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmStage1Facts0
theorem bittt_node_rmmppppmmmmpppmmmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts0 bittt_node_rmmppppmmmmpppmmmmmStage1SignData1 = some bittt_node_rmmppppmmmmpppmmmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmStage1Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmStage1Facts1
theorem bittt_node_rmmppppmmmmpppmmmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts1 bittt_node_rmmppppmmmmpppmmmmmStage1SignData2 = some bittt_node_rmmppppmmmmpppmmmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmStage1Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmStage1Facts2
theorem bittt_node_rmmppppmmmmpppmmmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts2 bittt_node_rmmppppmmmmpppmmmmmStage1SignData3 = some bittt_node_rmmppppmmmmpppmmmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmStage1Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmStage1Facts3
theorem bittt_node_rmmppppmmmmpppmmmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts3 bittt_node_rmmppppmmmmpppmmmmmStage1SignData4 = some bittt_node_rmmppppmmmmpppmmmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmStage1.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmStage1Facts4
theorem bittt_node_rmmppppmmmmpppmmmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts4 bittt_node_rmmppppmmmmpppmmmmmStage1SignData5 = some bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts0 bittt_node_rmmppppmmmmpppmmmmmStage1.signs = some bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmStage1SignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmStage1SignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmStage1SignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmStage1SignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts0 steps = some bittt_node_rmmppppmmmmpppmmmmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmStage1Signs4_checked (bittt_node_rmmppppmmmmpppmmmmmStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage1.area.seeds (64,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Seeds_checked : bittt_node_rmmppppmmmmpppmmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmStage1Seeds0_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Seeds1_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Seeds2_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Seeds3_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Seeds4_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Seeds5_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Seeds6_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Seeds7_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Seeds8_checked]

def bittt_node_rmmppppmmmmpppmmmmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (469410479479) 500000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (362500261633) 500000000000))⟩,
    ⟨39, true, ((mkRat (14727327467) 50000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (28067723747) 200000000000))⟩,
    ⟨134, true, ((mkRat (89490494563) 500000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (92115891951) 250000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨345, true, ((mkRat (22758999397) 62500000000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (178373) 200000))⟩,
    ⟨15, false, ((mkRat (7286358677) 40000000000))⟩,
    ⟨17, false, ((mkRat (178373) 200000))⟩,
    ⟨18, false, ((mkRat (78412235681) 100000000000))⟩,
    ⟨34, false, ((mkRat (988510703159) 1000000000000))⟩,
    ⟨35, false, ((mkRat (120324998949) 250000000000))⟩,
    ⟨37, false, ((mkRat (393810390839) 500000000000))⟩,
    ⟨38, false, ((mkRat (471735089043) 500000000000))⟩,
    ⟨47, false, ((mkRat (118875968823) 125000000000))⟩,
    ⟨48, false, ((mkRat (784126634981) 1000000000000))⟩,
    ⟨135, false, ((mkRat (73235650407) 125000000000))⟩,
    ⟨138, false, ((mkRat (409641564167) 500000000000))⟩,
    ⟨157, false, ((mkRat (165937295193) 250000000000))⟩,
    ⟨248, false, ((mkRat (30997) 40000))⟩,
    ⟨345, false, ((mkRat (2746295563) 3906250000))⟩,
    ⟨347, false, ((mkRat (689536410993) 1000000000000))⟩,
    ⟨357, false, ((mkRat (170004064323) 250000000000))⟩,
    ⟨358, false, ((mkRat (96493503919) 125000000000))⟩,
    ⟨359, false, ((mkRat (146461692199) 250000000000))⟩,
    ⟨457, false, ((mkRat (691156875703) 1000000000000))⟩,
    ⟨156, false, ((mkRat (199943) 500000))⟩,
    ⟨57, true, ((mkRat (115401) 1000000))⟩,
    ⟨35, true, ((mkRat (98667) 500000))⟩,
    ⟨48, true, ((mkRat (160747) 500000))⟩,
    ⟨346, true, ((mkRat (116559) 1000000))⟩,
    ⟨139, true, ((mkRat (118623) 1000000))⟩,
    ⟨36, true, ((mkRat (156903) 1000000))⟩,
    ⟨368, true, ((mkRat (168649) 1000000))⟩,
    ⟨147, true, ((mkRat (10013) 100000))⟩,
    ⟨458, true, ((mkRat (204461) 1000000))⟩,
    ⟨158, true, ((mkRat (23837) 125000))⟩,
    ⟨159, true, ((mkRat (58077) 500000))⟩,
    ⟨68, true, ((mkRat (86003) 500000))⟩,
    ⟨156, true, ((mkRat (25703) 200000))⟩,
    ⟨456, true, ((mkRat (7101) 50000))⟩,
    ⟨459, true, ((mkRat (26419) 200000))⟩,
    ⟨79, true, ((mkRat (122321) 1000000))⟩,
    ⟨16, true, ((mkRat (62903) 200000))⟩,
    ⟨19, true, ((mkRat (151077) 500000))⟩,
    ⟨19, false, ((mkRat (10571) 15625))⟩,
    ⟨345, false, ((mkRat (698177) 1000000))⟩,
    ⟨48, true, ((mkRat (390461) 1000000))⟩,
    ⟨49, true, ((mkRat (63619) 200000))⟩,
    ⟨78, true, ((mkRat (308321) 1000000))⟩,
    ⟨135, true, ((mkRat (62903) 200000))⟩,
    ⟨159, true, ((mkRat (84) 625))⟩,
    ⟨178, true, ((mkRat (97977) 1000000))⟩,
    ⟨345, true, ((mkRat (14827) 40000))⟩,
    ⟨458, true, ((mkRat (108647) 500000))⟩,
    ⟨459, true, ((mkRat (172379) 1000000))⟩,
    ⟨346, true, ((mkRat (129383) 1000000))⟩,
    ⟨489, true, ((mkRat (62009) 500000))⟩,
    ⟨57, true, ((mkRat (118879) 1000000))⟩,
    ⟨567, true, ((mkRat (14821) 125000))⟩,
    ⟨568, true, ((mkRat (201017) 1000000))⟩,
    ⟨569, true, ((mkRat (57481) 500000))⟩,
    ⟨146, true, ((mkRat (4347) 40000))⟩,
    ⟨157, false, ((mkRat (656813) 1000000))⟩,
    ⟨19, false, ((mkRat (133019) 200000))⟩,
    ⟨36, true, ((mkRat (161623) 1000000))⟩,
    ⟨169, true, ((mkRat (601) 5000))⟩,
    ⟨46, true, ((mkRat (34909) 100000))⟩,
    ⟨146, true, ((mkRat (115389) 1000000))⟩,
    ⟨149, true, ((mkRat (51679) 500000))⟩,
    ⟨69, true, ((mkRat (63729) 500000))⟩,
    ⟨39, true, ((mkRat (382081) 1000000))⟩,
    ⟨48, true, ((mkRat (201647) 500000))⟩,
    ⟨49, true, ((mkRat (358379) 1000000))⟩,
    ⟨167, true, ((mkRat (1531) 5000))⟩,
    ⟨348, true, ((mkRat (155009) 500000))⟩,
    ⟨359, true, ((mkRat (150481) 500000))⟩,
    ⟨346, true, ((mkRat (130331) 1000000))⟩,
    ⟨139, true, ((mkRat (16809) 125000))⟩,
    ⟨36, true, ((mkRat (161891) 1000000))⟩,
    ⟨367, true, ((mkRat (49393) 500000))⟩,
    ⟨178, true, ((mkRat (100329) 1000000))⟩,
    ⟨156, true, ((mkRat (133119) 1000000))⟩,
    ⟨456, true, ((mkRat (29077) 200000))⟩,
    ⟨159, true, ((mkRat (158721) 1000000))⟩,
    ⟨16, true, ((mkRat (319119) 1000000))⟩,
    ⟨19, true, ((mkRat (344721) 1000000))⟩,
    ⟨135, true, ((mkRat (319119) 1000000))⟩,
    ⟨137, true, ((mkRat (40059) 125000))⟩,
    ⟨357, true, ((mkRat (155177) 500000))⟩,
    ⟨345, true, ((mkRat (375521) 1000000))⟩,
    ⟨458, true, ((mkRat (7083) 31250))⟩,
    ⟨459, true, ((mkRat (190247) 1000000))⟩,
    ⟨346, true, ((mkRat (8149) 62500))⟩,
    ⟨489, true, ((mkRat (31339) 250000))⟩,
    ⟨567, true, ((mkRat (122811) 1000000))⟩,
    ⟨568, true, ((mkRat (40439) 200000))⟩,
    ⟨569, true, ((mkRat (23511) 200000))⟩,
    ⟨157, false, ((mkRat (328267) 500000))⟩,
    ⟨367, true, ((mkRat (100133) 1000000))⟩,
    ⟨19, false, ((mkRat (332499) 500000))⟩,
    ⟨36, true, ((mkRat (80953) 500000))⟩,
    ⟨368, true, ((mkRat (170899) 1000000))⟩,
    ⟨169, true, ((mkRat (62387) 500000))⟩,
    ⟨46, true, ((mkRat (175963) 500000))⟩,
    ⟨146, true, ((mkRat (361) 3125))⟩,
    ⟨69, true, ((mkRat (799) 6250))⟩,
    ⟨39, true, ((mkRat (191373) 500000))⟩,
    ⟨48, true, ((mkRat (25791) 62500))⟩,
    ⟨49, true, ((mkRat (376247) 1000000))⟩,
    ⟨167, true, ((mkRat (155387) 500000))⟩,
    ⟨348, true, ((mkRat (77839) 250000))⟩,
    ⟨357, true, ((mkRat (39493) 125000))⟩,
    ⟨359, true, ((mkRat (60711) 200000))⟩,
    ⟨346, true, ((mkRat (130387) 1000000))⟩,
    ⟨139, true, ((mkRat (2103) 15625))⟩,
    ⟨36, true, ((mkRat (161907) 1000000))⟩,
    ⟨367, true, ((mkRat (5051) 50000))⟩,
    ⟨156, true, ((mkRat (133663) 1000000))⟩,
    ⟨456, true, ((mkRat (29193) 200000))⟩,
    ⟨159, true, ((mkRat (166221) 1000000))⟩,
    ⟨16, true, ((mkRat (319663) 1000000))⟩,
    ⟨19, true, ((mkRat (352221) 1000000))⟩,
    ⟨135, true, ((mkRat (319663) 1000000))⟩,
    ⟨137, true, ((mkRat (20037) 62500))⟩,
    ⟨357, true, ((mkRat (316831) 1000000))⟩,
    ⟨458, true, ((mkRat (11517) 50000))⟩,
    ⟨459, true, ((mkRat (196813) 1000000))⟩,
    ⟨346, true, ((mkRat (32597) 250000))⟩,
    ⟨489, true, ((mkRat (31583) 250000))⟩,
    ⟨567, true, ((mkRat (24691) 200000))⟩,
    ⟨568, true, ((mkRat (202199) 1000000))⟩,
    ⟨569, true, ((mkRat (117861) 1000000))⟩,
    ⟨367, true, ((mkRat (5059) 50000))⟩,
    ⟨368, true, ((mkRat (171081) 1000000))⟩,
    ⟨169, true, ((mkRat (125409) 1000000))⟩,
    ⟨46, true, ((mkRat (353059) 1000000))⟩,
    ⟨146, true, ((mkRat (115521) 1000000))⟩,
    ⟨69, true, ((mkRat (15999) 125000))⟩,
    ⟨39, true, ((mkRat (382899) 1000000))⟩,
    ⟨48, true, ((mkRat (20817) 50000))⟩,
    ⟨49, true, ((mkRat (382813) 1000000))⟩,
    ⟨167, true, ((mkRat (311409) 1000000))⟩,
    ⟨234, true, ((mkRat (79097) 250000))⟩,
    ⟨348, true, ((mkRat (78083) 250000))⟩,
    ⟨357, true, ((mkRat (63527) 200000))⟩,
    ⟨359, true, ((mkRat (303861) 1000000))⟩,
    ⟨139, true, ((mkRat (6731) 50000))⟩,
    ⟨367, true, ((mkRat (25327) 250000))⟩,
    ⟨368, true, ((mkRat (171211) 1000000))⟩,
    ⟨156, true, ((mkRat (133727) 1000000))⟩,
    ⟨159, true, ((mkRat (84283) 500000))⟩,
    ⟨19, true, ((mkRat (177283) 500000))⟩,
    ⟨135, true, ((mkRat (319727) 1000000))⟩,
    ⟨137, true, ((mkRat (16031) 50000))⟩,
    ⟨357, true, ((mkRat (317763) 1000000))⟩,
    ⟨458, true, ((mkRat (115893) 500000))⟩,
    ⟨459, true, ((mkRat (199187) 1000000))⟩,
    ⟨489, true, ((mkRat (31679) 250000))⟩,
    ⟨567, true, ((mkRat (15443) 125000))⟩,
    ⟨569, true, ((mkRat (117897) 1000000))⟩,
    ⟨367, true, ((mkRat (101333) 1000000))⟩,
    ⟨169, true, ((mkRat (25099) 200000))⟩,
    ⟨46, true, ((mkRat (176751) 500000))⟩,
    ⟨69, true, ((mkRat (32013) 250000))⟩,
    ⟨39, true, ((mkRat (382959) 1000000))⟩,
    ⟨48, true, ((mkRat (208893) 500000))⟩,
    ⟨49, true, ((mkRat (385187) 1000000))⟩,
    ⟨167, true, ((mkRat (62299) 200000))⟩,
    ⟨348, true, ((mkRat (78179) 250000))⟩,
    ⟨357, true, ((mkRat (317877) 1000000))⟩,
    ⟨359, true, ((mkRat (303897) 1000000))⟩,
    ⟨139, true, ((mkRat (134631) 1000000))⟩,
    ⟨367, true, ((mkRat (101351) 1000000))⟩,
    ⟨368, true, ((mkRat (85631) 500000))⟩,
    ⟨156, true, ((mkRat (66867) 500000))⟩,
    ⟨159, true, ((mkRat (42341) 250000))⟩,
    ⟨19, true, ((mkRat (88841) 250000))⟩,
    ⟨135, true, ((mkRat (159867) 500000))⟩,
    ⟨137, true, ((mkRat (320631) 1000000))⟩,
    ⟨357, true, ((mkRat (63579) 200000))⟩,
    ⟨458, true, ((mkRat (232347) 1000000))⟩,
    ⟨459, true, ((mkRat (5001) 25000))⟩,
    ⟨489, true, ((mkRat (126867) 1000000))⟩,
    ⟨567, true, ((mkRat (30889) 250000))⟩,
    ⟨569, true, ((mkRat (58951) 500000))⟩,
    ⟨367, true, ((mkRat (20271) 200000))⟩,
    ⟨169, true, ((mkRat (62753) 500000))⟩,
    ⟨46, true, ((mkRat (353677) 1000000))⟩,
    ⟨69, true, ((mkRat (5123) 40000))⟩,
    ⟨39, true, ((mkRat (191491) 500000))⟩,
    ⟨48, true, ((mkRat (418347) 1000000))⟩,
    ⟨49, true, ((mkRat (9651) 25000))⟩,
    ⟨167, true, ((mkRat (155753) 500000))⟩,
    ⟨348, true, ((mkRat (312867) 1000000))⟩,
    ⟨357, true, ((mkRat (317911) 1000000))⟩,
    ⟨359, true, ((mkRat (151951) 500000))⟩,
    ⟨139, true, ((mkRat (26927) 200000))⟩,
    ⟨367, true, ((mkRat (50679) 500000))⟩,
    ⟨368, true, ((mkRat (171283) 1000000))⟩,
    ⟨156, true, ((mkRat (26747) 200000))⟩,
    ⟨159, true, ((mkRat (33929) 200000))⟩,
    ⟨19, true, ((mkRat (71129) 200000))⟩,
    ⟨135, true, ((mkRat (63947) 200000))⟩,
    ⟨137, true, ((mkRat (64127) 200000))⟩,
    ⟨357, true, ((mkRat (158957) 500000))⟩,
    ⟨458, true, ((mkRat (58141) 250000))⟩,
    ⟨459, true, ((mkRat (200347) 1000000))⟩,
    ⟨489, true, ((mkRat (5077) 40000))⟩,
    ⟨567, true, ((mkRat (61779) 500000))⟩,
    ⟨367, true, ((mkRat (101359) 1000000))⟩,
    ⟨46, true, ((mkRat (22109) 62500))⟩,
    ⟨69, true, ((mkRat (32021) 250000))⟩,
    ⟨39, true, ((mkRat (382991) 1000000))⟩,
    ⟨48, true, ((mkRat (104641) 250000))⟩,
    ⟨49, true, ((mkRat (386347) 1000000))⟩,
    ⟨348, true, ((mkRat (12517) 40000))⟩,
    ⟨357, true, ((mkRat (317917) 1000000))⟩,
    ⟨367, true, ((mkRat (1267) 12500))⟩,
    ⟨368, true, ((mkRat (17129) 100000))⟩,
    ⟨159, true, ((mkRat (84873) 500000))⟩,
    ⟨19, true, ((mkRat (177873) 500000))⟩,
    ⟨357, true, ((mkRat (158959) 500000))⟩,
    ⟨458, true, ((mkRat (29081) 125000))⟩,
    ⟨459, true, ((mkRat (200457) 1000000))⟩,
    ⟨489, true, ((mkRat (31737) 250000))⟩,
    ⟨46, true, ((mkRat (35377) 100000))⟩,
    ⟨69, true, ((mkRat (16011) 125000))⟩,
    ⟨39, true, ((mkRat (76599) 200000))⟩,
    ⟨48, true, ((mkRat (52331) 125000))⟩,
    ⟨49, true, ((mkRat (386457) 1000000))⟩,
    ⟨348, true, ((mkRat (78237) 250000))⟩,
    ⟨159, true, ((mkRat (84891) 500000))⟩,
    ⟨19, true, ((mkRat (177891) 500000))⟩,
    ⟨458, true, ((mkRat (5817) 25000))⟩,
    ⟨459, true, ((mkRat (12531) 62500))⟩,
    ⟨489, true, ((mkRat (126957) 1000000))⟩,
    ⟨48, true, ((mkRat (10467) 25000))⟩,
    ⟨49, true, ((mkRat (6039) 15625))⟩,
    ⟨348, true, ((mkRat (312957) 1000000))⟩,
    ⟨368, true, ((mkRat (34259) 200000))⟩,
    ⟨458, true, ((mkRat (58173) 250000))⟩,
    ⟨459, true, ((mkRat (20051) 100000))⟩,
    ⟨48, true, ((mkRat (104673) 250000))⟩,
    ⟨49, true, ((mkRat (38651) 100000))⟩,
    ⟨46, true, ((mkRat (176893) 500000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmmStage1Records_eq : bittt_node_rmmppppmmmmpppmmmmmStage1Records = bittt_node_rmmppppmmmmpppmmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area0_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area1_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area2_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area3_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area4_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area5_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area6_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area7_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area8_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area9_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area10_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area11_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area12_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area13_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area14_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area15_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area16_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area17_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area18_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records (216,4) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Area_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 4)] bittt_node_rmmppppmmmmpppmmmmmStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmStage1Area0_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area1_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area2_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area3_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area4_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area5_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area6_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area7_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area8_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area9_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area10_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area11_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area12_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area13_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area14_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area15_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area16_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area17_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Area18_checked]

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.factors (16,2)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Factors_checked : bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmStage1Factors0_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Factors1_checked, bittt_node_rmmppppmmmmpppmmmmmStage1Factors2_checked]

def bittt_node_rmmppppmmmmpppmmmmmStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmmmmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (178373) 200000)), ((mkRat (43783) 100000), (mkRat (41993) 50000)), ((mkRat (110189) 1000000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (144011) 500000)), ((mkRat (29159) 250000), (mkRat (40849) 200000)), ((mkRat (226731) 1000000), (mkRat (61769) 125000)), ((mkRat (379133) 1000000), (mkRat (395281) 500000)), ((mkRat (243099) 1000000), (mkRat (546707) 1000000)), ((mkRat (419149) 500000), 1), ((mkRat (470083) 1000000), (mkRat (109999) 125000)), ((mkRat (513759) 1000000), (mkRat (439597) 500000)), ((mkRat (911751) 1000000), 1), ((mkRat (10899) 25000), (mkRat (42303) 50000)), ((mkRat (474259) 1000000), (mkRat (396849) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmmmStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1CutData1 = some bittt_node_rmmppppmmmmpppmmmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmmmmmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (178373) 200000)), ((mkRat (43783) 100000), (mkRat (41993) 50000)), ((mkRat (27683) 250000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (144011) 500000)), ((mkRat (29159) 250000), (mkRat (40849) 200000)), ((mkRat (226731) 1000000), (mkRat (246441) 500000)), ((mkRat (379133) 1000000), (mkRat (789449) 1000000)), ((mkRat (243099) 1000000), (mkRat (546707) 1000000)), ((mkRat (419149) 500000), 1), ((mkRat (470083) 1000000), (mkRat (109999) 125000)), ((mkRat (513759) 1000000), (mkRat (175821) 200000)), ((mkRat (911751) 1000000), 1), ((mkRat (10899) 25000), (mkRat (42303) 50000)), ((mkRat (237263) 500000), (mkRat (396849) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmmmStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmStage1CutBox1 bittt_node_rmmppppmmmmpppmmmmmStage1CutData2 = some bittt_node_rmmppppmmmmpppmmmmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmStage1CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmmmmmStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (891851) 1000000)), ((mkRat (43783) 100000), (mkRat (41993) 50000)), ((mkRat (27683) 250000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (144011) 500000)), ((mkRat (29159) 250000), (mkRat (40849) 200000)), ((mkRat (226731) 1000000), (mkRat (246441) 500000)), ((mkRat (379133) 1000000), (mkRat (789449) 1000000)), ((mkRat (243659) 1000000), (mkRat (546707) 1000000)), ((mkRat (419149) 500000), 1), ((mkRat (235313) 500000), (mkRat (35199) 40000)), ((mkRat (513759) 1000000), (mkRat (175821) 200000)), ((mkRat (911751) 1000000), 1), ((mkRat (10899) 25000), (mkRat (845963) 1000000)), ((mkRat (237263) 500000), (mkRat (396849) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmmmStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmStage1CutBox2 bittt_node_rmmppppmmmmpppmmmmmStage1CutData3 = some bittt_node_rmmppppmmmmpppmmmmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmStage1CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmmmmmStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (891851) 1000000)), ((mkRat (43783) 100000), (mkRat (41993) 50000)), ((mkRat (27683) 250000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (144011) 500000)), ((mkRat (29159) 250000), (mkRat (40849) 200000)), ((mkRat (56689) 250000), (mkRat (246441) 500000)), ((mkRat (47399) 125000), (mkRat (789449) 1000000)), ((mkRat (243659) 1000000), (mkRat (541253) 1000000)), ((mkRat (419149) 500000), 1), ((mkRat (235313) 500000), (mkRat (35199) 40000)), ((mkRat (513759) 1000000), (mkRat (175821) 200000)), ((mkRat (911751) 1000000), 1), ((mkRat (108997) 250000), (mkRat (845963) 1000000)), ((mkRat (237263) 500000), (mkRat (396837) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmmmStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmStage1CutBox3 bittt_node_rmmppppmmmmpppmmmmmStage1CutData4 = some bittt_node_rmmppppmmmmpppmmmmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmStage1CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmmmmmStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (891851) 1000000)), ((mkRat (43783) 100000), (mkRat (41993) 50000)), ((mkRat (27683) 250000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (144011) 500000)), ((mkRat (29159) 250000), (mkRat (20381) 100000)), ((mkRat (56689) 250000), (mkRat (492869) 1000000)), ((mkRat (47399) 125000), (mkRat (157861) 200000)), ((mkRat (243659) 1000000), (mkRat (541253) 1000000)), ((mkRat (419149) 500000), 1), ((mkRat (235313) 500000), (mkRat (35199) 40000)), ((mkRat (513759) 1000000), (mkRat (175821) 200000)), ((mkRat (912243) 1000000), 1), ((mkRat (108997) 250000), (mkRat (845963) 1000000)), ((mkRat (474991) 1000000), (mkRat (396837) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmmmStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmStage1CutBox4 bittt_node_rmmppppmmmmpppmmmmmStage1CutData5 = some bittt_node_rmmppppmmmmpppmmmmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmStage1CutData6 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppmmmmmStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (43783) 100000), (mkRat (41993) 50000)), ((mkRat (27683) 250000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (144011) 500000)), ((mkRat (29159) 250000), (mkRat (20381) 100000)), ((mkRat (113411) 500000), (mkRat (492869) 1000000)), ((mkRat (47399) 125000), (mkRat (157861) 200000)), ((mkRat (60921) 250000), (mkRat (541253) 1000000)), ((mkRat (419149) 500000), 1), ((mkRat (235313) 500000), (mkRat (35199) 40000)), ((mkRat (51381) 100000), (mkRat (175821) 200000)), ((mkRat (912243) 1000000), 1), ((mkRat (108997) 250000), (mkRat (845899) 1000000)), ((mkRat (474991) 1000000), (mkRat (396837) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmmmStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmStage1CutBox5 bittt_node_rmmppppmmmmpppmmmmmStage1CutData6 = some bittt_node_rmmppppmmmmpppmmmmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmStage1CutData7 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmpppmmmmmStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (43783) 100000), (mkRat (41993) 50000)), ((mkRat (27683) 250000), (mkRat (212393) 1000000)), ((mkRat (104269) 1000000), (mkRat (144011) 500000)), ((mkRat (29159) 250000), (mkRat (20381) 100000)), ((mkRat (113411) 500000), (mkRat (49281) 100000)), ((mkRat (47399) 125000), (mkRat (157861) 200000)), ((mkRat (60921) 250000), (mkRat (135293) 250000)), ((mkRat (419149) 500000), 1), ((mkRat (235313) 500000), (mkRat (35199) 40000)), ((mkRat (51381) 100000), (mkRat (175821) 200000)), ((mkRat (912243) 1000000), 1), ((mkRat (109009) 250000), (mkRat (845899) 1000000)), ((mkRat (474991) 1000000), (mkRat (198409) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmStage1CutBox6 bittt_node_rmmppppmmmmpppmmmmmStage1CutData7 = some bittt_node_rmmppppmmmmpppmmmmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmStage1CutData8 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.updates.drop 35).take 1
def bittt_node_rmmppppmmmmpppmmmmmStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (43783) 100000), (mkRat (41993) 50000)), ((mkRat (27683) 250000), (mkRat (212393) 1000000)), ((mkRat (104269) 1000000), (mkRat (144011) 500000)), ((mkRat (29159) 250000), (mkRat (20381) 100000)), ((mkRat (113411) 500000), (mkRat (49281) 100000)), ((mkRat (47399) 125000), (mkRat (157861) 200000)), ((mkRat (60921) 250000), (mkRat (135293) 250000)), ((mkRat (419149) 500000), 1), ((mkRat (235313) 500000), (mkRat (35199) 40000)), ((mkRat (51381) 100000), (mkRat (175821) 200000)), ((mkRat (912243) 1000000), 1), ((mkRat (109009) 250000), (mkRat (845899) 1000000)), ((mkRat (475011) 1000000), (mkRat (198409) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmStage1Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmStage1CutBox7 bittt_node_rmmppppmmmmpppmmmmmStage1CutData8 = some bittt_node_rmmppppmmmmpppmmmmmStage1CutBox8 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmStage1CutData1 ++ (bittt_node_rmmppppmmmmpppmmmmmStage1CutData2 ++ (bittt_node_rmmppppmmmmpppmmmmmStage1CutData3 ++ (bittt_node_rmmppppmmmmpppmmmmmStage1CutData4 ++ (bittt_node_rmmppppmmmmpppmmmmmStage1CutData5 ++ (bittt_node_rmmppppmmmmpppmmmmmStage1CutData6 ++ (bittt_node_rmmppppmmmmpppmmmmmStage1CutData7 ++ (bittt_node_rmmppppmmmmpppmmmmmStage1CutData8)))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmmmmStage1CutBox8 = bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmStage1Input updates = some bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmStage1Cut7_checked (bittt_node_rmmppppmmmmpppmmmmmStage1Cut8_checked)))))))))

theorem bittt_node_rmmppppmmmmpppmmmmmStage1Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmmmStage1.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmStage1Factors_checked bittt_node_rmmppppmmmmpppmmmmmStage1Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmmmStage1_checked : bittt_node_rmmppppmmmmpppmmmmmStage1.check .bittt bittt_node_rmmppppmmmmpppmmmmmStage1Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmStage1Signs_checked bittt_node_rmmppppmmmmpppmmmmmStage1Area_checked (bittt_node_rmmppppmmmmpppmmmmmStage1Records_eq ▸ bittt_node_rmmppppmmmmpppmmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
