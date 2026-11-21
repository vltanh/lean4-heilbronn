module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmpppp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmppppStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-92010016893) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-41534220869) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-18263) 500000)),
    .box (1, 3, 9) true ((mkRat (10156761809) 113375000000)),
    .box (1, 5, 7) true ((mkRat (2978220549) 40000000000)),
    .box (1, 5, 8) true ((mkRat (-2888379931) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (2347726991) 50000000000)),
    .box (1, 6, 8) true ((mkRat (18142798633) 500000000000)),
    .box (2, 5, 7) false ((mkRat (17959611013) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (43827178931) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (693016749) 40000000000)),
    .box (6, 7, 9) true ((mkRat (4622860827) 50000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 2, ((2, 7, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (266229447) 1000000000)),
    .capacity ⟨(1, 4, 9), [], 6, ((1, 6, 9), true)⟩ false ((mkRat (119307183) 500000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (39332103) 250000000))),
    (.floor (0, 1, 7) false, ((mkRat (128185617) 250000000))),
    (.floor (0, 1, 9) false, ((mkRat (54371777) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (485339) 1000000))),
    (.floor (0, 2, 5) true, ((mkRat (151294241131) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 2, 9) true .box, ((mkRat (882153) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (301429543) 500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (406724777) 500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (480055499) 500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (955176883) 1000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (160986080161) 226750000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (418087277) 500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [22, 7, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (200811) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [30, 4, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (403487) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [46, 30, 20], ⟨areaIndex (0, 1, 9), false, ((mkRat (348077) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [54, 39, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (583177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [9, 60, 0, 17, 52], ⟨areaIndex (0, 1, 5), true, ((mkRat (184473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 17, 9, 15, 52], ⟨areaIndex (0, 4, 5), true, ((mkRat (40563) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 17, 9, 20, 52], ⟨areaIndex (0, 5, 9), true, ((mkRat (11781) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [21, 63, 22, 0, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (116009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 9⟩), [25, 1, 28, 0, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (6571) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [67, 9, 66, 8, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (25311) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [34, 0, 67, 11, 49], ⟨areaIndex (1, 3, 7), true, ((mkRat (28113) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 67, 13, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (69353) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [36, 0, 66, 10, 50], ⟨areaIndex (1, 3, 6), true, ((mkRat (24991) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 9⟩), [70, 9, 66, 13, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (119209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [68, 10, 36, 8, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (29761) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [72, 10, 36, 13, 50], ⟨areaIndex (3, 6, 9), true, ((mkRat (125449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 28, 8, 62], ⟨areaIndex (1, 3, 4), true, ((mkRat (37119) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [35, 14, 39, 8, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (9953) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [35, 4, 28, 13, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (36339) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 19, 39, 13, 62], ⟨areaIndex (3, 7, 9), true, ((mkRat (31033) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [21, 17, 31, 60, 22, 12, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (203061) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [9, 23, 36, 59, 10, 22, 55], ⟨areaIndex (0, 5, 6), true, ((mkRat (101337) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 8), [16, 24, 18, 79, 17, 69, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (103517) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [35, 63, 76, 79, 13, 26, 49], ⟨areaIndex (1, 5, 9), true, ((mkRat (7699) 62500))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [8, 30, 35, 60, 13, 27, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (26909) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [75, 7, 8, 22, 1, 31, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (126349) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [35, 7, 83, 31, 13, 84, 49], ⟨areaIndex (2, 5, 9), true, ((mkRat (163229) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [12, 39, 20, 34, 13, 38, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (81153) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [71, 10, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (156409) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 10, 80], ⟨areaIndex (0, 3, 5), true, ((mkRat (287337) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [52, 88, 17], ⟨areaIndex (3, 5, 8), false, ((mkRat (289887) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 83, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (50159) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [16, 17, 81], ⟨areaIndex (0, 7, 8), true, ((mkRat (289517) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 65, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (35031) 125000))⟩⟩,
    ⟨.relation (.affine (1, 5, 8, 9)), [30, 82, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (4831) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 78, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (68233) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 86, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (174153) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [45, 79, 88, 63, 83, 28, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (29457) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [87, 29, 80, 63, 8, 75, 73], ⟨areaIndex (3, 4, 5), true, ((mkRat (230557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [87, 29, 80, 63, 13, 77, 74], ⟨areaIndex (3, 5, 9), true, ((mkRat (4891) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 5, 0, 3, true⟩, [48, 85, 65, 7, 5, 53], ⟨areaIndex (0, 3, 5), false, ((mkRat (297051) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [49, 97, 64, 88, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (155893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 97, 64, 88, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (473457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 8, false⟩, [49, 97, 64, 88, 12, 95], ⟨areaIndex (3, 5, 8), true, ((mkRat (65589) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [49, 97, 64, 88, 91, 37, 38], ⟨areaIndex (5, 7, 8), true, ((mkRat (138703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [99, 36, 80, 10, 0, 79], ⟨areaIndex (1, 3, 6), true, ((mkRat (17553) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [52, 102, 17, 88, 0, 60], ⟨areaIndex (0, 1, 5), true, ((mkRat (23497) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [52, 102, 17, 88, 8, 90], ⟨areaIndex (0, 4, 5), true, ((mkRat (201267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 9, true⟩, [52, 102, 17, 88, 13, 20], ⟨areaIndex (0, 5, 9), true, ((mkRat (5941) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [52, 102, 17, 88, 47, 33], ⟨areaIndex (2, 5, 8), false, ((mkRat (297427) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [52, 102, 17, 88, 49, 95], ⟨areaIndex (3, 4, 5), false, ((mkRat (309) 625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [53, 98, 107, 88, 1, 75, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (49591) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 39, 92, 83, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (581929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [57, 39, 78, 35, 0, 1, 3], ⟨areaIndex (0, 1, 9), true, ((mkRat (361) 1600))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [57, 39, 78, 35, 49, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (83943) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 40, 86, 35, 79, 110, 93], ⟨areaIndex (1, 5, 9), true, ((mkRat (34991) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 100, 105], ⟨areaIndex (0, 1, 2), true, ((mkRat (436869) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [30, 112, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (3293) 8000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [113, 98, 107], ⟨areaIndex (0, 3, 5), false, ((mkRat (274367) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [16, 17, 103], ⟨areaIndex (0, 7, 8), true, ((mkRat (324703) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [16, 107, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (8783) 31250))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [32, 23, 104], ⟨areaIndex (1, 2, 3), true, ((mkRat (40803) 125000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 9), [30, 114, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (81491) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [40, 96, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (75957) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 75, 13, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (84523) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [36, 0, 79, 10, 117], ⟨areaIndex (1, 3, 6), true, ((mkRat (76017) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [97, 10, 36, 8, 117], ⟨areaIndex (3, 4, 6), true, ((mkRat (181109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [98, 10, 36, 13, 117], ⟨areaIndex (3, 6, 9), true, ((mkRat (150777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 28, 8, 111], ⟨areaIndex (1, 3, 4), true, ((mkRat (29759) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [79, 17, 121, 88, 89], ⟨areaIndex (0, 1, 5), true, ((mkRat (4853) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 106, 84, 88, 109], ⟨areaIndex (0, 2, 5), true, ((mkRat (18701) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 119, 39, 13, 111], ⟨areaIndex (3, 7, 9), true, ((mkRat (77913) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [120, 17, 31, 116, 22, 12, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (104871) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [88, 23, 36, 115, 10, 22, 55], ⟨areaIndex (0, 5, 6), true, ((mkRat (53523) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [94, 128, 14, 131, 11, 110, 49], ⟨areaIndex (1, 5, 7), true, ((mkRat (60387) 250000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [8, 30, 35, 116, 13, 27, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (216177) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [127, 129, 8, 22, 1, 31, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (2058) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [16, 95, 118, 97, 17, 94, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (28039) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [16, 35, 119, 97, 107, 94, 49], ⟨areaIndex (5, 7, 9), true, ((mkRat (106801) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [122, 10, 17, 125, 90, 36, 101], ⟨areaIndex (3, 6, 8), true, ((mkRat (6963) 40000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [12, 39, 20, 94, 13, 38, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (84179) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 129, 128], ⟨areaIndex (0, 1, 2), true, ((mkRat (47413) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [124, 10, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (377483) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [133, 128, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (132167) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 10, 132], ⟨areaIndex (0, 3, 5), true, ((mkRat (146523) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [52, 143, 17], ⟨areaIndex (3, 5, 8), false, ((mkRat (114813) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 134, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (402177) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [16, 17, 136], ⟨areaIndex (0, 7, 8), true, ((mkRat (65239) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 107, 137], ⟨areaIndex (0, 7, 9), true, ((mkRat (294857) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [139, 123, 30], ⟨areaIndex (1, 3, 8), true, ((mkRat (107601) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 130, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (170913) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 139, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (177179) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 8, 5) true)) ⟨areaIndex (2, 3, 5), areaIndex (2, 5, 8), areaIndex (2, 3, 8), (mkRat (1023) 1000)⟩, [31, 108], ⟨areaIndex (2, 3, 8), true, ((mkRat (116767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [45, 131, 143, 128, 45], ⟨areaIndex (0, 1, 5), false, ((mkRat (124303) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [45, 131, 143, 128, 134, 28, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (23767) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [141, 29, 132, 128, 8, 127, 125], ⟨areaIndex (3, 4, 5), true, ((mkRat (24201) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [141, 29, 132, 128, 12, 148, 138], ⟨areaIndex (3, 5, 8), true, ((mkRat (137233) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [141, 29, 132, 128, 13, 123, 126], ⟨areaIndex (3, 5, 9), true, ((mkRat (220283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [49, 154, 106, 143, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (274037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 154, 106, 143, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (91259) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [157, 36, 132, 10, 45, 152], ⟨areaIndex (0, 1, 6), false, ((mkRat (149) 200))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [157, 36, 132, 10, 0, 131], ⟨areaIndex (1, 3, 6), true, ((mkRat (153351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [52, 155, 17, 143, 8, 145], ⟨areaIndex (0, 4, 5), true, ((mkRat (20393) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 9, true⟩, [52, 155, 17, 143, 13, 20], ⟨areaIndex (0, 5, 9), true, ((mkRat (95609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [52, 155, 17, 143, 47, 151], ⟨areaIndex (2, 5, 8), false, ((mkRat (117321) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [52, 155, 17, 143, 49, 150], ⟨areaIndex (3, 4, 5), false, ((mkRat (484587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [113, 156, 162, 143, 113], ⟨areaIndex (0, 3, 5), false, ((mkRat (261769) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [113, 156, 162, 143, 1, 127, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (49677) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [113, 156, 162, 143, 146, 37, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (77097) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 39, 147, 134, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (14183) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [57, 39, 130, 35, 0, 1, 142], ⟨areaIndex (0, 1, 9), true, ((mkRat (113847) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 40, 139, 35, 131, 166, 121], ⟨areaIndex (1, 5, 9), true, ((mkRat (7157) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [131, 143, 128], ⟨areaIndex (0, 1, 3), true, ((mkRat (174227) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [30, 169, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (206847) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [16, 17, 167], ⟨areaIndex (0, 7, 8), true, ((mkRat (170097) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [16, 162, 137], ⟨areaIndex (0, 7, 9), true, ((mkRat (29541) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [32, 23, 160], ⟨areaIndex (1, 2, 3), true, ((mkRat (339351) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 9), [30, 170, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (16457) 50000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [40, 153, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (60967) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 171, 127, 13, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (84771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [154, 10, 36, 8, 165], ⟨areaIndex (3, 4, 6), true, ((mkRat (9593) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [156, 10, 36, 13, 165], ⟨areaIndex (3, 6, 9), true, ((mkRat (16241) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 28, 8, 168], ⟨areaIndex (1, 3, 4), true, ((mkRat (76313) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [131, 17, 176, 143, 144], ⟨areaIndex (0, 1, 5), true, ((mkRat (50499) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 161, 135, 143, 164], ⟨areaIndex (0, 2, 5), true, ((mkRat (98531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 174, 39, 13, 168], ⟨areaIndex (3, 7, 9), true, ((mkRat (10137) 62500))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [175, 17, 31, 172, 22, 12, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (105761) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [143, 23, 36, 140, 10, 22, 55], ⟨areaIndex (0, 5, 6), true, ((mkRat (4507) 40000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [149, 182, 14, 185, 11, 166, 49], ⟨areaIndex (1, 5, 7), true, ((mkRat (30711) 125000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [8, 30, 35, 172, 13, 27, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (216407) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [181, 183, 8, 22, 1, 31, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (133963) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [177, 10, 17, 179, 145, 36, 158], ⟨areaIndex (3, 6, 8), true, ((mkRat (45801) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [12, 39, 20, 149, 13, 38, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (168423) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 3 7 8), [11, 42, 37, 162, 173, 156, 52], ⟨areaIndex (5, 7, 9), true, ((mkRat (57169) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 183, 182], ⟨areaIndex (0, 1, 2), true, ((mkRat (246029) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [185, 143, 182], ⟨areaIndex (0, 1, 3), true, ((mkRat (176641) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [187, 182, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (135171) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 10, 186], ⟨areaIndex (0, 3, 5), true, ((mkRat (11947) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [52, 196, 17], ⟨areaIndex (3, 5, 8), false, ((mkRat (142109) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 188, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (402407) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 162, 192], ⟨areaIndex (0, 7, 9), true, ((mkRat (302947) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [191, 178, 30], ⟨areaIndex (1, 3, 8), true, ((mkRat (86193) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 184, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (10881) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 191, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (354423) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 8, 5) true)) ⟨areaIndex (2, 3, 5), areaIndex (2, 5, 8), areaIndex (2, 3, 8), (mkRat (1023) 1000)⟩, [31, 163], ⟨areaIndex (2, 3, 8), true, ((mkRat (14877) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [45, 185, 196, 182, 45], ⟨areaIndex (0, 1, 5), false, ((mkRat (489803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [45, 185, 196, 182, 188, 28, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (119103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [159, 29, 186, 182, 8, 181, 179], ⟨areaIndex (3, 4, 5), true, ((mkRat (248827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [159, 29, 186, 182, 12, 200, 190], ⟨areaIndex (3, 5, 8), true, ((mkRat (284439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [159, 29, 186, 182, 13, 178, 180], ⟨areaIndex (3, 5, 9), true, ((mkRat (28731) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 206, 161, 196, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (443849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [165, 36, 186, 10, 45, 204], ⟨areaIndex (0, 1, 6), false, ((mkRat (731733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [165, 36, 186, 10, 194, 185], ⟨areaIndex (1, 3, 6), true, ((mkRat (81543) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [52, 207, 17, 196, 8, 198], ⟨areaIndex (0, 4, 5), true, ((mkRat (206359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 9, true⟩, [52, 207, 17, 196, 13, 20], ⟨areaIndex (0, 5, 9), true, ((mkRat (48077) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [52, 207, 17, 196, 47, 203], ⟨areaIndex (2, 5, 8), false, ((mkRat (23221) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [52, 207, 17, 196, 49, 202], ⟨areaIndex (3, 4, 5), false, ((mkRat (476677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [113, 208, 213, 196, 113], ⟨areaIndex (0, 3, 5), false, ((mkRat (128357) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [113, 208, 213, 196, 1, 181, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (99829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [113, 208, 213, 196, 173, 37, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (32137) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 39, 199, 188, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (55923) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [57, 39, 184, 35, 194, 1, 195], ⟨areaIndex (0, 1, 9), true, ((mkRat (28861) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 40, 191, 35, 185, 217, 176], ⟨areaIndex (1, 5, 9), true, ((mkRat (18017) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [185, 196, 182], ⟨areaIndex (0, 1, 3), true, ((mkRat (712193) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [30, 220, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (52111) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [16, 17, 218], ⟨areaIndex (0, 7, 8), true, ((mkRat (69337) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [16, 213, 192], ⟨areaIndex (0, 7, 9), true, ((mkRat (75873) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [32, 23, 211], ⟨areaIndex (1, 2, 3), true, ((mkRat (174543) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 9), [30, 221, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (41267) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [40, 205, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (305103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 222, 181, 13, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (86829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [206, 10, 36, 8, 216], ⟨areaIndex (3, 4, 6), true, ((mkRat (196873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [208, 10, 36, 13, 216], ⟨areaIndex (3, 6, 9), true, ((mkRat (167341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 28, 8, 219], ⟨areaIndex (1, 3, 4), true, ((mkRat (77417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [185, 17, 227, 196, 197], ⟨areaIndex (0, 1, 5), true, ((mkRat (20807) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 212, 189, 196, 215], ⟨areaIndex (0, 2, 5), true, ((mkRat (2559) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 225, 39, 13, 219], ⟨areaIndex (3, 7, 9), true, ((mkRat (165883) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [226, 17, 31, 223, 22, 12, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (106659) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [196, 23, 36, 193, 10, 22, 55], ⟨areaIndex (0, 5, 6), true, ((mkRat (115761) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [201, 233, 14, 236, 11, 217, 49], ⟨areaIndex (1, 5, 7), true, ((mkRat (250509) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [8, 30, 35, 223, 13, 27, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (216763) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [232, 234, 8, 22, 1, 31, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (135583) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [228, 10, 17, 230, 198, 36, 209], ⟨areaIndex (3, 6, 8), true, ((mkRat (23687) 125000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [12, 39, 20, 201, 13, 38, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (84521) 500000))⟩⟩,
    ⟨.relation (.six 5 9 0 3 7 8), [11, 42, 37, 213, 224, 208, 52], ⟨areaIndex (5, 7, 9), true, ((mkRat (59667) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 234, 233], ⟨areaIndex (0, 1, 2), true, ((mkRat (50579) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [236, 196, 233], ⟨areaIndex (0, 1, 3), true, ((mkRat (720063) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [238, 233, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (551579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 10, 237], ⟨areaIndex (0, 3, 5), true, ((mkRat (301761) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [52, 247, 17], ⟨areaIndex (3, 5, 8), false, ((mkRat (11307) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 239, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (402763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 213, 243], ⟨areaIndex (0, 7, 9), true, ((mkRat (38561) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [242, 229, 30], ⟨areaIndex (1, 3, 8), true, ((mkRat (4357) 10000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 235, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (351883) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 242, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (177521) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 8, 5) true)) ⟨areaIndex (2, 3, 5), areaIndex (2, 5, 8), areaIndex (2, 3, 8), (mkRat (1023) 1000)⟩, [31, 214], ⟨areaIndex (2, 3, 8), true, ((mkRat (4827) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [45, 236, 247, 233, 45], ⟨areaIndex (0, 1, 5), false, ((mkRat (484921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [45, 236, 247, 233, 239, 28, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (597) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [210, 29, 237, 233, 8, 232, 230], ⟨areaIndex (3, 4, 5), true, ((mkRat (126811) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [210, 29, 237, 233, 12, 251, 241], ⟨areaIndex (3, 5, 8), true, ((mkRat (58513) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [210, 29, 237, 233, 13, 229, 231], ⟨areaIndex (3, 5, 9), true, ((mkRat (58819) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 257, 212, 247, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (6812) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [216, 36, 237, 10, 45, 255], ⟨areaIndex (0, 1, 6), false, ((mkRat (362783) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [216, 36, 237, 10, 245, 236], ⟨areaIndex (1, 3, 6), true, ((mkRat (42267) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [52, 258, 17, 247, 8, 249], ⟨areaIndex (0, 4, 5), true, ((mkRat (41553) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 9, true⟩, [52, 258, 17, 247, 13, 20], ⟨areaIndex (0, 5, 9), true, ((mkRat (96453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [52, 258, 17, 247, 47, 254], ⟨areaIndex (2, 5, 8), false, ((mkRat (11543) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [52, 258, 17, 247, 49, 253], ⟨areaIndex (3, 4, 5), false, ((mkRat (472157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [113, 259, 264, 247, 113], ⟨areaIndex (0, 3, 5), false, ((mkRat (507701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [113, 259, 264, 247, 1, 232, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (12513) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [113, 259, 264, 247, 224, 37, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (164103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 39, 250, 239, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (553689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [57, 39, 235, 35, 245, 1, 246], ⟨areaIndex (0, 1, 9), true, ((mkRat (234057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 40, 242, 35, 236, 268, 227], ⟨areaIndex (1, 5, 9), true, ((mkRat (72351) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [236, 247, 233], ⟨areaIndex (0, 1, 3), true, ((mkRat (723149) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [30, 271, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (420057) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [16, 17, 269], ⟨areaIndex (0, 7, 8), true, ((mkRat (350103) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [16, 264, 243], ⟨areaIndex (0, 7, 9), true, ((mkRat (308787) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [32, 23, 262], ⟨areaIndex (1, 2, 3), true, ((mkRat (88767) 250000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 9), [30, 272, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (165351) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [40, 256, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (1527) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 273, 232, 13, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (176231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [257, 10, 36, 8, 267], ⟨areaIndex (3, 4, 6), true, ((mkRat (49993) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [259, 10, 36, 13, 267], ⟨areaIndex (3, 6, 9), true, ((mkRat (170223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 28, 8, 270], ⟨areaIndex (1, 3, 4), true, ((mkRat (4887) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [236, 17, 278, 247, 248], ⟨areaIndex (0, 1, 5), true, ((mkRat (105803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 263, 240, 247, 266], ⟨areaIndex (0, 2, 5), true, ((mkRat (104711) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 276, 39, 13, 270], ⟨areaIndex (3, 7, 9), true, ((mkRat (10527) 62500))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [277, 17, 31, 274, 22, 12, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (214759) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [247, 23, 36, 244, 10, 22, 55], ⟨areaIndex (0, 5, 6), true, ((mkRat (29491) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [252, 284, 14, 287, 11, 268, 49], ⟨areaIndex (1, 5, 7), true, ((mkRat (2029) 8000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [8, 30, 35, 274, 13, 27, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (43423) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [283, 285, 8, 22, 1, 31, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (34159) 250000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [279, 10, 17, 281, 249, 36, 260], ⟨areaIndex (3, 6, 8), true, ((mkRat (193721) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [12, 39, 20, 252, 13, 38, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (84701) 500000))⟩⟩,
    ⟨.relation (.six 5 9 0 3 7 8), [11, 42, 37, 264, 275, 259, 52], ⟨areaIndex (5, 7, 9), true, ((mkRat (1527) 12500))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 285, 284], ⟨areaIndex (0, 1, 2), true, ((mkRat (128507) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [287, 247, 284], ⟨areaIndex (0, 1, 3), true, ((mkRat (364063) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [289, 284, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (558231) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 10, 288], ⟨areaIndex (0, 3, 5), true, ((mkRat (75991) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [52, 298, 17], ⟨areaIndex (3, 5, 8), false, ((mkRat (563147) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 290, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (80623) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 264, 294], ⟨areaIndex (0, 7, 9), true, ((mkRat (311613) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [293, 280, 30], ⟨areaIndex (1, 3, 8), true, ((mkRat (438633) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 286, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (5538) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 293, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (177701) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 8, 5) true)) ⟨areaIndex (2, 3, 5), areaIndex (2, 5, 8), areaIndex (2, 3, 8), (mkRat (1023) 1000)⟩, [31, 265], ⟨areaIndex (2, 3, 8), true, ((mkRat (24319) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [45, 287, 298, 284, 45], ⟨areaIndex (0, 1, 5), false, ((mkRat (481277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [45, 287, 298, 284, 290, 28, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (59827) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [261, 29, 288, 284, 8, 283, 281], ⟨areaIndex (3, 4, 5), true, ((mkRat (25647) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [261, 29, 288, 284, 12, 302, 292], ⟨areaIndex (3, 5, 8), true, ((mkRat (148831) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [261, 29, 288, 284, 13, 280, 282], ⟨areaIndex (3, 5, 9), true, ((mkRat (47667) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 308, 263, 298, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (430917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [267, 36, 288, 10, 45, 306], ⟨areaIndex (0, 1, 6), false, ((mkRat (721803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [267, 36, 288, 10, 296, 287], ⟨areaIndex (1, 3, 6), true, ((mkRat (43179) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [52, 309, 17, 298, 8, 300], ⟨areaIndex (0, 4, 5), true, ((mkRat (261) 1250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 9, true⟩, [52, 309, 17, 298, 13, 20], ⟨areaIndex (0, 5, 9), true, ((mkRat (48333) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [52, 309, 17, 298, 47, 305], ⟨areaIndex (2, 5, 8), false, ((mkRat (287383) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [52, 309, 17, 298, 49, 304], ⟨areaIndex (3, 4, 5), false, ((mkRat (468953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [113, 310, 315, 298, 113], ⟨areaIndex (0, 3, 5), false, ((mkRat (504429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [113, 310, 315, 298, 1, 283, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (100299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 39, 301, 290, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (137641) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [57, 39, 286, 35, 296, 1, 297], ⟨areaIndex (0, 1, 9), true, ((mkRat (235969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 40, 293, 35, 287, 319, 278], ⟨areaIndex (1, 5, 9), true, ((mkRat (145107) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [287, 298, 284], ⟨areaIndex (0, 1, 3), true, ((mkRat (730329) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [30, 321, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (421969) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [309, 298, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (347313) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [16, 315, 294], ⟨areaIndex (0, 7, 9), true, ((mkRat (155913) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [32, 23, 313], ⟨areaIndex (1, 2, 3), true, ((mkRat (89679) 250000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 9), [30, 322, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (331107) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [40, 307, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (152827) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 323, 283, 13, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (17799) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [308, 10, 36, 8, 318], ⟨areaIndex (3, 4, 6), true, ((mkRat (100897) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [310, 10, 36, 13, 318], ⟨areaIndex (3, 6, 9), true, ((mkRat (171891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 28, 8, 320], ⟨areaIndex (1, 3, 4), true, ((mkRat (19659) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [287, 17, 328, 298, 299], ⟨areaIndex (0, 1, 5), true, ((mkRat (26773) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 314, 291, 298, 317], ⟨areaIndex (0, 2, 5), true, ((mkRat (53197) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 326, 39, 13, 320], ⟨areaIndex (3, 7, 9), true, ((mkRat (169901) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [327, 17, 31, 324, 22, 325, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (21569) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [298, 23, 36, 295, 10, 22, 55], ⟨areaIndex (0, 5, 6), true, ((mkRat (119331) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [303, 334, 14, 337, 11, 319, 49], ⟨areaIndex (1, 5, 7), true, ((mkRat (127899) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [8, 30, 35, 324, 13, 27, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (13583) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [333, 335, 8, 22, 1, 31, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (137351) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [16, 35, 326, 308, 315, 303, 49], ⟨areaIndex (5, 7, 9), true, ((mkRat (30989) 250000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [329, 10, 17, 331, 300, 36, 311], ⟨areaIndex (3, 6, 8), true, ((mkRat (49129) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [325, 39, 20, 303, 13, 38, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (169711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 335, 334], ⟨areaIndex (0, 1, 2), true, ((mkRat (129993) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [337, 298, 334], ⟨areaIndex (0, 1, 3), true, ((mkRat (366919) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [339, 334, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (281491) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 10, 338], ⟨areaIndex (0, 3, 5), true, ((mkRat (305331) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [309, 348, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (695993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [52, 348, 17], ⟨areaIndex (3, 5, 8), false, ((mkRat (28089) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 340, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (6302) 15625))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 315, 342], ⟨areaIndex (0, 7, 9), true, ((mkRat (156811) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [344, 330, 30], ⟨areaIndex (1, 3, 8), true, ((mkRat (440701) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 336, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (355901) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 344, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (355711) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 8, 5) true)) ⟨areaIndex (2, 3, 5), areaIndex (2, 5, 8), areaIndex (2, 3, 8), (mkRat (1023) 1000)⟩, [31, 316], ⟨areaIndex (2, 3, 8), true, ((mkRat (24449) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [45, 337, 348, 334, 45], ⟨areaIndex (0, 1, 5), false, ((mkRat (478979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [45, 337, 348, 334, 340, 28, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (14977) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [312, 29, 338, 334, 8, 333, 331], ⟨areaIndex (3, 4, 5), true, ((mkRat (129099) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [312, 29, 338, 334, 349, 353, 343], ⟨areaIndex (3, 5, 8), true, ((mkRat (7531) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [312, 29, 338, 334, 13, 330, 332], ⟨areaIndex (3, 5, 9), true, ((mkRat (240169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 359, 314, 348, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (213911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [318, 36, 338, 10, 45, 357], ⟨areaIndex (0, 1, 6), false, ((mkRat (28783) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [318, 36, 338, 10, 346, 337], ⟨areaIndex (1, 3, 6), true, ((mkRat (175061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [52, 360, 17, 348, 8, 351], ⟨areaIndex (0, 4, 5), true, ((mkRat (104721) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 9, true⟩, [52, 360, 17, 348, 13, 20], ⟨areaIndex (0, 5, 9), true, ((mkRat (48399) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [52, 360, 17, 348, 47, 356], ⟨areaIndex (2, 5, 8), false, ((mkRat (573279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [52, 360, 17, 348, 49, 355], ⟨areaIndex (3, 4, 5), false, ((mkRat (233469) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [113, 361, 366, 348, 113], ⟨areaIndex (0, 3, 5), false, ((mkRat (502463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [113, 361, 366, 348, 1, 333, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (100411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 39, 352, 340, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (109711) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [57, 39, 336, 35, 346, 1, 347], ⟨areaIndex (0, 1, 9), true, ((mkRat (237329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 40, 344, 35, 337, 370, 328], ⟨areaIndex (1, 5, 9), true, ((mkRat (145363) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [337, 348, 334], ⟨areaIndex (0, 1, 3), true, ((mkRat (147041) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [30, 372, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (423329) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [360, 348, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (699571) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [16, 366, 342], ⟨areaIndex (0, 7, 9), true, ((mkRat (156877) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [32, 23, 364], ⟨areaIndex (1, 2, 3), true, ((mkRat (361061) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 9), [30, 373, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (331363) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [40, 358, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (38227) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 374, 333, 13, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (179069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [359, 10, 36, 8, 369], ⟨areaIndex (3, 4, 6), true, ((mkRat (202903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [361, 10, 36, 13, 369], ⟨areaIndex (3, 6, 9), true, ((mkRat (172903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 28, 8, 371], ⟨areaIndex (1, 3, 4), true, ((mkRat (19731) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [337, 17, 379, 348, 350], ⟨areaIndex (0, 1, 5), true, ((mkRat (53951) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 365, 341, 348, 368], ⟨areaIndex (0, 2, 5), true, ((mkRat (214957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 377, 39, 13, 371], ⟨areaIndex (3, 7, 9), true, ((mkRat (3417) 20000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [378, 17, 31, 375, 22, 376, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (216747) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [348, 23, 36, 345, 10, 22, 55], ⟨areaIndex (0, 5, 6), true, ((mkRat (120289) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [354, 385, 14, 388, 11, 370, 49], ⟨areaIndex (1, 5, 7), true, ((mkRat (64367) 250000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [8, 30, 35, 375, 13, 27, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (217479) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [384, 386, 8, 22, 1, 31, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (17227) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [16, 35, 377, 359, 366, 354, 49], ⟨areaIndex (5, 7, 9), true, ((mkRat (15649) 125000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [380, 10, 17, 382, 351, 36, 362], ⟨areaIndex (3, 6, 8), true, ((mkRat (9913) 50000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [376, 39, 20, 354, 13, 38, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (34067) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 386, 385], ⟨areaIndex (0, 1, 2), true, ((mkRat (523761) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [388, 348, 385], ⟨areaIndex (0, 1, 3), true, ((mkRat (368941) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [390, 385, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (8848) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 10, 389], ⟨areaIndex (0, 3, 5), true, ((mkRat (306289) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [360, 399, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (700529) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [52, 399, 17], ⟨areaIndex (3, 5, 8), false, ((mkRat (280411) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 391, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (403479) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 366, 393], ⟨areaIndex (0, 7, 9), true, ((mkRat (31499) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [395, 381, 30], ⟨areaIndex (1, 3, 8), true, ((mkRat (110601) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 387, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (7137) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 395, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (71267) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 8, 5) true)) ⟨areaIndex (2, 3, 5), areaIndex (2, 5, 8), areaIndex (2, 3, 8), (mkRat (1023) 1000)⟩, [31, 367], ⟨areaIndex (2, 3, 8), true, ((mkRat (122651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [45, 388, 399, 385, 45], ⟨areaIndex (0, 1, 5), false, ((mkRat (119241) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [45, 388, 399, 385, 391, 28, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (5999) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [363, 29, 389, 385, 8, 384, 382], ⟨areaIndex (3, 4, 5), true, ((mkRat (32409) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [363, 29, 389, 385, 400, 404, 394], ⟨areaIndex (3, 5, 8), true, ((mkRat (303987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [363, 29, 389, 385, 13, 381, 383], ⟨areaIndex (3, 5, 9), true, ((mkRat (241281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 410, 365, 399, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (42579) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [369, 36, 389, 10, 45, 408], ⟨areaIndex (0, 1, 6), false, ((mkRat (89763) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [369, 36, 389, 10, 397, 388], ⟨areaIndex (1, 3, 6), true, ((mkRat (17669) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [52, 411, 17, 399, 8, 402], ⟨areaIndex (0, 4, 5), true, ((mkRat (52473) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 9, true⟩, [52, 411, 17, 399, 13, 20], ⟨areaIndex (0, 5, 9), true, ((mkRat (96891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [52, 411, 17, 399, 47, 407], ⟨areaIndex (2, 5, 8), false, ((mkRat (286121) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [52, 411, 17, 399, 49, 406], ⟨areaIndex (3, 4, 5), false, ((mkRat (93079) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [113, 412, 417, 399, 113], ⟨areaIndex (0, 3, 5), false, ((mkRat (250629) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [113, 412, 417, 399, 1, 384, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (20097) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 39, 403, 391, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (547187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [57, 39, 387, 35, 397, 1, 398], ⟨areaIndex (0, 1, 9), true, ((mkRat (119141) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 40, 395, 35, 388, 421, 379], ⟨areaIndex (1, 5, 9), true, ((mkRat (145589) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [388, 399, 385], ⟨areaIndex (0, 1, 3), true, ((mkRat (18471) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [30, 423, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (212141) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [411, 399, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (175819) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [16, 417, 393], ⟨areaIndex (0, 7, 9), true, ((mkRat (315083) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [32, 23, 415], ⟨areaIndex (1, 2, 3), true, ((mkRat (36269) 100000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 9), [30, 424, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (331589) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [40, 409, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (15299) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 425, 384, 13, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (179813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [410, 10, 36, 8, 420], ⟨areaIndex (3, 4, 6), true, ((mkRat (20359) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [412, 10, 36, 13, 420], ⟨areaIndex (3, 6, 9), true, ((mkRat (6941) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 28, 8, 422], ⟨areaIndex (1, 3, 4), true, ((mkRat (79121) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [388, 17, 430, 399, 401], ⟨areaIndex (0, 1, 5), true, ((mkRat (217037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 416, 392, 399, 419], ⟨areaIndex (0, 2, 5), true, ((mkRat (13533) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [410, 17, 431, 399, 401], ⟨areaIndex (0, 4, 5), true, ((mkRat (210103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 428, 39, 13, 422], ⟨areaIndex (3, 7, 9), true, ((mkRat (171503) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [429, 17, 31, 426, 22, 427, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (217509) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [399, 23, 36, 396, 10, 22, 55], ⟨areaIndex (0, 5, 6), true, ((mkRat (120911) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [405, 436, 14, 440, 11, 421, 49], ⟨areaIndex (1, 5, 7), true, ((mkRat (258673) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [8, 30, 35, 426, 13, 27, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (43517) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [435, 437, 8, 22, 1, 31, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (2763) 20000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [16, 35, 428, 410, 417, 405, 49], ⟨areaIndex (5, 7, 9), true, ((mkRat (63003) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [431, 10, 17, 433, 402, 36, 413], ⟨areaIndex (3, 6, 8), true, ((mkRat (7977) 40000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [427, 39, 20, 405, 13, 38, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (170789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 437, 436], ⟨areaIndex (0, 1, 2), true, ((mkRat (105313) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [440, 399, 436], ⟨areaIndex (0, 1, 3), true, ((mkRat (148167) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [442, 436, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (56871) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 10, 441], ⟨areaIndex (0, 3, 5), true, ((mkRat (306911) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [411, 451, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (351949) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [52, 451, 17], ⟨areaIndex (3, 5, 8), false, ((mkRat (2801) 5000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 443, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (80717) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 417, 445], ⟨areaIndex (0, 7, 9), true, ((mkRat (315897) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [447, 432, 30], ⟨areaIndex (1, 3, 8), true, ((mkRat (221801) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 439, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (357503) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 447, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (356789) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 8, 5) true)) ⟨areaIndex (2, 3, 5), areaIndex (2, 5, 8), areaIndex (2, 3, 8), (mkRat (1023) 1000)⟩, [31, 418], ⟨areaIndex (2, 3, 8), true, ((mkRat (61467) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [45, 440, 451, 436, 45], ⟨areaIndex (0, 1, 5), false, ((mkRat (23779) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [45, 440, 451, 436, 443, 28, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (60049) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [414, 29, 441, 436, 8, 435, 433], ⟨areaIndex (3, 4, 5), true, ((mkRat (259989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [414, 29, 441, 436, 452, 456, 446], ⟨areaIndex (3, 5, 8), true, ((mkRat (305871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [414, 29, 441, 436, 13, 432, 434], ⟨areaIndex (3, 5, 9), true, ((mkRat (241989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 462, 438, 451, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (424451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [420, 36, 441, 10, 45, 460], ⟨areaIndex (0, 1, 6), false, ((mkRat (71717) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [420, 36, 441, 10, 449, 440], ⟨areaIndex (1, 3, 6), true, ((mkRat (44451) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [52, 463, 17, 451, 8, 454], ⟨areaIndex (0, 4, 5), true, ((mkRat (52547) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 9, true⟩, [52, 463, 17, 451, 13, 20], ⟨areaIndex (0, 5, 9), true, ((mkRat (12119) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [52, 463, 17, 451, 47, 459], ⟨areaIndex (2, 5, 8), false, ((mkRat (571567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [52, 463, 17, 451, 49, 458], ⟨areaIndex (3, 4, 5), false, ((mkRat (58047) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [113, 464, 469, 451, 113], ⟨areaIndex (0, 3, 5), false, ((mkRat (500489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [113, 464, 469, 451, 1, 435, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (20107) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 39, 455, 443, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (13657) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [57, 39, 439, 35, 449, 1, 450], ⟨areaIndex (0, 1, 9), true, ((mkRat (119491) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 40, 447, 35, 440, 473, 430], ⟨areaIndex (1, 5, 9), true, ((mkRat (72877) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [440, 451, 436], ⟨areaIndex (0, 1, 3), true, ((mkRat (741457) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [30, 475, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (212491) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [463, 451, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (352891) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [16, 469, 445], ⟨areaIndex (0, 7, 9), true, ((mkRat (157979) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [32, 23, 467], ⟨areaIndex (1, 2, 3), true, ((mkRat (90951) 250000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 9), [30, 476, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (165877) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [40, 461, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (153049) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 477, 435, 13, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (36067) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [462, 10, 36, 8, 472], ⟨areaIndex (3, 4, 6), true, ((mkRat (204037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [464, 10, 36, 13, 472], ⟨areaIndex (3, 6, 9), true, ((mkRat (173923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 28, 8, 474], ⟨areaIndex (1, 3, 4), true, ((mkRat (31701) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [440, 17, 482, 451, 453], ⟨areaIndex (0, 1, 5), true, ((mkRat (217863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 468, 444, 451, 471], ⟨areaIndex (0, 2, 5), true, ((mkRat (217587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [462, 17, 483, 451, 453], ⟨areaIndex (0, 4, 5), true, ((mkRat (10543) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 480, 39, 13, 474], ⟨areaIndex (3, 7, 9), true, ((mkRat (171937) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [481, 17, 31, 478, 22, 479, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (218041) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [451, 23, 36, 448, 10, 22, 55], ⟨areaIndex (0, 5, 6), true, ((mkRat (1517) 12500))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [457, 488, 14, 492, 11, 473, 49], ⟨areaIndex (1, 5, 7), true, ((mkRat (519) 2000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [8, 30, 35, 478, 13, 27, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (217663) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [487, 489, 8, 22, 1, 31, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (69187) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [16, 35, 480, 462, 469, 457, 49], ⟨areaIndex (5, 7, 9), true, ((mkRat (126549) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [483, 10, 17, 485, 454, 36, 465], ⟨areaIndex (3, 6, 8), true, ((mkRat (100101) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [479, 39, 20, 457, 13, 38, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (21387) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 489, 488], ⟨areaIndex (0, 1, 2), true, ((mkRat (10569) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [492, 451, 488], ⟨areaIndex (0, 1, 3), true, ((mkRat (148563) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [494, 488, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (570363) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 10, 493], ⟨areaIndex (0, 3, 5), true, ((mkRat (1921) 6250))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [463, 503, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (706231) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [52, 503, 17], ⟨areaIndex (3, 5, 8), false, ((mkRat (559751) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 495, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (403663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 469, 497], ⟨areaIndex (0, 7, 9), true, ((mkRat (316501) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [499, 484, 30], ⟨areaIndex (1, 3, 8), true, ((mkRat (444431) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 491, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (357937) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 499, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (44637) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 8, 5) true)) ⟨areaIndex (2, 3, 5), areaIndex (2, 5, 8), areaIndex (2, 3, 8), (mkRat (1023) 1000)⟩, [31, 470], ⟨areaIndex (2, 3, 8), true, ((mkRat (61559) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [45, 492, 503, 488, 495, 28, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (120181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [466, 29, 493, 488, 8, 487, 485], ⟨areaIndex (3, 4, 5), true, ((mkRat (130229) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [466, 29, 493, 488, 504, 508, 498], ⟨areaIndex (3, 5, 8), true, ((mkRat (6143) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [466, 29, 493, 488, 13, 484, 486], ⟨areaIndex (3, 5, 9), true, ((mkRat (242449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [49, 513, 490, 503, 49], ⟨areaIndex (0, 4, 5), false, ((mkRat (423533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [49, 513, 490, 503, 45, 487], ⟨areaIndex (1, 3, 5), false, ((mkRat (107029) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [472, 36, 493, 10, 501, 492], ⟨areaIndex (1, 3, 6), true, ((mkRat (11159) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 9, true⟩, [52, 514, 17, 503, 13, 20], ⟨areaIndex (0, 5, 9), true, ((mkRat (19399) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [52, 514, 17, 503, 49, 510], ⟨areaIndex (3, 4, 5), false, ((mkRat (14489) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [113, 515, 519, 503, 113], ⟨areaIndex (0, 3, 5), false, ((mkRat (249993) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [113, 515, 519, 503, 1, 487, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (100569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 39, 507, 495, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (136419) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [57, 39, 491, 35, 501, 1, 502], ⟨areaIndex (0, 1, 9), true, ((mkRat (119727) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 40, 499, 35, 492, 522, 482], ⟨areaIndex (1, 5, 9), true, ((mkRat (14587) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [30, 524, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (212727) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [514, 503, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (70751) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [16, 519, 497], ⟨areaIndex (0, 7, 9), true, ((mkRat (4946) 15625))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [32, 23, 518], ⟨areaIndex (1, 2, 3), true, ((mkRat (5696) 15625))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 9), [30, 525, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (33187) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [40, 512, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (306181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [513, 10, 36, 8, 521], ⟨areaIndex (3, 4, 6), true, ((mkRat (204329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 28, 8, 523], ⟨areaIndex (1, 3, 4), true, ((mkRat (3967) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [492, 17, 530, 503, 505], ⟨areaIndex (0, 1, 5), true, ((mkRat (27307) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [31, 490, 496, 503, 520], ⟨areaIndex (0, 2, 5), true, ((mkRat (43723) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [513, 17, 531, 503, 505], ⟨areaIndex (0, 4, 5), true, ((mkRat (105699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 528, 39, 13, 523], ⟨areaIndex (3, 7, 9), true, ((mkRat (172227) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [529, 17, 31, 526, 22, 527, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (109201) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [503, 23, 36, 500, 10, 22, 55], ⟨areaIndex (0, 5, 6), true, ((mkRat (24333) 200000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [8, 30, 35, 526, 13, 27, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (43543) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [533, 535, 8, 22, 1, 31, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (8661) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [510, 535, 506, 31, 527, 541, 49], ⟨areaIndex (2, 5, 8), true, ((mkRat (291251) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [16, 35, 528, 513, 519, 509, 49], ⟨areaIndex (5, 7, 9), true, ((mkRat (126911) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [531, 10, 17, 532, 506, 36, 516], ⟨areaIndex (3, 6, 8), true, ((mkRat (40147) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [527, 39, 20, 509, 13, 38, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (171307) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 5 8), [31, 40, 542, 35, 511, 512, 505], ⟨areaIndex (2, 4, 9), true, ((mkRat (60589) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [533, 539, 8, 29, 1, 36, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (52947) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 8), [508, 539, 527, 29, 526, 36, 45], ⟨areaIndex (5, 6, 8), true, ((mkRat (159437) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 5), [529, 42, 31, 30, 22, 545, 517], ⟨areaIndex (2, 8, 9), true, ((mkRat (17701) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [538, 503, 534], ⟨areaIndex (0, 1, 3), true, ((mkRat (372109) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 534, 539], ⟨areaIndex (0, 1, 6), true, ((mkRat (433121) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [542, 535, 17], ⟨areaIndex (0, 2, 8), true, ((mkRat (301433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [532, 49, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (347011) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 10, 539], ⟨areaIndex (0, 3, 5), true, ((mkRat (61533) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [514, 554, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (141563) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [547, 536, 539], ⟨areaIndex (0, 4, 6), true, ((mkRat (438957) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 540, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (80743) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [17, 539, 548], ⟨areaIndex (0, 6, 8), true, ((mkRat (187051) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [546, 549, 40], ⟨areaIndex (2, 4, 8), true, ((mkRat (97797) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 537, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (358227) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 545, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (357307) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [39, 512, 543], ⟨areaIndex (4, 5, 7), true, ((mkRat (85023) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [521, 36, 539, 10, 14, 560, 562], ⟨areaIndex (4, 6, 7), true, ((mkRat (410333) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 552 (0, 2, 8) true, [((mkRat (-301433) 500000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 555 (0, 3, 8) true, [((mkRat (-141563) 200000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 550 (0, 1, 3) false, [((mkRat (-372109) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 557 (0, 4, 8) false, [((mkRat (-80743) 200000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 559 (2, 4, 8) false, [((mkRat (-97797) 250000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 560 (3, 4, 7) false, [((mkRat (-1358227) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 561 (3, 4, 8) false, [((mkRat (-1357307) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 31 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 531 (4, 5, 8) true, [((mkRat (-306181) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 551 (0, 1, 6) false, [((mkRat (-433121) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 537 (3, 7, 9) true, [((mkRat (-172227) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 545 (3, 8, 9) true, [((mkRat (-171307) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 36 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 554 (0, 3, 5) true, [((mkRat (-61533) 200000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 10 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 536 (0, 4, 5) false, [((mkRat (-105699) 500000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 17 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 556 (0, 4, 6) false, [((mkRat (-438957) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 553 (0, 4, 6) false, [((mkRat (347011) 500000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 562 (4, 5, 7) true, [((mkRat (-85023) 250000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 563 (4, 6, 7) true, [((mkRat (-410333) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 544 (3, 6, 8) false, [((mkRat (-40147) 200000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 14 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 35 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 13 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 558 (0, 6, 8) true, [((mkRat (-187051) 500000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.endpoint 37 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 38 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 27 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 40 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩],
    [⟨0, 1, true, ((mkRat (301433) 500000))⟩,
    ⟨1, 11, true, ((mkRat (93463) 125000))⟩,
    ⟨2, 0, true, ((mkRat (372109) 500000))⟩,
    ⟨3, 10, true, ((mkRat (473251) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (121047) 250000))⟩,
    ⟨5, 9, true, ((mkRat (243979) 500000))⟩,
    ⟨6, 10, true, ((mkRat (486943) 1000000))⟩,
    ⟨7, 4, false, ((mkRat (525307) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (306007) 500000))⟩,
    ⟨8, 10, true, ((mkRat (107571) 200000))⟩,
    ⟨9, 6, true, ((mkRat (433121) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (2443) 3125))⟩,
    ⟨11, 12, false, ((mkRat (364627) 500000))⟩,
    ⟨12, 7, false, ((mkRat (129223) 250000))⟩,
    ⟨13, 5, true, ((mkRat (328747) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (833) 6250))⟩,
    ⟨15, 4, true, ((mkRat (241971) 1000000))⟩,
    ⟨16, 4, true, ((mkRat (134909) 500000))⟩,
    ⟨17, 6, true, ((mkRat (56419) 125000))⟩,
    ⟨18, 6, false, ((mkRat (902031) 1000000))⟩,
    ⟨19, 5, false, ((mkRat (37629) 62500))⟩,
    ⟨20, 7, false, ((mkRat (125259) 250000))⟩,
    ⟨21, 6, false, ((mkRat (87223) 100000))⟩,
    ⟨1, 11, true, ((mkRat (151567) 200000))⟩,
    ⟨22, 8, true, ((mkRat (36969) 50000))⟩,
    ⟨7, 2, true, ((mkRat (59901) 500000))⟩,
    ⟨7, 4, false, ((mkRat (503717) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (549133) 1000000))⟩,
    ⟨23, 12, true, ((mkRat (320093) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (362299) 500000))⟩,
    ⟨12, 7, false, ((mkRat (465557) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (339989) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (2298) 15625))⟩,
    ⟨16, 4, true, ((mkRat (279699) 1000000))⟩,
    ⟨24, 13, true, ((mkRat (732347) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (226317) 500000))⟩,
    ⟨19, 5, false, ((mkRat (30039) 50000))⟩,
    ⟨21, 6, false, ((mkRat (171349) 200000))⟩,
    ⟨25, 6, true, ((mkRat (28429) 62500))⟩,
    ⟨26, 3, false, ((mkRat (15369) 40000))⟩,
    ⟨1, 11, true, ((mkRat (386801) 500000))⟩,
    ⟨27, 10, false, ((mkRat (878011) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (12869) 25000))⟩,
    ⟨28, 9, false, ((mkRat (881531) 1000000))⟩,
    ⟨29, 0, false, ((mkRat (39513) 40000))⟩,
    ⟨7, 2, true, ((mkRat (125043) 1000000))⟩,
    ⟨7, 4, false, ((mkRat (10049) 20000))⟩,
    ⟨8, 10, true, ((mkRat (278451) 500000))⟩,
    ⟨30, 13, false, ((mkRat (881531) 1000000))⟩,
    ⟨23, 12, true, ((mkRat (161049) 500000))⟩,
    ⟨11, 12, false, ((mkRat (719539) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (114841) 250000))⟩,
    ⟨13, 5, true, ((mkRat (342639) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (149877) 1000000))⟩,
    ⟨16, 4, true, ((mkRat (35477) 125000))⟩,
    ⟨24, 13, true, ((mkRat (183569) 250000))⟩,
    ⟨19, 5, false, ((mkRat (600113) 1000000))⟩,
    ⟨21, 6, false, ((mkRat (170269) 200000))⟩,
    ⟨25, 6, true, ((mkRat (14299) 31250))⟩,
    ⟨31, 1, false, ((mkRat (39513) 40000))⟩,
    ⟨26, 3, false, ((mkRat (380537) 1000000))⟩],
    [((mkRat (372109) 500000), (mkRat (39513) 40000)), ((mkRat (301433) 500000), (mkRat (39513) 40000)), ((mkRat (125043) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (380537) 1000000)), ((mkRat (35477) 125000), (mkRat (10049) 20000)), ((mkRat (342639) 1000000), (mkRat (600113) 1000000)), ((mkRat (14299) 31250), (mkRat (170269) 200000)), ((mkRat (149877) 1000000), (mkRat (114841) 250000)), ((mkRat (36969) 50000), 1), ((mkRat (12869) 25000), (mkRat (881531) 1000000)), ((mkRat (278451) 500000), (mkRat (878011) 1000000)), ((mkRat (386801) 500000), 1), ((mkRat (161049) 500000), (mkRat (719539) 1000000)), ((mkRat (183569) 250000), (mkRat (881531) 1000000))]⟩⟩

def bittt_node_rmpppmmppppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-100839868789) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-70690750383) 250000000000)),
    .box (0, 4, 9) false ((mkRat (13357162147) 1000000000000)),
    .box (0, 6, 8) true ((mkRat (12337781267) 250000000000)),
    .box (0, 6, 9) true ((mkRat (-1362721893) 250000000000)),
    .box (0, 7, 9) true ((mkRat (91386945329) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-2708576637) 40000000000)),
    .box (1, 3, 9) true ((mkRat (1178947564901) 18140000000000)),
    .box (1, 5, 7) true ((mkRat (21857043) 2500000000)),
    .box (1, 5, 8) true ((mkRat (-44296006027) 500000000000)),
    .box (1, 5, 9) true ((mkRat (1257217637) 500000000000)),
    .box (1, 6, 7) true ((mkRat (2401605649) 200000000000)),
    .box (1, 6, 8) true ((mkRat (-111923307887) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (45641442227) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-49232580303) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-100196849) 2000000000)),
    .box (2, 7, 9) true ((mkRat (16181813587) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-88927307) 20000000000)),
    .box (3, 5, 8) false ((mkRat (-44027669983291) 453500000000000)),
    .box (3, 5, 9) false ((mkRat (1892702399) 100000000000)),
    .box (3, 6, 8) false ((mkRat (51725428313) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-2989872053) 50000000000)),
    .box (4, 5, 9) true ((mkRat (70810729491) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (8612857443) 250000000000)),
    .box (5, 6, 7) true ((mkRat (41131537247) 500000000000)),
    .box (5, 6, 8) true ((mkRat (73341034127) 1000000000000)),
    .box (5, 7, 9) true ((mkRat (30750231141) 500000000000)),
    .box (6, 7, 9) true ((mkRat (39966402979) 1000000000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (110923348801) 500000000000)),
    .capacity ⟨(4, 6, 8), [9], 5, ((4, 5, 6), true)⟩ true ((mkRat (667355906353) 1000000000000)),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((5, 6, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (372109) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (13201310993) 62500000000))),
    (.floor (0, 1, 7) false, ((mkRat (13756497621) 25000000000))),
    (.floor (0, 1, 9) false, ((mkRat (59927782341) 250000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (301433) 500000))),
    (.floor (0, 2, 5) true, ((mkRat (103282701687) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (192026379287) 226750000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 5, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (1561277169) 1600000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (39513) 40000))),
    (.cap (0, 1, 8) false .box, ((mkRat (34692848643) 40000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (39513) 40000))),
    (.cap (0, 2, 9) true .box, ((mkRat (34831934403) 40000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (988371001) 1000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (70577974489) 125000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (39453835333) 50000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (465181651607) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (420627449893) 500000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (470584573) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (23803183) 25000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (403033007) 500000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (11517175499717) 18140000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (31976978437) 40000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (166306499630397) 453500000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (5890268971) 14171875000))),
    (.cap (2, 5, 8) false .box, ((mkRat (333191220427) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (85766827) 125000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (686850869527) 1000000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [21, 7, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (255393) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 4, 19], ⟨areaIndex (0, 1, 8), true, ((mkRat (425711) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [45, 28, 19], ⟨areaIndex (0, 1, 9), false, ((mkRat (340661) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [54, 39, 18], ⟨areaIndex (0, 4, 9), false, ((mkRat (18129) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 17, 9, 15, 51], ⟨areaIndex (0, 4, 5), true, ((mkRat (526) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 17, 9, 19, 51], ⟨areaIndex (0, 5, 9), true, ((mkRat (48631) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [20, 2, 21, 0, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (131321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 9⟩), [23, 1, 26, 0, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (114279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [70, 9, 69, 8, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (72429) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [32, 0, 70, 11, 48], ⟨areaIndex (1, 3, 7), true, ((mkRat (121169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 70, 13, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (150269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 69, 10, 49], ⟨areaIndex (1, 3, 6), true, ((mkRat (144211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 9⟩), [73, 9, 69, 13, 44], ⟨areaIndex (3, 5, 9), true, ((mkRat (134701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [71, 10, 34, 8, 49], ⟨areaIndex (3, 4, 6), true, ((mkRat (163347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [75, 10, 34, 13, 49], ⟨areaIndex (3, 6, 9), true, ((mkRat (8531) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 8, 66], ⟨areaIndex (1, 3, 4), true, ((mkRat (150669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [33, 14, 39, 8, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (208851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 8⟩), [36, 17, 37, 16, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (4411) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 18, 39, 13, 66], ⟨areaIndex (3, 7, 9), true, ((mkRat (155981) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [20, 17, 29, 64, 21, 12, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (211841) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [9, 22, 34, 63, 10, 21, 56], ⟨areaIndex (0, 5, 6), true, ((mkRat (129309) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 9), [16, 73, 18, 82, 68, 72, 44], ⟨areaIndex (5, 7, 9), true, ((mkRat (1223) 12500))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 79, 82, 13, 24, 48], ⟨areaIndex (1, 5, 9), true, ((mkRat (129939) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [8, 28, 33, 64, 13, 25, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (114389) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [78, 7, 8, 21, 1, 29, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (68751) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [33, 7, 86, 29, 13, 87, 48], ⟨areaIndex (2, 5, 9), true, ((mkRat (36113) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [12, 39, 19, 32, 13, 38, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (6513) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [74, 10, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (375307) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 10, 83], ⟨areaIndex (0, 3, 5), true, ((mkRat (315309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [51, 91, 17], ⟨areaIndex (3, 5, 8), false, ((mkRat (104411) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 86, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (207389) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [16, 17, 80], ⟨areaIndex (0, 7, 8), true, ((mkRat (11851) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 68, 84], ⟨areaIndex (0, 7, 9), true, ((mkRat (144051) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [89, 73, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (203047) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 8, 9)), [28, 85, 41], ⟨areaIndex (1, 5, 8), true, ((mkRat (315939) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 81, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (341981) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 89, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (13953) 40000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 8, 5) true)) ⟨areaIndex (2, 3, 5), areaIndex (2, 5, 8), areaIndex (2, 3, 8), (mkRat (1023) 1000)⟩, [29, 60], ⟨areaIndex (2, 3, 8), true, ((mkRat (97259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [44, 82, 91, 2, 1, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (86249) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [44, 82, 91, 2, 86, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (122117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [90, 27, 83, 2, 8, 78, 76], ⟨areaIndex (3, 4, 5), true, ((mkRat (120247) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [90, 27, 83, 2, 13, 73, 77], ⟨areaIndex (3, 5, 9), true, ((mkRat (103971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 5, 0, 3, true⟩, [47, 88, 68, 7, 5, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (562467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [48, 103, 67, 91, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (208163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 8, false⟩, [48, 103, 67, 91, 12, 99], ⟨areaIndex (3, 5, 8), true, ((mkRat (70037) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [105, 34, 83, 10, 0, 82], ⟨areaIndex (1, 3, 6), true, ((mkRat (158077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [51, 107, 17, 91, 0, 64], ⟨areaIndex (0, 1, 5), true, ((mkRat (21867) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 9, true⟩, [51, 107, 17, 91, 13, 19], ⟨areaIndex (0, 5, 9), true, ((mkRat (100891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 1, 3, false⟩, [51, 107, 17, 91, 44, 96], ⟨areaIndex (1, 3, 5), false, ((mkRat (416669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [51, 107, 17, 91, 46, 100], ⟨areaIndex (2, 5, 8), false, ((mkRat (8509) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [51, 107, 17, 91, 48, 99], ⟨areaIndex (3, 4, 5), false, ((mkRat (87277) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [52, 104, 110, 91, 1, 78, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (24979) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [52, 104, 110, 91, 94, 35, 42], ⟨areaIndex (5, 7, 8), true, ((mkRat (28649) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 39, 95, 86, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (285513) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [58, 34, 31, 30, 106, 91], ⟨areaIndex (0, 5, 6), true, ((mkRat (132753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [58, 34, 31, 30, 59, 92], ⟨areaIndex (3, 6, 8), false, ((mkRat (362673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [61, 39, 81, 33, 0, 1, 3], ⟨areaIndex (0, 1, 9), true, ((mkRat (48649) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [61, 39, 81, 33, 48, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (827393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [62, 40, 89, 33, 82, 114, 97], ⟨areaIndex (1, 5, 9), true, ((mkRat (451) 3125))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [82, 91, 109], ⟨areaIndex (0, 1, 3), true, ((mkRat (37291) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 119, 19], ⟨areaIndex (0, 1, 8), true, ((mkRat (85849) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 10, 117], ⟨areaIndex (0, 3, 5), true, ((mkRat (318753) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [51, 124, 17], ⟨areaIndex (3, 5, 8), false, ((mkRat (518611) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [120, 104, 110], ⟨areaIndex (0, 3, 5), false, ((mkRat (3241) 6250))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [16, 17, 115], ⟨areaIndex (0, 7, 8), true, ((mkRat (65849) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [16, 110, 84], ⟨areaIndex (0, 7, 9), true, ((mkRat (291731) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 22, 108], ⟨areaIndex (1, 2, 3), true, ((mkRat (344077) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 9), [28, 121, 41], ⟨areaIndex (1, 5, 8), true, ((mkRat (4129) 12500))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [40, 102, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (308117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 17, 124, 93, 51], ⟨areaIndex (0, 4, 5), true, ((mkRat (5669) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 17, 124, 19, 51], ⟨areaIndex (0, 5, 9), true, ((mkRat (20247) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 122, 78, 13, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (175971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 122, 82, 10, 126], ⟨areaIndex (1, 3, 6), true, ((mkRat (171749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [103, 10, 34, 8, 126], ⟨areaIndex (3, 4, 6), true, ((mkRat (195009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 8⟩), [99, 124, 103, 12, 48], ⟨areaIndex (3, 5, 8), true, ((mkRat (281363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [104, 10, 34, 13, 126], ⟨areaIndex (3, 6, 9), true, ((mkRat (40439) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 8, 116], ⟨areaIndex (1, 3, 4), true, ((mkRat (15307) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [82, 17, 130, 124, 125], ⟨areaIndex (0, 1, 5), true, ((mkRat (60253) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 132, 87, 124, 113], ⟨areaIndex (0, 2, 5), true, ((mkRat (122707) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [31, 124, 34, 141, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (143073) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 3 4 7 9), [98, 133, 39, 124, 33, 16, 101], ⟨areaIndex (3, 7, 9), true, ((mkRat (42269) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [129, 17, 29, 123, 21, 12, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (109483) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [98, 140, 14, 144, 11, 114, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (132673) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [8, 28, 33, 123, 13, 25, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (22919) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [139, 141, 8, 21, 1, 29, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (18003) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [99, 141, 93, 29, 12, 147, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (304827) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [16, 99, 127, 103, 17, 98, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (145113) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [16, 33, 128, 103, 133, 98, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (114763) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [131, 10, 17, 136, 93, 34, 118], ⟨areaIndex (0, 4, 5), true, ((mkRat (235377) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [131, 10, 17, 136, 93, 34, 101], ⟨areaIndex (3, 6, 8), true, ((mkRat (3959) 20000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [12, 39, 19, 98, 13, 38, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (168977) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [139, 142, 8, 27, 1, 34, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (55327) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [98, 142, 14, 34, 11, 154, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (146041) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 5), [129, 41, 29, 28, 21, 153, 111], ⟨areaIndex (2, 8, 9), true, ((mkRat (35357) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [144, 124, 140], ⟨areaIndex (0, 1, 3), true, ((mkRat (778731) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [135, 10, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (180769) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [145, 140, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (299679) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [148, 141, 17], ⟨areaIndex (0, 2, 8), true, ((mkRat (643241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 10, 142], ⟨areaIndex (0, 3, 5), true, ((mkRat (329073) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [137, 161, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (175859) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [51, 161, 17], ⟨areaIndex (3, 5, 8), false, ((mkRat (508291) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 146, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (41519) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [16, 17, 149], ⟨areaIndex (0, 7, 8), true, ((mkRat (331113) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 133, 150], ⟨areaIndex (0, 7, 9), true, ((mkRat (154499) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [153, 134, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (109487) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 143, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (88769) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 153, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (354977) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [39, 102, 150], ⟨areaIndex (4, 5, 7), true, ((mkRat (8247) 25000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 8, 5) true)) ⟨areaIndex (2, 3, 5), areaIndex (2, 5, 8), areaIndex (2, 3, 8), (mkRat (1023) 1000)⟩, [29, 112], ⟨areaIndex (2, 3, 8), true, ((mkRat (130479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [44, 144, 161, 140, 44], ⟨areaIndex (0, 1, 5), false, ((mkRat (219893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [44, 144, 161, 140, 146, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (30797) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [158, 27, 142, 140, 8, 139, 136], ⟨areaIndex (3, 4, 5), true, ((mkRat (128141) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [158, 27, 142, 140, 162, 167, 152], ⟨areaIndex (3, 5, 8), true, ((mkRat (310451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [158, 27, 142, 140, 13, 134, 138], ⟨areaIndex (3, 5, 9), true, ((mkRat (3641) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 174, 151, 161, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (496713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 174, 151, 161, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (403017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [48, 174, 151, 161, 44, 139], ⟨areaIndex (1, 3, 5), false, ((mkRat (372723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [48, 174, 151, 161, 45, 57, 25], ⟨areaIndex (1, 5, 8), false, ((mkRat (265709) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [48, 174, 151, 161, 165, 35, 38], ⟨areaIndex (5, 7, 8), true, ((mkRat (77371) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [177, 34, 142, 10, 44, 172], ⟨areaIndex (0, 1, 6), false, ((mkRat (87533) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [177, 34, 142, 10, 48, 178], ⟨areaIndex (0, 4, 6), false, ((mkRat (346861) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [177, 34, 142, 10, 8, 174], ⟨areaIndex (3, 4, 6), true, ((mkRat (103271) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [177, 34, 142, 10, 14, 168, 170], ⟨areaIndex (4, 6, 7), true, ((mkRat (405311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [177, 34, 142, 10, 146, 33, 173], ⟨areaIndex (4, 6, 9), true, ((mkRat (124151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [177, 34, 142, 10, 165, 35, 181], ⟨areaIndex (6, 7, 8), true, ((mkRat (74571) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 9, true⟩, [51, 175, 17, 161, 13, 19], ⟨areaIndex (0, 5, 9), true, ((mkRat (102267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [51, 175, 17, 161, 46, 171], ⟨areaIndex (2, 5, 8), false, ((mkRat (526641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [51, 175, 17, 161, 48, 169], ⟨areaIndex (3, 4, 5), false, ((mkRat (207213) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 4, 8, false⟩, [51, 175, 17, 161, 55, 62], ⟨areaIndex (4, 5, 8), false, ((mkRat (509041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [120, 176, 188, 161, 120], ⟨areaIndex (0, 3, 5), false, ((mkRat (246051) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [120, 176, 188, 161, 1, 139, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (12553) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [183, 154, 142, 151, 162, 169, 152], ⟨areaIndex (3, 5, 8), true, ((mkRat (77741) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 39, 166, 146, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (55013) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [58, 34, 31, 30, 141, 161], ⟨areaIndex (0, 5, 6), true, ((mkRat (14569) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [58, 34, 31, 30, 59, 163], ⟨areaIndex (3, 6, 8), false, ((mkRat (35589) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 8, 9, false⟩, [58, 34, 31, 30, 156, 153, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (26703) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [61, 39, 143, 33, 157, 1, 159], ⟨areaIndex (0, 1, 9), true, ((mkRat (127289) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [62, 40, 153, 33, 144, 193, 130], ⟨areaIndex (1, 5, 9), true, ((mkRat (73801) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [191, 41, 40, 173, 185, 155, 187], ⟨areaIndex (6, 7, 9), true, ((mkRat (194159) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [144, 161, 140], ⟨areaIndex (0, 1, 3), true, ((mkRat (789051) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 199, 19], ⟨areaIndex (0, 1, 8), true, ((mkRat (220289) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [48, 184, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (68883) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 10, 196], ⟨areaIndex (0, 3, 5), true, ((mkRat (33169) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [194, 205, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (367827) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [51, 205, 17], ⟨areaIndex (3, 5, 8), false, ((mkRat (252837) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [16, 188, 150], ⟨areaIndex (0, 7, 9), true, ((mkRat (31003) 100000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 9), [28, 200, 41], ⟨areaIndex (1, 5, 8), true, ((mkRat (166801) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [40, 173, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (77297) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 186, 201], ⟨areaIndex (4, 6, 7), true, ((mkRat (41131) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [40, 186, 198], ⟨areaIndex (4, 6, 8), true, ((mkRat (175333) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 202, 139, 13, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (7269) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [174, 10, 34, 8, 192], ⟨areaIndex (3, 4, 6), true, ((mkRat (104239) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [176, 10, 34, 13, 192], ⟨areaIndex (3, 6, 9), true, ((mkRat (175193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 8, 195], ⟨areaIndex (1, 3, 4), true, ((mkRat (39721) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [144, 17, 209, 205, 207], ⟨areaIndex (0, 1, 5), true, ((mkRat (64773) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 151, 147, 205, 190], ⟨areaIndex (0, 2, 5), true, ((mkRat (273731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [31, 205, 34, 218, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (30707) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [174, 17, 210, 205, 178], ⟨areaIndex (3, 5, 8), true, ((mkRat (156803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [174, 17, 210, 205, 207], ⟨areaIndex (0, 4, 5), true, ((mkRat (249941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 8, 9⟩), [176, 17, 205, 41, 207], ⟨areaIndex (0, 5, 9), true, ((mkRat (51929) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 8⟩), [29, 209, 220, 21, 179], ⟨areaIndex (2, 5, 8), true, ((mkRat (65593) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 8⟩), [29, 209, 220, 21, 189], ⟨areaIndex (1, 3, 5), true, ((mkRat (232113) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 3 4 7 9), [168, 222, 39, 205, 33, 16, 178], ⟨areaIndex (3, 7, 9), true, ((mkRat (2961) 15625))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [168, 217, 14, 224, 11, 193, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (284409) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 217, 146, 224, 13, 193, 48], ⟨areaIndex (1, 5, 9), true, ((mkRat (148717) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [8, 28, 33, 203, 13, 25, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (57627) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [216, 218, 8, 21, 1, 29, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (150023) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [223, 10, 17, 30, 160, 34, 197], ⟨areaIndex (0, 2, 5), true, ((mkRat (139047) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [210, 10, 17, 214, 164, 34, 178], ⟨areaIndex (3, 6, 8), true, ((mkRat (43053) 200000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 8), [205, 212, 17, 214, 206, 154, 204], ⟨areaIndex (3, 5, 8), true, ((mkRat (315177) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 5 7 9), [16, 186, 208, 154, 222, 211, 204], ⟨areaIndex (5, 7, 9), true, ((mkRat (6429) 50000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [206, 39, 19, 168, 13, 38, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (6973) 40000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [216, 219, 8, 27, 1, 34, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (113179) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 8), [167, 219, 206, 27, 203, 34, 44], ⟨areaIndex (5, 6, 8), true, ((mkRat (89403) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [224, 205, 217], ⟨areaIndex (0, 1, 3), true, ((mkRat (164579) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [226, 217, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (636501) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [223, 230, 17], ⟨areaIndex (0, 2, 8), true, ((mkRat (699059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 10, 219], ⟨areaIndex (0, 3, 5), true, ((mkRat (67907) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [232, 240, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (11683) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [51, 240, 17], ⟨areaIndex (3, 5, 8), false, ((mkRat (497829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 228, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (104127) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 222, 233], ⟨areaIndex (0, 7, 9), true, ((mkRat (162719) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 8)), [242, 224, 180], ⟨areaIndex (1, 3, 8), false, ((mkRat (398567) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [234, 213, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (8981) 20000))⟩⟩,
    ⟨.relation (.affine (1, 5, 8, 9)), [28, 227, 41], ⟨areaIndex (1, 5, 8), true, ((mkRat (334717) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 225, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (23469) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 234, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (14413) 40000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [39, 173, 233], ⟨areaIndex (4, 5, 7), true, ((mkRat (5387) 15625))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 8, 5) true)) ⟨areaIndex (2, 3, 5), areaIndex (2, 5, 8), areaIndex (2, 3, 8), (mkRat (1023) 1000)⟩, [29, 189], ⟨areaIndex (2, 3, 8), true, ((mkRat (13537) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [44, 224, 240, 217, 44], ⟨areaIndex (0, 1, 5), false, ((mkRat (416177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [44, 224, 240, 217, 228, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (12531) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [182, 27, 219, 217, 8, 216, 214], ⟨areaIndex (3, 4, 5), true, ((mkRat (268601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [182, 27, 219, 217, 241, 246, 231], ⟨areaIndex (3, 5, 8), true, ((mkRat (67447) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [182, 27, 219, 217, 13, 213, 215], ⟨areaIndex (3, 5, 9), true, ((mkRat (122763) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 254, 221, 240, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (46983) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 254, 221, 240, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (95059) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [48, 254, 221, 240, 44, 216], ⟨areaIndex (1, 3, 5), false, ((mkRat (172047) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [257, 34, 219, 10, 44, 252], ⟨areaIndex (0, 1, 6), false, ((mkRat (679137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [257, 34, 219, 10, 48, 258], ⟨areaIndex (0, 4, 6), false, ((mkRat (672353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [257, 34, 219, 10, 237, 224], ⟨areaIndex (1, 3, 6), true, ((mkRat (3263) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 9, false⟩, [257, 34, 219, 10, 13, 256], ⟨areaIndex (3, 6, 9), true, ((mkRat (185973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [257, 34, 219, 10, 14, 248, 250], ⟨areaIndex (4, 6, 7), true, ((mkRat (21197) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [257, 34, 219, 10, 228, 33, 253], ⟨areaIndex (4, 6, 9), true, ((mkRat (63307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [51, 255, 17, 240, 46, 251], ⟨areaIndex (2, 5, 8), false, ((mkRat (128761) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [51, 255, 17, 240, 48, 249], ⟨areaIndex (3, 4, 5), false, ((mkRat (49671) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [120, 256, 222, 240, 1, 216, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (10127) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [261, 235, 219, 221, 241, 249, 231], ⟨areaIndex (3, 5, 8), true, ((mkRat (169009) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 39, 244, 228, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (53369) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [58, 34, 31, 30, 230, 240], ⟨areaIndex (0, 5, 6), true, ((mkRat (156631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [58, 34, 31, 30, 59, 242], ⟨areaIndex (3, 6, 8), false, ((mkRat (175367) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [61, 39, 225, 33, 237, 1, 238], ⟨areaIndex (0, 1, 9), true, ((mkRat (132799) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [62, 40, 234, 33, 224, 268, 247], ⟨areaIndex (1, 5, 9), true, ((mkRat (30119) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [224, 240, 217], ⟨areaIndex (0, 1, 3), true, ((mkRat (41537) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 273, 19], ⟨areaIndex (0, 1, 8), true, ((mkRat (225799) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [254, 240, 221], ⟨areaIndex (0, 3, 4), true, ((mkRat (858077) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 10, 271], ⟨areaIndex (0, 3, 5), true, ((mkRat (342631) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [269, 278, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (773649) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [51, 278, 17], ⟨areaIndex (3, 5, 8), false, ((mkRat (494733) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 22, 262], ⟨areaIndex (1, 2, 3), true, ((mkRat (24677) 62500))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 9), [28, 274, 41], ⟨areaIndex (1, 5, 8), true, ((mkRat (67319) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [40, 253, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (31131) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 5⟩), [281, 268, 21, 216, 259], ⟨areaIndex (1, 2, 4), true, ((mkRat (31829) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [254, 10, 34, 277, 257], ⟨areaIndex (3, 4, 6), true, ((mkRat (223019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 277, 270], ⟨areaIndex (1, 3, 4), true, ((mkRat (165733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [224, 17, 282, 278, 280], ⟨areaIndex (0, 1, 5), true, ((mkRat (34593) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 221, 229, 278, 267], ⟨areaIndex (0, 2, 5), true, ((mkRat (152423) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [31, 278, 34, 288, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (821) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [254, 17, 283, 278, 258], ⟨areaIndex (3, 5, 8), true, ((mkRat (346217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [254, 17, 283, 278, 280], ⟨areaIndex (0, 4, 5), true, ((mkRat (266091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 8, 9⟩), [256, 17, 278, 41, 280], ⟨areaIndex (0, 5, 9), true, ((mkRat (110561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 4⟩), [29, 268, 254, 21, 259], ⟨areaIndex (2, 4, 5), true, ((mkRat (38677) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 8⟩), [29, 282, 290, 21, 259], ⟨areaIndex (2, 5, 8), true, ((mkRat (366493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 8⟩), [29, 282, 290, 21, 266], ⟨areaIndex (1, 3, 5), true, ((mkRat (244849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 6, 8⟩), [31, 282, 21, 236, 266], ⟨areaIndex (1, 5, 6), true, ((mkRat (11633) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 8⟩), [29, 283, 293, 290, 266], ⟨areaIndex (3, 4, 5), true, ((mkRat (272633) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 4 9), [286, 292, 33, 287, 26, 278, 258], ⟨areaIndex (1, 3, 9), true, ((mkRat (199679) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [277, 28, 33, 276, 13, 25, 245], ⟨areaIndex (0, 4, 9), true, ((mkRat (58441) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 1 4 9), [1, 256, 26, 278, 299, 295, 267], ⟨areaIndex (0, 1, 9), true, ((mkRat (70423) 250000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [294, 10, 17, 30, 239, 34, 272], ⟨areaIndex (0, 2, 5), true, ((mkRat (307199) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [283, 10, 17, 285, 243, 34, 258], ⟨areaIndex (3, 6, 8), true, ((mkRat (2907) 12500))⟩⟩,
    ⟨.relation (.six 4 6 0 5 7 9), [16, 265, 244, 235, 292, 264, 261], ⟨areaIndex (5, 7, 9), true, ((mkRat (142007) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [279, 39, 19, 248, 13, 38, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (180031) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 8), [275, 40, 279, 26, 276, 33, 245], ⟨areaIndex (0, 4, 9), true, ((mkRat (239867) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [286, 289, 277, 296, 1, 34, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (14643) 125000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 5), [281, 41, 29, 28, 21, 304, 259], ⟨areaIndex (2, 8, 9), true, ((mkRat (230777) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [295, 278, 287], ⟨areaIndex (0, 1, 3), true, ((mkRat (27007) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [297, 278, 291], ⟨areaIndex (0, 3, 4), true, ((mkRat (176271) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 10, 289], ⟨areaIndex (0, 3, 5), true, ((mkRat (1751) 5000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [290, 310, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (789417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [51, 310, 17], ⟨areaIndex (3, 5, 8), false, ((mkRat (121791) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [256, 310, 292], ⟨areaIndex (0, 3, 9), true, ((mkRat (706287) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [120, 310, 292], ⟨areaIndex (3, 5, 9), false, ((mkRat (45829) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 305, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (425867) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 292, 303], ⟨areaIndex (0, 7, 9), true, ((mkRat (10799) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [304, 298, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (47271) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 304, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (366031) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [295, 314], ⟨areaIndex (1, 5, 9), true, ((mkRat (157097) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 8, 5) true)) ⟨areaIndex (2, 3, 5), areaIndex (2, 5, 8), areaIndex (2, 3, 8), (mkRat (1023) 1000)⟩, [29, 266], ⟨areaIndex (2, 3, 8), true, ((mkRat (138533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [44, 295, 310, 287, 44], ⟨areaIndex (0, 1, 5), false, ((mkRat (49097) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [44, 295, 310, 287, 305, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (129403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [260, 296, 289, 287, 309, 286, 285], ⟨areaIndex (3, 4, 5), true, ((mkRat (14357) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [260, 296, 289, 287, 311, 317, 302], ⟨areaIndex (3, 5, 8), true, ((mkRat (36693) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [260, 296, 289, 287, 313, 298, 263], ⟨areaIndex (3, 5, 9), true, ((mkRat (130293) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 323, 291, 310, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (435141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [48, 323, 291, 310, 48], ⟨areaIndex (0, 4, 5), false, ((mkRat (43879) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [48, 323, 291, 310, 44, 286], ⟨areaIndex (1, 3, 5), false, ((mkRat (4893) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [48, 323, 291, 310, 48], ⟨areaIndex (3, 4, 5), false, ((mkRat (372081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [326, 34, 289, 10, 44, 321], ⟨areaIndex (0, 1, 6), false, ((mkRat (81191) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [326, 34, 289, 10, 48, 327], ⟨areaIndex (0, 4, 6), false, ((mkRat (640919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [326, 34, 289, 10, 308, 295], ⟨areaIndex (1, 3, 6), true, ((mkRat (47407) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [326, 34, 289, 10, 300, 298, 319], ⟨areaIndex (1, 6, 9), true, ((mkRat (99897) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [326, 34, 289, 10, 311, 324], ⟨areaIndex (3, 6, 8), true, ((mkRat (123569) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 5, true⟩, [326, 34, 289, 10, 291, 329], ⟨areaIndex (4, 5, 6), false, ((mkRat (78083) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 5, 8, false⟩, [326, 34, 289, 10, 17, 312], ⟨areaIndex (5, 6, 8), false, ((mkRat (259051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [51, 324, 17, 310, 46, 320], ⟨areaIndex (2, 5, 8), false, ((mkRat (125851) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [120, 325, 292, 310, 1, 286, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (102719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [331, 306, 289, 291, 311, 318, 334], ⟨areaIndex (3, 5, 8), true, ((mkRat (47089) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [54, 39, 316, 305, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (12839) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [58, 34, 31, 30, 301, 310], ⟨areaIndex (0, 5, 6), true, ((mkRat (166717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [58, 34, 31, 30, 284, 286, 338], ⟨areaIndex (1, 4, 6), true, ((mkRat (133009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [58, 34, 31, 30, 59, 312], ⟨areaIndex (3, 6, 8), false, ((mkRat (172739) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 8, 9, false⟩, [58, 34, 31, 30, 307, 304, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (150011) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [323, 310, 291], ⟨areaIndex (0, 3, 4), true, ((mkRat (903431) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 10, 341], ⟨areaIndex (0, 3, 5), true, ((mkRat (352717) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [339, 346, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (822429) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [51, 346, 17], ⟨areaIndex (3, 5, 8), false, ((mkRat (484647) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 22, 332], ⟨areaIndex (1, 2, 3), true, ((mkRat (84607) 200000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 9), [28, 319, 41], ⟨areaIndex (1, 5, 8), true, ((mkRat (343097) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [28, 333, 344], ⟨areaIndex (1, 6, 8), true, ((mkRat (88561) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [40, 322, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (315403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [339, 10, 34, 347, 326], ⟨areaIndex (3, 6, 8), true, ((mkRat (51257) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 345, 340], ⟨areaIndex (1, 3, 4), true, ((mkRat (90221) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 3⟩), [29, 287, 21, 346, 328], ⟨areaIndex (0, 2, 5), true, ((mkRat (21957) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [34, 287, 296, 346, 328], ⟨areaIndex (0, 5, 6), true, ((mkRat (187009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [323, 17, 352, 346, 327], ⟨areaIndex (3, 5, 8), true, ((mkRat (392989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [323, 17, 352, 346, 348], ⟨areaIndex (0, 4, 5), true, ((mkRat (71161) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [352, 356, 306, 17, 327], ⟨areaIndex (5, 6, 8), true, ((mkRat (199063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 4⟩), [29, 338, 323, 21, 328], ⟨areaIndex (2, 4, 5), true, ((mkRat (176791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 6, 8⟩), [31, 350, 21, 359, 337], ⟨areaIndex (1, 5, 6), true, ((mkRat (100159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 6, 8⟩), [357, 361, 34, 350, 336], ⟨areaIndex (1, 3, 5), true, ((mkRat (275117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 6, 8⟩), [357, 361, 34, 350, 328], ⟨areaIndex (5, 6, 8), true, ((mkRat (227587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 4, 6, 8⟩), [352, 361, 338, 363, 335], ⟨areaIndex (1, 5, 8), true, ((mkRat (21999) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 8⟩), [29, 352, 360, 357, 329], ⟨areaIndex (2, 5, 8), true, ((mkRat (211613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 6, 8⟩), [365, 34, 31, 357, 336], ⟨areaIndex (2, 3, 5), true, ((mkRat (293023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 4, 6, 8⟩), [360, 363, 31, 352, 335], ⟨areaIndex (2, 5, 8), true, ((mkRat (445473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 4, 6, 8⟩), [337, 335, 31, 352, 363], ⟨areaIndex (2, 4, 5), false, ((mkRat (108271) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 8⟩), [34, 351, 353, 361, 336], ⟨areaIndex (1, 3, 6), true, ((mkRat (258057) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [328, 46, 349, 17, 21, 347, 366], ⟨areaIndex (0, 1, 8), false, ((mkRat (660397) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [345, 361, 358, 369, 346, 342, 330], ⟨areaIndex (3, 4, 5), true, ((mkRat (324629) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 4 8), [370, 368, 25, 355, 315, 21, 367], ⟨areaIndex (0, 1, 4), false, ((mkRat (158767) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 4 8), [1, 367, 25, 355, 315, 21, 368], ⟨areaIndex (0, 1, 8), true, ((mkRat (525101) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 5 8), [364, 10, 17, 369, 373, 34, 343], ⟨areaIndex (0, 1, 5), true, ((mkRat (305571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [354, 48, 372], ⟨areaIndex (0, 1, 3), false, ((mkRat (966697) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [361, 374, 356], ⟨areaIndex (0, 1, 6), true, ((mkRat (592739) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [371, 48, 358], ⟨areaIndex (0, 3, 5), false, ((mkRat (379099) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 10, 356], ⟨areaIndex (0, 3, 5), true, ((mkRat (373009) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 377, 10], ⟨areaIndex (0, 5, 6), false, ((mkRat (193099) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 377, 356], ⟨areaIndex (0, 3, 6), false, ((mkRat (9909) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 6, false⟩, [375, 362, 378, 374, 376, 380], ⟨areaIndex (0, 5, 6), true, ((mkRat (196059) 1000000))⟩⟩]⟩, .interval 381 379⟩

def bittt_node_rmpppmmppppStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (485339) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (113349) 500000), (mkRat (595271) 1000000)), ((mkRat (311729) 1000000), (mkRat (311971) 500000)), ((mkRat (393183) 1000000), (mkRat (907) 1000)), ((mkRat (32391) 250000), (mkRat (521869) 1000000)), ((mkRat (369411) 500000), 1), ((mkRat (481969) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (788643) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmppppStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmpppmmppppStage0SignData1 : List SignStep := (bittt_node_rmpppmmppppStage0.signs.drop 0).take 8
def bittt_node_rmpppmmppppStage0Facts1 : List SFact := bittt_node_rmpppmmppppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppppStage0Facts0
theorem bittt_node_rmpppmmppppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts0 bittt_node_rmpppmmppppStage0SignData1 = some bittt_node_rmpppmmppppStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmppppStage0SignData2 : List SignStep := (bittt_node_rmpppmmppppStage0.signs.drop 8).take 8
def bittt_node_rmpppmmppppStage0Facts2 : List SFact := bittt_node_rmpppmmppppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppppStage0Facts1
theorem bittt_node_rmpppmmppppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts1 bittt_node_rmpppmmppppStage0SignData2 = some bittt_node_rmpppmmppppStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmppppStage0SignData3 : List SignStep := (bittt_node_rmpppmmppppStage0.signs.drop 16).take 8
def bittt_node_rmpppmmppppStage0Facts3 : List SFact := bittt_node_rmpppmmppppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppppStage0Facts2
theorem bittt_node_rmpppmmppppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts2 bittt_node_rmpppmmppppStage0SignData3 = some bittt_node_rmpppmmppppStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmppppStage0SignData4 : List SignStep := (bittt_node_rmpppmmppppStage0.signs.drop 24).take 8
def bittt_node_rmpppmmppppStage0Facts4 : List SFact := bittt_node_rmpppmmppppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppppStage0Facts3
theorem bittt_node_rmpppmmppppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts3 bittt_node_rmpppmmppppStage0SignData4 = some bittt_node_rmpppmmppppStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmppppStage0SignData5 : List SignStep := (bittt_node_rmpppmmppppStage0.signs.drop 32).take 8
def bittt_node_rmpppmmppppStage0Facts5 : List SFact := bittt_node_rmpppmmppppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppppStage0Facts4
theorem bittt_node_rmpppmmppppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts4 bittt_node_rmpppmmppppStage0SignData5 = some bittt_node_rmpppmmppppStage0Facts5 := by
  decide +kernel

def bittt_node_rmpppmmppppStage0SignData6 : List SignStep := (bittt_node_rmpppmmppppStage0.signs.drop 40).take 3
def bittt_node_rmpppmmppppStage0Facts6 : List SFact := bittt_node_rmpppmmppppStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppppStage0Facts5
theorem bittt_node_rmpppmmppppStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts5 bittt_node_rmpppmmppppStage0SignData6 = some bittt_node_rmpppmmppppStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts0 bittt_node_rmpppmmppppStage0.signs = some bittt_node_rmpppmmppppStage0Facts6 := by
  let chunks := bittt_node_rmpppmmppppStage0SignData1 ++ (bittt_node_rmpppmmppppStage0SignData2 ++ (bittt_node_rmpppmmppppStage0SignData3 ++ (bittt_node_rmpppmmppppStage0SignData4 ++ (bittt_node_rmpppmmppppStage0SignData5 ++ (bittt_node_rmpppmmppppStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts0 steps = some bittt_node_rmpppmmppppStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmppppStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmppppStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmppppStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmppppStage0Signs4_checked (replaySigns_compose bittt_node_rmpppmmppppStage0Signs5_checked (bittt_node_rmpppmmppppStage0Signs6_checked))))))

theorem bittt_node_rmpppmmppppStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmppppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmppppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmppppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmppppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Seeds7_checked :
    (listSlice bittt_node_rmpppmmppppStage0.area.seeds (56,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Seeds_checked : bittt_node_rmpppmmppppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmppppStage0Seeds0_checked, bittt_node_rmpppmmppppStage0Seeds1_checked, bittt_node_rmpppmmppppStage0Seeds2_checked, bittt_node_rmpppmmppppStage0Seeds3_checked, bittt_node_rmpppmmppppStage0Seeds4_checked, bittt_node_rmpppmmppppStage0Seeds5_checked, bittt_node_rmpppmmppppStage0Seeds6_checked, bittt_node_rmpppmmppppStage0Seeds7_checked]

def bittt_node_rmpppmmppppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (39332103) 250000000))⟩,
    ⟨17, true, ((mkRat (128185617) 250000000))⟩,
    ⟨19, true, ((mkRat (54371777) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (485339) 1000000))⟩,
    ⟨25, true, ((mkRat (151294241131) 1000000000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨28, false, (1)⟩,
    ⟨29, false, ((mkRat (882153) 1000000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (301429543) 500000000))⟩,
    ⟨37, false, ((mkRat (406724777) 500000000))⟩,
    ⟨38, false, ((mkRat (480055499) 500000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (955176883) 1000000000))⟩,
    ⟨123, false, ((mkRat (160986080161) 226750000000))⟩,
    ⟨138, false, ((mkRat (418087277) 500000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨12, true, ((mkRat (200811) 500000))⟩,
    ⟨18, true, ((mkRat (403487) 1000000))⟩,
    ⟨19, false, ((mkRat (348077) 500000))⟩,
    ⟨49, false, ((mkRat (583177) 1000000))⟩,
    ⟨15, true, ((mkRat (184473) 1000000))⟩,
    ⟨45, true, ((mkRat (40563) 250000))⟩,
    ⟨59, true, ((mkRat (11781) 125000))⟩,
    ⟨135, true, ((mkRat (116009) 1000000))⟩,
    ⟨134, true, ((mkRat (6571) 62500))⟩,
    ⟨345, true, ((mkRat (25311) 200000))⟩,
    ⟨137, true, ((mkRat (28113) 125000))⟩,
    ⟨139, true, ((mkRat (69353) 500000))⟩,
    ⟨136, true, ((mkRat (24991) 200000))⟩,
    ⟨359, true, ((mkRat (119209) 1000000))⟩,
    ⟨346, true, ((mkRat (29761) 200000))⟩,
    ⟨369, true, ((mkRat (125449) 1000000))⟩,
    ⟨134, true, ((mkRat (37119) 250000))⟩,
    ⟨49, true, ((mkRat (9953) 50000))⟩,
    ⟨139, true, ((mkRat (36339) 250000))⟩,
    ⟨379, true, ((mkRat (31033) 200000))⟩,
    ⟨135, true, ((mkRat (203061) 1000000))⟩,
    ⟨56, true, ((mkRat (101337) 1000000))⟩,
    ⟨578, true, ((mkRat (103517) 1000000))⟩,
    ⟨159, true, ((mkRat (7699) 62500))⟩,
    ⟨49, true, ((mkRat (26909) 125000))⟩,
    ⟨245, true, ((mkRat (126349) 1000000))⟩,
    ⟨259, true, ((mkRat (163229) 1000000))⟩,
    ⟨389, true, ((mkRat (81153) 500000))⟩,
    ⟨16, false, ((mkRat (156409) 200000))⟩,
    ⟨35, true, ((mkRat (287337) 1000000))⟩,
    ⟨358, false, ((mkRat (289887) 500000))⟩,
    ⟨48, true, ((mkRat (50159) 125000))⟩,
    ⟨78, true, ((mkRat (289517) 1000000))⟩,
    ⟨79, true, ((mkRat (35031) 125000))⟩,
    ⟨158, true, ((mkRat (4831) 15625))⟩,
    ⟨347, true, ((mkRat (68233) 200000))⟩,
    ⟨348, true, ((mkRat (174153) 500000))⟩,
    ⟨459, true, ((mkRat (29457) 250000))⟩,
    ⟨345, true, ((mkRat (230557) 1000000))⟩,
    ⟨359, true, ((mkRat (4891) 25000))⟩,
    ⟨35, false, ((mkRat (297051) 500000))⟩,
    ⟨25, true, ((mkRat (155893) 1000000))⟩,
    ⟨45, false, ((mkRat (473457) 1000000))⟩,
    ⟨358, true, ((mkRat (65589) 250000))⟩,
    ⟨578, true, ((mkRat (138703) 1000000))⟩,
    ⟨136, true, ((mkRat (17553) 125000))⟩,
    ⟨15, true, ((mkRat (23497) 125000))⟩,
    ⟨45, true, ((mkRat (201267) 1000000))⟩,
    ⟨59, true, ((mkRat (5941) 62500))⟩,
    ⟨258, false, ((mkRat (297427) 500000))⟩,
    ⟨345, false, ((mkRat (309) 625))⟩,
    ⟨145, true, ((mkRat (49591) 500000))⟩,
    ⟨49, false, ((mkRat (581929) 1000000))⟩,
    ⟨19, true, ((mkRat (361) 1600))⟩,
    ⟨39, false, ((mkRat (83943) 100000))⟩,
    ⟨159, true, ((mkRat (34991) 250000))⟩,
    ⟨12, true, ((mkRat (436869) 1000000))⟩,
    ⟨18, true, ((mkRat (3293) 8000))⟩,
    ⟨35, false, ((mkRat (274367) 500000))⟩,
    ⟨78, true, ((mkRat (324703) 1000000))⟩,
    ⟨79, true, ((mkRat (8783) 31250))⟩,
    ⟨123, true, ((mkRat (40803) 125000))⟩,
    ⟨158, true, ((mkRat (81491) 250000))⟩,
    ⟨458, true, ((mkRat (75957) 250000))⟩,
    ⟨139, true, ((mkRat (84523) 500000))⟩,
    ⟨136, true, ((mkRat (76017) 500000))⟩,
    ⟨346, true, ((mkRat (181109) 1000000))⟩,
    ⟨369, true, ((mkRat (150777) 1000000))⟩,
    ⟨134, true, ((mkRat (29759) 200000))⟩,
    ⟨15, true, ((mkRat (4853) 25000))⟩,
    ⟨25, true, ((mkRat (18701) 100000))⟩,
    ⟨379, true, ((mkRat (77913) 500000))⟩,
    ⟨135, true, ((mkRat (104871) 500000))⟩,
    ⟨56, true, ((mkRat (53523) 500000))⟩,
    ⟨157, true, ((mkRat (60387) 250000))⟩,
    ⟨49, true, ((mkRat (216177) 1000000))⟩,
    ⟨245, true, ((mkRat (2058) 15625))⟩,
    ⟨578, true, ((mkRat (28039) 200000))⟩,
    ⟨579, true, ((mkRat (106801) 1000000))⟩,
    ⟨368, true, ((mkRat (6963) 40000))⟩,
    ⟨389, true, ((mkRat (84179) 500000))⟩,
    ⟨12, true, ((mkRat (47413) 100000))⟩,
    ⟨16, false, ((mkRat (377483) 500000))⟩,
    ⟨17, true, ((mkRat (132167) 250000))⟩,
    ⟨35, true, ((mkRat (146523) 500000))⟩,
    ⟨358, false, ((mkRat (114813) 200000))⟩,
    ⟨48, true, ((mkRat (402177) 1000000))⟩,
    ⟨78, true, ((mkRat (65239) 200000))⟩,
    ⟨79, true, ((mkRat (294857) 1000000))⟩,
    ⟨138, true, ((mkRat (107601) 250000))⟩,
    ⟨347, true, ((mkRat (170913) 500000))⟩,
    ⟨348, true, ((mkRat (177179) 500000))⟩,
    ⟨238, true, ((mkRat (116767) 1000000))⟩,
    ⟨15, false, ((mkRat (124303) 250000))⟩,
    ⟨459, true, ((mkRat (23767) 200000))⟩,
    ⟨345, true, ((mkRat (24201) 100000))⟩,
    ⟨358, true, ((mkRat (137233) 500000))⟩,
    ⟨359, true, ((mkRat (220283) 1000000))⟩,
    ⟨35, false, ((mkRat (274037) 500000))⟩,
    ⟨45, false, ((mkRat (91259) 200000))⟩,
    ⟨16, false, ((mkRat (149) 200))⟩,
    ⟨136, true, ((mkRat (153351) 1000000))⟩,
    ⟨45, true, ((mkRat (20393) 100000))⟩,
    ⟨59, true, ((mkRat (95609) 1000000))⟩,
    ⟨258, false, ((mkRat (117321) 200000))⟩,
    ⟨345, false, ((mkRat (484587) 1000000))⟩,
    ⟨35, false, ((mkRat (261769) 500000))⟩,
    ⟨145, true, ((mkRat (49677) 500000))⟩,
    ⟨578, true, ((mkRat (77097) 500000))⟩,
    ⟨49, false, ((mkRat (14183) 25000))⟩,
    ⟨19, true, ((mkRat (113847) 500000))⟩,
    ⟨159, true, ((mkRat (7157) 50000))⟩,
    ⟨13, true, ((mkRat (174227) 250000))⟩,
    ⟨18, true, ((mkRat (206847) 500000))⟩,
    ⟨78, true, ((mkRat (170097) 500000))⟩,
    ⟨79, true, ((mkRat (29541) 100000))⟩,
    ⟨123, true, ((mkRat (339351) 1000000))⟩,
    ⟨158, true, ((mkRat (16457) 50000))⟩,
    ⟨458, true, ((mkRat (60967) 200000))⟩,
    ⟨139, true, ((mkRat (84771) 500000))⟩,
    ⟨346, true, ((mkRat (9593) 50000))⟩,
    ⟨369, true, ((mkRat (16241) 100000))⟩,
    ⟨134, true, ((mkRat (76313) 500000))⟩,
    ⟨15, true, ((mkRat (50499) 250000))⟩,
    ⟨25, true, ((mkRat (98531) 500000))⟩,
    ⟨379, true, ((mkRat (10137) 62500))⟩,
    ⟨135, true, ((mkRat (105761) 500000))⟩,
    ⟨56, true, ((mkRat (4507) 40000))⟩,
    ⟨157, true, ((mkRat (30711) 125000))⟩,
    ⟨49, true, ((mkRat (216407) 1000000))⟩,
    ⟨245, true, ((mkRat (133963) 1000000))⟩,
    ⟨368, true, ((mkRat (45801) 250000))⟩,
    ⟨389, true, ((mkRat (168423) 1000000))⟩,
    ⟨579, true, ((mkRat (57169) 500000))⟩,
    ⟨12, true, ((mkRat (246029) 500000))⟩,
    ⟨13, true, ((mkRat (176641) 250000))⟩,
    ⟨17, true, ((mkRat (135171) 250000))⟩,
    ⟨35, true, ((mkRat (11947) 40000))⟩,
    ⟨358, false, ((mkRat (142109) 250000))⟩,
    ⟨48, true, ((mkRat (402407) 1000000))⟩,
    ⟨79, true, ((mkRat (302947) 1000000))⟩,
    ⟨138, true, ((mkRat (86193) 200000))⟩,
    ⟨347, true, ((mkRat (10881) 31250))⟩,
    ⟨348, true, ((mkRat (354423) 1000000))⟩,
    ⟨238, true, ((mkRat (14877) 125000))⟩,
    ⟨15, false, ((mkRat (489803) 1000000))⟩,
    ⟨459, true, ((mkRat (119103) 1000000))⟩,
    ⟨345, true, ((mkRat (248827) 1000000))⟩,
    ⟨358, true, ((mkRat (284439) 1000000))⟩,
    ⟨359, true, ((mkRat (28731) 125000))⟩,
    ⟨45, false, ((mkRat (443849) 1000000))⟩,
    ⟨16, false, ((mkRat (731733) 1000000))⟩,
    ⟨136, true, ((mkRat (81543) 500000))⟩,
    ⟨45, true, ((mkRat (206359) 1000000))⟩,
    ⟨59, true, ((mkRat (48077) 500000))⟩,
    ⟨258, false, ((mkRat (23221) 40000))⟩,
    ⟨345, false, ((mkRat (476677) 1000000))⟩,
    ⟨35, false, ((mkRat (128357) 250000))⟩,
    ⟨145, true, ((mkRat (99829) 1000000))⟩,
    ⟨578, true, ((mkRat (32137) 200000))⟩,
    ⟨49, false, ((mkRat (55923) 100000))⟩,
    ⟨19, true, ((mkRat (28861) 125000))⟩,
    ⟨159, true, ((mkRat (18017) 125000))⟩,
    ⟨13, true, ((mkRat (712193) 1000000))⟩,
    ⟨18, true, ((mkRat (52111) 125000))⟩,
    ⟨78, true, ((mkRat (69337) 200000))⟩,
    ⟨79, true, ((mkRat (75873) 250000))⟩,
    ⟨123, true, ((mkRat (174543) 500000))⟩,
    ⟨158, true, ((mkRat (41267) 125000))⟩,
    ⟨458, true, ((mkRat (305103) 1000000))⟩,
    ⟨139, true, ((mkRat (86829) 500000))⟩,
    ⟨346, true, ((mkRat (196873) 1000000))⟩,
    ⟨369, true, ((mkRat (167341) 1000000))⟩,
    ⟨134, true, ((mkRat (77417) 500000))⟩,
    ⟨15, true, ((mkRat (20807) 100000))⟩,
    ⟨25, true, ((mkRat (2559) 12500))⟩,
    ⟨379, true, ((mkRat (165883) 1000000))⟩,
    ⟨135, true, ((mkRat (106659) 500000))⟩,
    ⟨56, true, ((mkRat (115761) 1000000))⟩,
    ⟨157, true, ((mkRat (250509) 1000000))⟩,
    ⟨49, true, ((mkRat (216763) 1000000))⟩,
    ⟨245, true, ((mkRat (135583) 1000000))⟩,
    ⟨368, true, ((mkRat (23687) 125000))⟩,
    ⟨389, true, ((mkRat (84521) 500000))⟩,
    ⟨579, true, ((mkRat (59667) 500000))⟩,
    ⟨12, true, ((mkRat (50579) 100000))⟩,
    ⟨13, true, ((mkRat (720063) 1000000))⟩,
    ⟨17, true, ((mkRat (551579) 1000000))⟩,
    ⟨35, true, ((mkRat (301761) 1000000))⟩,
    ⟨358, false, ((mkRat (11307) 20000))⟩,
    ⟨48, true, ((mkRat (402763) 1000000))⟩,
    ⟨79, true, ((mkRat (38561) 125000))⟩,
    ⟨138, true, ((mkRat (4357) 10000))⟩,
    ⟨347, true, ((mkRat (351883) 1000000))⟩,
    ⟨348, true, ((mkRat (177521) 500000))⟩,
    ⟨238, true, ((mkRat (4827) 40000))⟩,
    ⟨15, false, ((mkRat (484921) 1000000))⟩,
    ⟨459, true, ((mkRat (597) 5000))⟩,
    ⟨345, true, ((mkRat (126811) 500000))⟩,
    ⟨358, true, ((mkRat (58513) 200000))⟩,
    ⟨359, true, ((mkRat (58819) 250000))⟩,
    ⟨45, false, ((mkRat (6812) 15625))⟩,
    ⟨16, false, ((mkRat (362783) 500000))⟩,
    ⟨136, true, ((mkRat (42267) 250000))⟩,
    ⟨45, true, ((mkRat (41553) 200000))⟩,
    ⟨59, true, ((mkRat (96453) 1000000))⟩,
    ⟨258, false, ((mkRat (11543) 20000))⟩,
    ⟨345, false, ((mkRat (472157) 1000000))⟩,
    ⟨35, false, ((mkRat (507701) 1000000))⟩,
    ⟨145, true, ((mkRat (12513) 125000))⟩,
    ⟨578, true, ((mkRat (164103) 1000000))⟩,
    ⟨49, false, ((mkRat (553689) 1000000))⟩,
    ⟨19, true, ((mkRat (234057) 1000000))⟩,
    ⟨159, true, ((mkRat (72351) 500000))⟩,
    ⟨13, true, ((mkRat (723149) 1000000))⟩,
    ⟨18, true, ((mkRat (420057) 1000000))⟩,
    ⟨78, true, ((mkRat (350103) 1000000))⟩,
    ⟨79, true, ((mkRat (308787) 1000000))⟩,
    ⟨123, true, ((mkRat (88767) 250000))⟩,
    ⟨158, true, ((mkRat (165351) 500000))⟩,
    ⟨458, true, ((mkRat (1527) 5000))⟩,
    ⟨139, true, ((mkRat (176231) 1000000))⟩,
    ⟨346, true, ((mkRat (49993) 250000))⟩,
    ⟨369, true, ((mkRat (170223) 1000000))⟩,
    ⟨134, true, ((mkRat (4887) 31250))⟩,
    ⟨15, true, ((mkRat (105803) 500000))⟩,
    ⟨25, true, ((mkRat (104711) 500000))⟩,
    ⟨379, true, ((mkRat (10527) 62500))⟩,
    ⟨135, true, ((mkRat (214759) 1000000))⟩,
    ⟨56, true, ((mkRat (29491) 250000))⟩,
    ⟨157, true, ((mkRat (2029) 8000))⟩,
    ⟨49, true, ((mkRat (43423) 200000))⟩,
    ⟨245, true, ((mkRat (34159) 250000))⟩,
    ⟨368, true, ((mkRat (193721) 1000000))⟩,
    ⟨389, true, ((mkRat (84701) 500000))⟩,
    ⟨579, true, ((mkRat (1527) 12500))⟩,
    ⟨12, true, ((mkRat (128507) 250000))⟩,
    ⟨13, true, ((mkRat (364063) 500000))⟩,
    ⟨17, true, ((mkRat (558231) 1000000))⟩,
    ⟨35, true, ((mkRat (75991) 250000))⟩,
    ⟨358, false, ((mkRat (563147) 1000000))⟩,
    ⟨48, true, ((mkRat (80623) 200000))⟩,
    ⟨79, true, ((mkRat (311613) 1000000))⟩,
    ⟨138, true, ((mkRat (438633) 1000000))⟩,
    ⟨347, true, ((mkRat (5538) 15625))⟩,
    ⟨348, true, ((mkRat (177701) 500000))⟩,
    ⟨238, true, ((mkRat (24319) 200000))⟩,
    ⟨15, false, ((mkRat (481277) 1000000))⟩,
    ⟨459, true, ((mkRat (59827) 500000))⟩,
    ⟨345, true, ((mkRat (25647) 100000))⟩,
    ⟨358, true, ((mkRat (148831) 500000))⟩,
    ⟨359, true, ((mkRat (47667) 200000))⟩,
    ⟨45, false, ((mkRat (430917) 1000000))⟩,
    ⟨16, false, ((mkRat (721803) 1000000))⟩,
    ⟨136, true, ((mkRat (43179) 250000))⟩,
    ⟨45, true, ((mkRat (261) 1250))⟩,
    ⟨59, true, ((mkRat (48333) 500000))⟩,
    ⟨258, false, ((mkRat (287383) 500000))⟩,
    ⟨345, false, ((mkRat (468953) 1000000))⟩,
    ⟨35, false, ((mkRat (504429) 1000000))⟩,
    ⟨145, true, ((mkRat (100299) 1000000))⟩,
    ⟨49, false, ((mkRat (137641) 250000))⟩,
    ⟨19, true, ((mkRat (235969) 1000000))⟩,
    ⟨159, true, ((mkRat (145107) 1000000))⟩,
    ⟨13, true, ((mkRat (730329) 1000000))⟩,
    ⟨18, true, ((mkRat (421969) 1000000))⟩,
    ⟨38, true, ((mkRat (347313) 500000))⟩,
    ⟨79, true, ((mkRat (155913) 500000))⟩,
    ⟨123, true, ((mkRat (89679) 250000))⟩,
    ⟨158, true, ((mkRat (331107) 1000000))⟩,
    ⟨458, true, ((mkRat (152827) 500000))⟩,
    ⟨139, true, ((mkRat (17799) 100000))⟩,
    ⟨346, true, ((mkRat (100897) 500000))⟩,
    ⟨369, true, ((mkRat (171891) 1000000))⟩,
    ⟨134, true, ((mkRat (19659) 125000))⟩,
    ⟨15, true, ((mkRat (26773) 125000))⟩,
    ⟨25, true, ((mkRat (53197) 250000))⟩,
    ⟨379, true, ((mkRat (169901) 1000000))⟩,
    ⟨135, true, ((mkRat (21569) 100000))⟩,
    ⟨56, true, ((mkRat (119331) 1000000))⟩,
    ⟨157, true, ((mkRat (127899) 500000))⟩,
    ⟨49, true, ((mkRat (13583) 62500))⟩,
    ⟨245, true, ((mkRat (137351) 1000000))⟩,
    ⟨579, true, ((mkRat (30989) 250000))⟩,
    ⟨368, true, ((mkRat (49129) 250000))⟩,
    ⟨389, true, ((mkRat (169711) 1000000))⟩,
    ⟨12, true, ((mkRat (129993) 250000))⟩,
    ⟨13, true, ((mkRat (366919) 500000))⟩,
    ⟨17, true, ((mkRat (281491) 500000))⟩,
    ⟨35, true, ((mkRat (305331) 1000000))⟩,
    ⟨38, true, ((mkRat (695993) 1000000))⟩,
    ⟨358, false, ((mkRat (28089) 50000))⟩,
    ⟨48, true, ((mkRat (6302) 15625))⟩,
    ⟨79, true, ((mkRat (156811) 500000))⟩,
    ⟨138, true, ((mkRat (440701) 1000000))⟩,
    ⟨347, true, ((mkRat (355901) 1000000))⟩,
    ⟨348, true, ((mkRat (355711) 1000000))⟩,
    ⟨238, true, ((mkRat (24449) 200000))⟩,
    ⟨15, false, ((mkRat (478979) 1000000))⟩,
    ⟨459, true, ((mkRat (14977) 125000))⟩,
    ⟨345, true, ((mkRat (129099) 500000))⟩,
    ⟨358, true, ((mkRat (7531) 25000))⟩,
    ⟨359, true, ((mkRat (240169) 1000000))⟩,
    ⟨45, false, ((mkRat (213911) 500000))⟩,
    ⟨16, false, ((mkRat (28783) 40000))⟩,
    ⟨136, true, ((mkRat (175061) 1000000))⟩,
    ⟨45, true, ((mkRat (104721) 500000))⟩,
    ⟨59, true, ((mkRat (48399) 500000))⟩,
    ⟨258, false, ((mkRat (573279) 1000000))⟩,
    ⟨345, false, ((mkRat (233469) 500000))⟩,
    ⟨35, false, ((mkRat (502463) 1000000))⟩,
    ⟨145, true, ((mkRat (100411) 1000000))⟩,
    ⟨49, false, ((mkRat (109711) 200000))⟩,
    ⟨19, true, ((mkRat (237329) 1000000))⟩,
    ⟨159, true, ((mkRat (145363) 1000000))⟩,
    ⟨13, true, ((mkRat (147041) 200000))⟩,
    ⟨18, true, ((mkRat (423329) 1000000))⟩,
    ⟨38, true, ((mkRat (699571) 1000000))⟩,
    ⟨79, true, ((mkRat (156877) 500000))⟩,
    ⟨123, true, ((mkRat (361061) 1000000))⟩,
    ⟨158, true, ((mkRat (331363) 1000000))⟩,
    ⟨458, true, ((mkRat (38227) 125000))⟩,
    ⟨139, true, ((mkRat (179069) 1000000))⟩,
    ⟨346, true, ((mkRat (202903) 1000000))⟩,
    ⟨369, true, ((mkRat (172903) 1000000))⟩,
    ⟨134, true, ((mkRat (19731) 125000))⟩,
    ⟨15, true, ((mkRat (53951) 250000))⟩,
    ⟨25, true, ((mkRat (214957) 1000000))⟩,
    ⟨379, true, ((mkRat (3417) 20000))⟩,
    ⟨135, true, ((mkRat (216747) 1000000))⟩,
    ⟨56, true, ((mkRat (120289) 1000000))⟩,
    ⟨157, true, ((mkRat (64367) 250000))⟩,
    ⟨49, true, ((mkRat (217479) 1000000))⟩,
    ⟨245, true, ((mkRat (17227) 125000))⟩,
    ⟨579, true, ((mkRat (15649) 125000))⟩,
    ⟨368, true, ((mkRat (9913) 50000))⟩,
    ⟨389, true, ((mkRat (34067) 200000))⟩,
    ⟨12, true, ((mkRat (523761) 1000000))⟩,
    ⟨13, true, ((mkRat (368941) 500000))⟩,
    ⟨17, true, ((mkRat (8848) 15625))⟩,
    ⟨35, true, ((mkRat (306289) 1000000))⟩,
    ⟨38, true, ((mkRat (700529) 1000000))⟩,
    ⟨358, false, ((mkRat (280411) 500000))⟩,
    ⟨48, true, ((mkRat (403479) 1000000))⟩,
    ⟨79, true, ((mkRat (31499) 100000))⟩,
    ⟨138, true, ((mkRat (110601) 250000))⟩,
    ⟨347, true, ((mkRat (7137) 20000))⟩,
    ⟨348, true, ((mkRat (71267) 200000))⟩,
    ⟨238, true, ((mkRat (122651) 1000000))⟩,
    ⟨15, false, ((mkRat (119241) 250000))⟩,
    ⟨459, true, ((mkRat (5999) 50000))⟩,
    ⟨345, true, ((mkRat (32409) 125000))⟩,
    ⟨358, true, ((mkRat (303987) 1000000))⟩,
    ⟨359, true, ((mkRat (241281) 1000000))⟩,
    ⟨45, false, ((mkRat (42579) 100000))⟩,
    ⟨16, false, ((mkRat (89763) 125000))⟩,
    ⟨136, true, ((mkRat (17669) 100000))⟩,
    ⟨45, true, ((mkRat (52473) 250000))⟩,
    ⟨59, true, ((mkRat (96891) 1000000))⟩,
    ⟨258, false, ((mkRat (286121) 500000))⟩,
    ⟨345, false, ((mkRat (93079) 200000))⟩,
    ⟨35, false, ((mkRat (250629) 500000))⟩,
    ⟨145, true, ((mkRat (20097) 200000))⟩,
    ⟨49, false, ((mkRat (547187) 1000000))⟩,
    ⟨19, true, ((mkRat (119141) 500000))⟩,
    ⟨159, true, ((mkRat (145589) 1000000))⟩,
    ⟨13, true, ((mkRat (18471) 25000))⟩,
    ⟨18, true, ((mkRat (212141) 500000))⟩,
    ⟨38, true, ((mkRat (175819) 250000))⟩,
    ⟨79, true, ((mkRat (315083) 1000000))⟩,
    ⟨123, true, ((mkRat (36269) 100000))⟩,
    ⟨158, true, ((mkRat (331589) 1000000))⟩,
    ⟨458, true, ((mkRat (15299) 50000))⟩,
    ⟨139, true, ((mkRat (179813) 1000000))⟩,
    ⟨346, true, ((mkRat (20359) 100000))⟩,
    ⟨369, true, ((mkRat (6941) 40000))⟩,
    ⟨134, true, ((mkRat (79121) 500000))⟩,
    ⟨15, true, ((mkRat (217037) 1000000))⟩,
    ⟨25, true, ((mkRat (13533) 62500))⟩,
    ⟨45, true, ((mkRat (210103) 1000000))⟩,
    ⟨379, true, ((mkRat (171503) 1000000))⟩,
    ⟨135, true, ((mkRat (217509) 1000000))⟩,
    ⟨56, true, ((mkRat (120911) 1000000))⟩,
    ⟨157, true, ((mkRat (258673) 1000000))⟩,
    ⟨49, true, ((mkRat (43517) 200000))⟩,
    ⟨245, true, ((mkRat (2763) 20000))⟩,
    ⟨579, true, ((mkRat (63003) 500000))⟩,
    ⟨368, true, ((mkRat (7977) 40000))⟩,
    ⟨389, true, ((mkRat (170789) 1000000))⟩,
    ⟨12, true, ((mkRat (105313) 200000))⟩,
    ⟨13, true, ((mkRat (148167) 200000))⟩,
    ⟨17, true, ((mkRat (56871) 100000))⟩,
    ⟨35, true, ((mkRat (306911) 1000000))⟩,
    ⟨38, true, ((mkRat (351949) 500000))⟩,
    ⟨358, false, ((mkRat (2801) 5000))⟩,
    ⟨48, true, ((mkRat (80717) 200000))⟩,
    ⟨79, true, ((mkRat (315897) 1000000))⟩,
    ⟨138, true, ((mkRat (221801) 500000))⟩,
    ⟨347, true, ((mkRat (357503) 1000000))⟩,
    ⟨348, true, ((mkRat (356789) 1000000))⟩,
    ⟨238, true, ((mkRat (61467) 500000))⟩,
    ⟨15, false, ((mkRat (23779) 50000))⟩,
    ⟨459, true, ((mkRat (60049) 500000))⟩,
    ⟨345, true, ((mkRat (259989) 1000000))⟩,
    ⟨358, true, ((mkRat (305871) 1000000))⟩,
    ⟨359, true, ((mkRat (241989) 1000000))⟩,
    ⟨45, false, ((mkRat (424451) 1000000))⟩,
    ⟨16, false, ((mkRat (71717) 100000))⟩,
    ⟨136, true, ((mkRat (44451) 250000))⟩,
    ⟨45, true, ((mkRat (52547) 250000))⟩,
    ⟨59, true, ((mkRat (12119) 125000))⟩,
    ⟨258, false, ((mkRat (571567) 1000000))⟩,
    ⟨345, false, ((mkRat (58047) 125000))⟩,
    ⟨35, false, ((mkRat (500489) 1000000))⟩,
    ⟨145, true, ((mkRat (20107) 200000))⟩,
    ⟨49, false, ((mkRat (13657) 25000))⟩,
    ⟨19, true, ((mkRat (119491) 500000))⟩,
    ⟨159, true, ((mkRat (72877) 500000))⟩,
    ⟨13, true, ((mkRat (741457) 1000000))⟩,
    ⟨18, true, ((mkRat (212491) 500000))⟩,
    ⟨38, true, ((mkRat (352891) 500000))⟩,
    ⟨79, true, ((mkRat (157979) 500000))⟩,
    ⟨123, true, ((mkRat (90951) 250000))⟩,
    ⟨158, true, ((mkRat (165877) 500000))⟩,
    ⟨458, true, ((mkRat (153049) 500000))⟩,
    ⟨139, true, ((mkRat (36067) 200000))⟩,
    ⟨346, true, ((mkRat (204037) 1000000))⟩,
    ⟨369, true, ((mkRat (173923) 1000000))⟩,
    ⟨134, true, ((mkRat (31701) 200000))⟩,
    ⟨15, true, ((mkRat (217863) 1000000))⟩,
    ⟨25, true, ((mkRat (217587) 1000000))⟩,
    ⟨45, true, ((mkRat (10543) 50000))⟩,
    ⟨379, true, ((mkRat (171937) 1000000))⟩,
    ⟨135, true, ((mkRat (218041) 1000000))⟩,
    ⟨56, true, ((mkRat (1517) 12500))⟩,
    ⟨157, true, ((mkRat (519) 2000))⟩,
    ⟨49, true, ((mkRat (217663) 1000000))⟩,
    ⟨245, true, ((mkRat (69187) 500000))⟩,
    ⟨579, true, ((mkRat (126549) 1000000))⟩,
    ⟨368, true, ((mkRat (100101) 500000))⟩,
    ⟨389, true, ((mkRat (21387) 125000))⟩,
    ⟨12, true, ((mkRat (10569) 20000))⟩,
    ⟨13, true, ((mkRat (148563) 200000))⟩,
    ⟨17, true, ((mkRat (570363) 1000000))⟩,
    ⟨35, true, ((mkRat (1921) 6250))⟩,
    ⟨38, true, ((mkRat (706231) 1000000))⟩,
    ⟨358, false, ((mkRat (559751) 1000000))⟩,
    ⟨48, true, ((mkRat (403663) 1000000))⟩,
    ⟨79, true, ((mkRat (316501) 1000000))⟩,
    ⟨138, true, ((mkRat (444431) 1000000))⟩,
    ⟨347, true, ((mkRat (357937) 1000000))⟩,
    ⟨348, true, ((mkRat (44637) 125000))⟩,
    ⟨238, true, ((mkRat (61559) 500000))⟩,
    ⟨459, true, ((mkRat (120181) 1000000))⟩,
    ⟨345, true, ((mkRat (130229) 500000))⟩,
    ⟨358, true, ((mkRat (6143) 20000))⟩,
    ⟨359, true, ((mkRat (242449) 1000000))⟩,
    ⟨45, false, ((mkRat (423533) 1000000))⟩,
    ⟨135, false, ((mkRat (107029) 250000))⟩,
    ⟨136, true, ((mkRat (11159) 62500))⟩,
    ⟨59, true, ((mkRat (19399) 200000))⟩,
    ⟨345, false, ((mkRat (14489) 31250))⟩,
    ⟨35, false, ((mkRat (249993) 500000))⟩,
    ⟨145, true, ((mkRat (100569) 1000000))⟩,
    ⟨49, false, ((mkRat (136419) 250000))⟩,
    ⟨19, true, ((mkRat (119727) 500000))⟩,
    ⟨159, true, ((mkRat (14587) 100000))⟩,
    ⟨18, true, ((mkRat (212727) 500000))⟩,
    ⟨38, true, ((mkRat (70751) 100000))⟩,
    ⟨79, true, ((mkRat (4946) 15625))⟩,
    ⟨123, true, ((mkRat (5696) 15625))⟩,
    ⟨158, true, ((mkRat (33187) 100000))⟩,
    ⟨458, true, ((mkRat (306181) 1000000))⟩,
    ⟨346, true, ((mkRat (204329) 1000000))⟩,
    ⟨134, true, ((mkRat (3967) 25000))⟩,
    ⟨15, true, ((mkRat (27307) 125000))⟩,
    ⟨25, true, ((mkRat (43723) 200000))⟩,
    ⟨45, true, ((mkRat (105699) 500000))⟩,
    ⟨379, true, ((mkRat (172227) 1000000))⟩,
    ⟨135, true, ((mkRat (109201) 500000))⟩,
    ⟨56, true, ((mkRat (24333) 200000))⟩,
    ⟨49, true, ((mkRat (43543) 200000))⟩,
    ⟨245, true, ((mkRat (8661) 62500))⟩,
    ⟨258, true, ((mkRat (291251) 1000000))⟩,
    ⟨579, true, ((mkRat (126911) 1000000))⟩,
    ⟨368, true, ((mkRat (40147) 200000))⟩,
    ⟨389, true, ((mkRat (171307) 1000000))⟩,
    ⟨249, true, ((mkRat (60589) 500000))⟩,
    ⟨456, true, ((mkRat (52947) 500000))⟩,
    ⟨568, true, ((mkRat (159437) 1000000))⟩,
    ⟨289, true, ((mkRat (17701) 100000))⟩,
    ⟨13, true, ((mkRat (372109) 500000))⟩,
    ⟨16, true, ((mkRat (433121) 1000000))⟩,
    ⟨28, true, ((mkRat (301433) 500000))⟩,
    ⟨46, false, ((mkRat (347011) 500000))⟩,
    ⟨35, true, ((mkRat (61533) 200000))⟩,
    ⟨38, true, ((mkRat (141563) 200000))⟩,
    ⟨46, true, ((mkRat (438957) 1000000))⟩,
    ⟨48, true, ((mkRat (80743) 200000))⟩,
    ⟨68, true, ((mkRat (187051) 500000))⟩,
    ⟨248, true, ((mkRat (97797) 250000))⟩,
    ⟨347, true, ((mkRat (358227) 1000000))⟩,
    ⟨348, true, ((mkRat (357307) 1000000))⟩,
    ⟨457, true, ((mkRat (85023) 250000))⟩,
    ⟨467, true, ((mkRat (410333) 1000000))⟩]
theorem bittt_node_rmpppmmppppStage0Records_eq : bittt_node_rmpppmmppppStage0Records = bittt_node_rmpppmmppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmppppStage0Area0_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area1_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area2_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area3_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area4_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area5_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area6_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area7_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area8_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area9_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area10_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area11_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area12_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area13_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area14_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area15_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area16_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area17_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area18_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area19_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area20_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area21_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area22_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area23_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area24_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area25_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area26_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area27_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area28_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area29_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area30_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area31_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area32_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area33_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area34_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area35_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area36_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area37_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area38_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area39_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area40_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area41_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area42_checked :
    bittt_node_rmpppmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records (504,1) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Area_checked :
    bittt_node_rmpppmmppppStage0.area.check .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 1)] bittt_node_rmpppmmppppStage0Records_eq (by decide +kernel) bittt_node_rmpppmmppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmppppStage0Area0_checked, bittt_node_rmpppmmppppStage0Area1_checked, bittt_node_rmpppmmppppStage0Area2_checked, bittt_node_rmpppmmppppStage0Area3_checked, bittt_node_rmpppmmppppStage0Area4_checked, bittt_node_rmpppmmppppStage0Area5_checked, bittt_node_rmpppmmppppStage0Area6_checked, bittt_node_rmpppmmppppStage0Area7_checked, bittt_node_rmpppmmppppStage0Area8_checked, bittt_node_rmpppmmppppStage0Area9_checked, bittt_node_rmpppmmppppStage0Area10_checked, bittt_node_rmpppmmppppStage0Area11_checked, bittt_node_rmpppmmppppStage0Area12_checked, bittt_node_rmpppmmppppStage0Area13_checked, bittt_node_rmpppmmppppStage0Area14_checked, bittt_node_rmpppmmppppStage0Area15_checked, bittt_node_rmpppmmppppStage0Area16_checked, bittt_node_rmpppmmppppStage0Area17_checked, bittt_node_rmpppmmppppStage0Area18_checked, bittt_node_rmpppmmppppStage0Area19_checked, bittt_node_rmpppmmppppStage0Area20_checked, bittt_node_rmpppmmppppStage0Area21_checked, bittt_node_rmpppmmppppStage0Area22_checked, bittt_node_rmpppmmppppStage0Area23_checked, bittt_node_rmpppmmppppStage0Area24_checked, bittt_node_rmpppmmppppStage0Area25_checked, bittt_node_rmpppmmppppStage0Area26_checked, bittt_node_rmpppmmppppStage0Area27_checked, bittt_node_rmpppmmppppStage0Area28_checked, bittt_node_rmpppmmppppStage0Area29_checked, bittt_node_rmpppmmppppStage0Area30_checked, bittt_node_rmpppmmppppStage0Area31_checked, bittt_node_rmpppmmppppStage0Area32_checked, bittt_node_rmpppmmppppStage0Area33_checked, bittt_node_rmpppmmppppStage0Area34_checked, bittt_node_rmpppmmppppStage0Area35_checked, bittt_node_rmpppmmppppStage0Area36_checked, bittt_node_rmpppmmppppStage0Area37_checked, bittt_node_rmpppmmppppStage0Area38_checked, bittt_node_rmpppmmppppStage0Area39_checked, bittt_node_rmpppmmppppStage0Area40_checked, bittt_node_rmpppmmppppStage0Area41_checked, bittt_node_rmpppmmppppStage0Area42_checked]

theorem bittt_node_rmpppmmppppStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmppppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmppppStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Factors_checked : bittt_node_rmpppmmppppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmppppStage0Factors0_checked, bittt_node_rmpppmmppppStage0Factors1_checked, bittt_node_rmpppmmppppStage0Factors2_checked, bittt_node_rmpppmmppppStage0Factors3_checked]

def bittt_node_rmpppmmppppStage0CutData1 : List Cut := (bittt_node_rmpppmmppppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmppppStage0CutBox1 : Box := [((mkRat (372109) 500000), 1), ((mkRat (301433) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (113349) 500000), (mkRat (595271) 1000000)), ((mkRat (311729) 1000000), (mkRat (311971) 500000)), ((mkRat (393183) 1000000), (mkRat (907) 1000)), ((mkRat (32391) 250000), (mkRat (521869) 1000000)), ((mkRat (369411) 500000), 1), ((mkRat (481969) 1000000), (mkRat (11027) 12500)), ((mkRat (121047) 250000), (mkRat (441077) 500000)), ((mkRat (93463) 125000), 1), ((mkRat (156691) 500000), (mkRat (788643) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppppStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0CutData1 = some bittt_node_rmpppmmppppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmppppStage0CutData2 : List Cut := (bittt_node_rmpppmmppppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmppppStage0CutBox2 : Box := [((mkRat (372109) 500000), 1), ((mkRat (301433) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (113349) 500000), (mkRat (525307) 1000000)), ((mkRat (311729) 1000000), (mkRat (306007) 500000)), ((mkRat (393183) 1000000), (mkRat (907) 1000)), ((mkRat (32391) 250000), (mkRat (521869) 1000000)), ((mkRat (369411) 500000), 1), ((mkRat (243979) 500000), (mkRat (11027) 12500)), ((mkRat (107571) 200000), (mkRat (441077) 500000)), ((mkRat (93463) 125000), 1), ((mkRat (156691) 500000), (mkRat (788643) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppppStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppppStage0CutBox1 bittt_node_rmpppmmppppStage0CutData2 = some bittt_node_rmpppmmppppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmppppStage0CutData3 : List Cut := (bittt_node_rmpppmmppppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmppppStage0CutBox3 : Box := [((mkRat (372109) 500000), 1), ((mkRat (301433) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (113349) 500000), (mkRat (525307) 1000000)), ((mkRat (328747) 1000000), (mkRat (306007) 500000)), ((mkRat (433121) 1000000), (mkRat (907) 1000)), ((mkRat (32391) 250000), (mkRat (129223) 250000)), ((mkRat (369411) 500000), 1), ((mkRat (243979) 500000), (mkRat (11027) 12500)), ((mkRat (107571) 200000), (mkRat (441077) 500000)), ((mkRat (93463) 125000), 1), ((mkRat (156691) 500000), (mkRat (364627) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppppStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppppStage0CutBox2 bittt_node_rmpppmmppppStage0CutData3 = some bittt_node_rmpppmmppppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmppppStage0CutData4 : List Cut := (bittt_node_rmpppmmppppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmppppStage0CutBox4 : Box := [((mkRat (372109) 500000), 1), ((mkRat (301433) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (134909) 500000), (mkRat (525307) 1000000)), ((mkRat (328747) 1000000), (mkRat (306007) 500000)), ((mkRat (56419) 125000), (mkRat (902031) 1000000)), ((mkRat (833) 6250), (mkRat (129223) 250000)), ((mkRat (369411) 500000), 1), ((mkRat (243979) 500000), (mkRat (11027) 12500)), ((mkRat (107571) 200000), (mkRat (441077) 500000)), ((mkRat (93463) 125000), 1), ((mkRat (156691) 500000), (mkRat (364627) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppppStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppppStage0CutBox3 bittt_node_rmpppmmppppStage0CutData4 = some bittt_node_rmpppmmppppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmppppStage0CutData5 : List Cut := (bittt_node_rmpppmmppppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmppppStage0CutBox5 : Box := [((mkRat (372109) 500000), 1), ((mkRat (301433) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (134909) 500000), (mkRat (525307) 1000000)), ((mkRat (328747) 1000000), (mkRat (37629) 62500)), ((mkRat (56419) 125000), (mkRat (87223) 100000)), ((mkRat (833) 6250), (mkRat (125259) 250000)), ((mkRat (36969) 50000), 1), ((mkRat (243979) 500000), (mkRat (11027) 12500)), ((mkRat (107571) 200000), (mkRat (441077) 500000)), ((mkRat (151567) 200000), 1), ((mkRat (156691) 500000), (mkRat (364627) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppppStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppppStage0CutBox4 bittt_node_rmpppmmppppStage0CutData5 = some bittt_node_rmpppmmppppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmppppStage0CutData6 : List Cut := (bittt_node_rmpppmmppppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmppppStage0CutBox6 : Box := [((mkRat (372109) 500000), 1), ((mkRat (301433) 500000), 1), ((mkRat (59901) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (134909) 500000), (mkRat (503717) 1000000)), ((mkRat (328747) 1000000), (mkRat (37629) 62500)), ((mkRat (56419) 125000), (mkRat (87223) 100000)), ((mkRat (833) 6250), (mkRat (125259) 250000)), ((mkRat (36969) 50000), 1), ((mkRat (243979) 500000), (mkRat (11027) 12500)), ((mkRat (549133) 1000000), (mkRat (441077) 500000)), ((mkRat (151567) 200000), 1), ((mkRat (320093) 1000000), (mkRat (362299) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppppStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppppStage0CutBox5 bittt_node_rmpppmmppppStage0CutData6 = some bittt_node_rmpppmmppppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmppppStage0CutData7 : List Cut := (bittt_node_rmpppmmppppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmppppStage0CutBox7 : Box := [((mkRat (372109) 500000), 1), ((mkRat (301433) 500000), 1), ((mkRat (59901) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279699) 1000000), (mkRat (503717) 1000000)), ((mkRat (339989) 1000000), (mkRat (37629) 62500)), ((mkRat (56419) 125000), (mkRat (87223) 100000)), ((mkRat (2298) 15625), (mkRat (465557) 1000000)), ((mkRat (36969) 50000), 1), ((mkRat (243979) 500000), (mkRat (11027) 12500)), ((mkRat (549133) 1000000), (mkRat (441077) 500000)), ((mkRat (151567) 200000), 1), ((mkRat (320093) 1000000), (mkRat (362299) 500000)), ((mkRat (732347) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppppStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppppStage0CutBox6 bittt_node_rmpppmmppppStage0CutData7 = some bittt_node_rmpppmmppppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmppppStage0CutData8 : List Cut := (bittt_node_rmpppmmppppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmppppStage0CutBox8 : Box := [((mkRat (372109) 500000), 1), ((mkRat (301433) 500000), 1), ((mkRat (59901) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (15369) 40000)), ((mkRat (279699) 1000000), (mkRat (503717) 1000000)), ((mkRat (339989) 1000000), (mkRat (30039) 50000)), ((mkRat (28429) 62500), (mkRat (171349) 200000)), ((mkRat (2298) 15625), (mkRat (465557) 1000000)), ((mkRat (36969) 50000), 1), ((mkRat (243979) 500000), (mkRat (11027) 12500)), ((mkRat (549133) 1000000), (mkRat (441077) 500000)), ((mkRat (151567) 200000), 1), ((mkRat (320093) 1000000), (mkRat (362299) 500000)), ((mkRat (732347) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppppStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppppStage0CutBox7 bittt_node_rmpppmmppppStage0CutData8 = some bittt_node_rmpppmmppppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmppppStage0CutData9 : List Cut := (bittt_node_rmpppmmppppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmppppStage0CutBox9 : Box := [((mkRat (372109) 500000), (mkRat (39513) 40000)), ((mkRat (301433) 500000), 1), ((mkRat (59901) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (15369) 40000)), ((mkRat (279699) 1000000), (mkRat (503717) 1000000)), ((mkRat (339989) 1000000), (mkRat (30039) 50000)), ((mkRat (28429) 62500), (mkRat (171349) 200000)), ((mkRat (2298) 15625), (mkRat (465557) 1000000)), ((mkRat (36969) 50000), 1), ((mkRat (12869) 25000), (mkRat (881531) 1000000)), ((mkRat (549133) 1000000), (mkRat (878011) 1000000)), ((mkRat (386801) 500000), 1), ((mkRat (320093) 1000000), (mkRat (362299) 500000)), ((mkRat (732347) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppppStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppppStage0CutBox8 bittt_node_rmpppmmppppStage0CutData9 = some bittt_node_rmpppmmppppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmppppStage0CutData10 : List Cut := (bittt_node_rmpppmmppppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmppppStage0CutBox10 : Box := [((mkRat (372109) 500000), (mkRat (39513) 40000)), ((mkRat (301433) 500000), 1), ((mkRat (125043) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (15369) 40000)), ((mkRat (279699) 1000000), (mkRat (10049) 20000)), ((mkRat (339989) 1000000), (mkRat (30039) 50000)), ((mkRat (28429) 62500), (mkRat (171349) 200000)), ((mkRat (2298) 15625), (mkRat (465557) 1000000)), ((mkRat (36969) 50000), 1), ((mkRat (12869) 25000), (mkRat (881531) 1000000)), ((mkRat (278451) 500000), (mkRat (878011) 1000000)), ((mkRat (386801) 500000), 1), ((mkRat (161049) 500000), (mkRat (362299) 500000)), ((mkRat (732347) 1000000), (mkRat (881531) 1000000))]
theorem bittt_node_rmpppmmppppStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppppStage0CutBox9 bittt_node_rmpppmmppppStage0CutData10 = some bittt_node_rmpppmmppppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmppppStage0CutData11 : List Cut := (bittt_node_rmpppmmppppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmppppStage0CutBox11 : Box := [((mkRat (372109) 500000), (mkRat (39513) 40000)), ((mkRat (301433) 500000), 1), ((mkRat (125043) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (15369) 40000)), ((mkRat (35477) 125000), (mkRat (10049) 20000)), ((mkRat (342639) 1000000), (mkRat (30039) 50000)), ((mkRat (28429) 62500), (mkRat (171349) 200000)), ((mkRat (149877) 1000000), (mkRat (114841) 250000)), ((mkRat (36969) 50000), 1), ((mkRat (12869) 25000), (mkRat (881531) 1000000)), ((mkRat (278451) 500000), (mkRat (878011) 1000000)), ((mkRat (386801) 500000), 1), ((mkRat (161049) 500000), (mkRat (719539) 1000000)), ((mkRat (732347) 1000000), (mkRat (881531) 1000000))]
theorem bittt_node_rmpppmmppppStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppppStage0CutBox10 bittt_node_rmpppmmppppStage0CutData11 = some bittt_node_rmpppmmppppStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmppppStage0CutData12 : List Cut := (bittt_node_rmpppmmppppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmppppStage0CutBox12 : Box := [((mkRat (372109) 500000), (mkRat (39513) 40000)), ((mkRat (301433) 500000), (mkRat (39513) 40000)), ((mkRat (125043) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (15369) 40000)), ((mkRat (35477) 125000), (mkRat (10049) 20000)), ((mkRat (342639) 1000000), (mkRat (600113) 1000000)), ((mkRat (14299) 31250), (mkRat (170269) 200000)), ((mkRat (149877) 1000000), (mkRat (114841) 250000)), ((mkRat (36969) 50000), 1), ((mkRat (12869) 25000), (mkRat (881531) 1000000)), ((mkRat (278451) 500000), (mkRat (878011) 1000000)), ((mkRat (386801) 500000), 1), ((mkRat (161049) 500000), (mkRat (719539) 1000000)), ((mkRat (183569) 250000), (mkRat (881531) 1000000))]
theorem bittt_node_rmpppmmppppStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppppStage0CutBox11 bittt_node_rmpppmmppppStage0CutData12 = some bittt_node_rmpppmmppppStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmppppStage0CutData13 : List Cut := (bittt_node_rmpppmmppppStage0.coordinate.updates.drop 60).take 1
def bittt_node_rmpppmmppppStage0CutBox13 : Box := [((mkRat (372109) 500000), (mkRat (39513) 40000)), ((mkRat (301433) 500000), (mkRat (39513) 40000)), ((mkRat (125043) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (380537) 1000000)), ((mkRat (35477) 125000), (mkRat (10049) 20000)), ((mkRat (342639) 1000000), (mkRat (600113) 1000000)), ((mkRat (14299) 31250), (mkRat (170269) 200000)), ((mkRat (149877) 1000000), (mkRat (114841) 250000)), ((mkRat (36969) 50000), 1), ((mkRat (12869) 25000), (mkRat (881531) 1000000)), ((mkRat (278451) 500000), (mkRat (878011) 1000000)), ((mkRat (386801) 500000), 1), ((mkRat (161049) 500000), (mkRat (719539) 1000000)), ((mkRat (183569) 250000), (mkRat (881531) 1000000))]
theorem bittt_node_rmpppmmppppStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppppStage0CutBox12 bittt_node_rmpppmmppppStage0CutData13 = some bittt_node_rmpppmmppppStage0CutBox13 := by
  decide +kernel

theorem bittt_node_rmpppmmppppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0.coordinate.updates = some bittt_node_rmpppmmppppStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmppppStage0CutData1 ++ (bittt_node_rmpppmmppppStage0CutData2 ++ (bittt_node_rmpppmmppppStage0CutData3 ++ (bittt_node_rmpppmmppppStage0CutData4 ++ (bittt_node_rmpppmmppppStage0CutData5 ++ (bittt_node_rmpppmmppppStage0CutData6 ++ (bittt_node_rmpppmmppppStage0CutData7 ++ (bittt_node_rmpppmmppppStage0CutData8 ++ (bittt_node_rmpppmmppppStage0CutData9 ++ (bittt_node_rmpppmmppppStage0CutData10 ++ (bittt_node_rmpppmmppppStage0CutData11 ++ (bittt_node_rmpppmmppppStage0CutData12 ++ (bittt_node_rmpppmmppppStage0CutData13))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmppppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmppppStage0CutBox13 = bittt_node_rmpppmmppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppppStage0Input updates = some bittt_node_rmpppmmppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmppppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmppppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmppppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmppppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmppppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmppppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmppppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmppppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmppppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmppppStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmppppStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmppppStage0Cut12_checked (bittt_node_rmpppmmppppStage0Cut13_checked))))))))))))))

theorem bittt_node_rmpppmmppppStage0Coordinate_checked :
    bittt_node_rmpppmmppppStage0.coordinate.check .bittt bittt_node_rmpppmmppppStage0Input bittt_node_rmpppmmppppStage0Facts6 bittt_node_rmpppmmppppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmppppStage0Factors_checked bittt_node_rmpppmmppppStage0Cuts_checked

theorem bittt_node_rmpppmmppppStage0_checked : bittt_node_rmpppmmppppStage0.check .bittt bittt_node_rmpppmmppppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmppppStage0Signs_checked bittt_node_rmpppmmppppStage0Area_checked (bittt_node_rmpppmmppppStage0Records_eq ▸ bittt_node_rmpppmmppppStage0Coordinate_checked)

def bittt_node_rmpppmmppppEndInput : Box := [((mkRat (372109) 500000), (mkRat (39513) 40000)), ((mkRat (301433) 500000), (mkRat (39513) 40000)), ((mkRat (125043) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (380537) 1000000)), ((mkRat (35477) 125000), (mkRat (10049) 20000)), ((mkRat (342639) 1000000), (mkRat (600113) 1000000)), ((mkRat (14299) 31250), (mkRat (170269) 200000)), ((mkRat (149877) 1000000), (mkRat (114841) 250000)), ((mkRat (36969) 50000), 1), ((mkRat (12869) 25000), (mkRat (881531) 1000000)), ((mkRat (278451) 500000), (mkRat (878011) 1000000)), ((mkRat (386801) 500000), 1), ((mkRat (161049) 500000), (mkRat (719539) 1000000)), ((mkRat (183569) 250000), (mkRat (881531) 1000000))]

def bittt_node_rmpppmmppppEndFacts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmpppmmppppEndSignData1 : List SignStep := (bittt_node_rmpppmmppppEnd.signs.drop 0).take 8
def bittt_node_rmpppmmppppEndFacts1 : List SFact := bittt_node_rmpppmmppppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppppEndFacts0
theorem bittt_node_rmpppmmppppEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts0 bittt_node_rmpppmmppppEndSignData1 = some bittt_node_rmpppmmppppEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmppppEndSignData2 : List SignStep := (bittt_node_rmpppmmppppEnd.signs.drop 8).take 8
def bittt_node_rmpppmmppppEndFacts2 : List SFact := bittt_node_rmpppmmppppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppppEndFacts1
theorem bittt_node_rmpppmmppppEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts1 bittt_node_rmpppmmppppEndSignData2 = some bittt_node_rmpppmmppppEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmppppEndSignData3 : List SignStep := (bittt_node_rmpppmmppppEnd.signs.drop 16).take 8
def bittt_node_rmpppmmppppEndFacts3 : List SFact := bittt_node_rmpppmmppppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppppEndFacts2
theorem bittt_node_rmpppmmppppEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts2 bittt_node_rmpppmmppppEndSignData3 = some bittt_node_rmpppmmppppEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmppppEndSignData4 : List SignStep := (bittt_node_rmpppmmppppEnd.signs.drop 24).take 8
def bittt_node_rmpppmmppppEndFacts4 : List SFact := bittt_node_rmpppmmppppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppppEndFacts3
theorem bittt_node_rmpppmmppppEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts3 bittt_node_rmpppmmppppEndSignData4 = some bittt_node_rmpppmmppppEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmppppEndSignData5 : List SignStep := (bittt_node_rmpppmmppppEnd.signs.drop 32).take 8
def bittt_node_rmpppmmppppEndFacts5 : List SFact := bittt_node_rmpppmmppppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppppEndFacts4
theorem bittt_node_rmpppmmppppEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts4 bittt_node_rmpppmmppppEndSignData5 = some bittt_node_rmpppmmppppEndFacts5 := by
  decide +kernel

def bittt_node_rmpppmmppppEndSignData6 : List SignStep := (bittt_node_rmpppmmppppEnd.signs.drop 40).take 3
def bittt_node_rmpppmmppppEndFacts6 : List SFact := bittt_node_rmpppmmppppEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppppEndFacts5
theorem bittt_node_rmpppmmppppEndSigns6_checked :
    replaySigns .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts5 bittt_node_rmpppmmppppEndSignData6 = some bittt_node_rmpppmmppppEndFacts6 := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts0 bittt_node_rmpppmmppppEnd.signs = some bittt_node_rmpppmmppppEndFacts6 := by
  let chunks := bittt_node_rmpppmmppppEndSignData1 ++ (bittt_node_rmpppmmppppEndSignData2 ++ (bittt_node_rmpppmmppppEndSignData3 ++ (bittt_node_rmpppmmppppEndSignData4 ++ (bittt_node_rmpppmmppppEndSignData5 ++ (bittt_node_rmpppmmppppEndSignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmppppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts0 steps = some bittt_node_rmpppmmppppEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmppppEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmppppEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmppppEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmppppEndSigns4_checked (replaySigns_compose bittt_node_rmpppmmppppEndSigns5_checked (bittt_node_rmpppmmppppEndSigns6_checked))))))

theorem bittt_node_rmpppmmppppEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmppppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmppppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmppppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndSeeds3_checked :
    (listSlice bittt_node_rmpppmmppppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndSeeds4_checked :
    (listSlice bittt_node_rmpppmmppppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndSeeds5_checked :
    (listSlice bittt_node_rmpppmmppppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndSeeds6_checked :
    (listSlice bittt_node_rmpppmmppppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndSeeds7_checked :
    (listSlice bittt_node_rmpppmmppppEnd.area.seeds (56,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndSeeds_checked : bittt_node_rmpppmmppppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmppppEndSeeds0_checked, bittt_node_rmpppmmppppEndSeeds1_checked, bittt_node_rmpppmmppppEndSeeds2_checked, bittt_node_rmpppmmppppEndSeeds3_checked, bittt_node_rmpppmmppppEndSeeds4_checked, bittt_node_rmpppmmppppEndSeeds5_checked, bittt_node_rmpppmmppppEndSeeds6_checked, bittt_node_rmpppmmppppEndSeeds7_checked]

def bittt_node_rmpppmmppppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (372109) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (13201310993) 62500000000))⟩,
    ⟨17, true, ((mkRat (13756497621) 25000000000))⟩,
    ⟨19, true, ((mkRat (59927782341) 250000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (301433) 500000))⟩,
    ⟨25, true, ((mkRat (103282701687) 500000000000))⟩,
    ⟨34, true, ((mkRat (192026379287) 226750000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (1561277169) 1600000000))⟩,
    ⟨13, false, ((mkRat (39513) 40000))⟩,
    ⟨18, false, ((mkRat (34692848643) 40000000000))⟩,
    ⟨28, false, ((mkRat (39513) 40000))⟩,
    ⟨29, false, ((mkRat (34831934403) 40000000000))⟩,
    ⟨34, false, ((mkRat (988371001) 1000000000))⟩,
    ⟨35, false, ((mkRat (70577974489) 125000000000))⟩,
    ⟨37, false, ((mkRat (39453835333) 50000000000))⟩,
    ⟨38, false, ((mkRat (465181651607) 500000000000))⟩,
    ⟨39, false, ((mkRat (420627449893) 500000000000))⟩,
    ⟨45, false, ((mkRat (470584573) 1000000000))⟩,
    ⟨47, false, ((mkRat (23803183) 25000000))⟩,
    ⟨48, false, ((mkRat (403033007) 500000000))⟩,
    ⟨123, false, ((mkRat (11517175499717) 18140000000000))⟩,
    ⟨138, false, ((mkRat (31976978437) 40000000000))⟩,
    ⟨235, false, ((mkRat (166306499630397) 453500000000000))⟩,
    ⟨238, false, ((mkRat (5890268971) 14171875000))⟩,
    ⟨258, false, ((mkRat (333191220427) 500000000000))⟩,
    ⟨347, false, ((mkRat (85766827) 125000000))⟩,
    ⟨348, false, ((mkRat (686850869527) 1000000000000))⟩,
    ⟨12, true, ((mkRat (255393) 500000))⟩,
    ⟨18, true, ((mkRat (425711) 1000000))⟩,
    ⟨19, false, ((mkRat (340661) 500000))⟩,
    ⟨49, false, ((mkRat (18129) 31250))⟩,
    ⟨45, true, ((mkRat (526) 3125))⟩,
    ⟨59, true, ((mkRat (48631) 500000))⟩,
    ⟨135, true, ((mkRat (131321) 1000000))⟩,
    ⟨134, true, ((mkRat (114279) 1000000))⟩,
    ⟨345, true, ((mkRat (72429) 500000))⟩,
    ⟨137, true, ((mkRat (121169) 500000))⟩,
    ⟨139, true, ((mkRat (150269) 1000000))⟩,
    ⟨136, true, ((mkRat (144211) 1000000))⟩,
    ⟨359, true, ((mkRat (134701) 1000000))⟩,
    ⟨346, true, ((mkRat (163347) 1000000))⟩,
    ⟨369, true, ((mkRat (8531) 62500))⟩,
    ⟨134, true, ((mkRat (150669) 1000000))⟩,
    ⟨49, true, ((mkRat (208851) 1000000))⟩,
    ⟨578, true, ((mkRat (4411) 40000))⟩,
    ⟨379, true, ((mkRat (155981) 1000000))⟩,
    ⟨135, true, ((mkRat (211841) 1000000))⟩,
    ⟨56, true, ((mkRat (129309) 1000000))⟩,
    ⟨579, true, ((mkRat (1223) 12500))⟩,
    ⟨159, true, ((mkRat (129939) 1000000))⟩,
    ⟨49, true, ((mkRat (114389) 500000))⟩,
    ⟨245, true, ((mkRat (68751) 500000))⟩,
    ⟨259, true, ((mkRat (36113) 200000))⟩,
    ⟨389, true, ((mkRat (6513) 40000))⟩,
    ⟨16, false, ((mkRat (375307) 500000))⟩,
    ⟨35, true, ((mkRat (315309) 1000000))⟩,
    ⟨358, false, ((mkRat (104411) 200000))⟩,
    ⟨48, true, ((mkRat (207389) 500000))⟩,
    ⟨78, true, ((mkRat (11851) 40000))⟩,
    ⟨79, true, ((mkRat (144051) 500000))⟩,
    ⟨138, true, ((mkRat (203047) 500000))⟩,
    ⟨158, true, ((mkRat (315939) 1000000))⟩,
    ⟨347, true, ((mkRat (341981) 1000000))⟩,
    ⟨348, true, ((mkRat (13953) 40000))⟩,
    ⟨238, true, ((mkRat (97259) 1000000))⟩,
    ⟨45, false, ((mkRat (86249) 200000))⟩,
    ⟨459, true, ((mkRat (122117) 1000000))⟩,
    ⟨345, true, ((mkRat (120247) 500000))⟩,
    ⟨359, true, ((mkRat (103971) 500000))⟩,
    ⟨35, false, ((mkRat (562467) 1000000))⟩,
    ⟨25, true, ((mkRat (208163) 1000000))⟩,
    ⟨358, true, ((mkRat (70037) 250000))⟩,
    ⟨136, true, ((mkRat (158077) 1000000))⟩,
    ⟨15, true, ((mkRat (21867) 100000))⟩,
    ⟨59, true, ((mkRat (100891) 1000000))⟩,
    ⟨135, false, ((mkRat (416669) 1000000))⟩,
    ⟨258, false, ((mkRat (8509) 15625))⟩,
    ⟨345, false, ((mkRat (87277) 200000))⟩,
    ⟨145, true, ((mkRat (24979) 250000))⟩,
    ⟨578, true, ((mkRat (28649) 200000))⟩,
    ⟨49, false, ((mkRat (285513) 500000))⟩,
    ⟨56, true, ((mkRat (132753) 1000000))⟩,
    ⟨368, false, ((mkRat (362673) 1000000))⟩,
    ⟨19, true, ((mkRat (48649) 200000))⟩,
    ⟨39, false, ((mkRat (827393) 1000000))⟩,
    ⟨159, true, ((mkRat (451) 3125))⟩,
    ⟨13, true, ((mkRat (37291) 50000))⟩,
    ⟨18, true, ((mkRat (85849) 200000))⟩,
    ⟨35, true, ((mkRat (318753) 1000000))⟩,
    ⟨358, false, ((mkRat (518611) 1000000))⟩,
    ⟨35, false, ((mkRat (3241) 6250))⟩,
    ⟨78, true, ((mkRat (65849) 200000))⟩,
    ⟨79, true, ((mkRat (291731) 1000000))⟩,
    ⟨123, true, ((mkRat (344077) 1000000))⟩,
    ⟨158, true, ((mkRat (4129) 12500))⟩,
    ⟨458, true, ((mkRat (308117) 1000000))⟩,
    ⟨45, true, ((mkRat (5669) 25000))⟩,
    ⟨59, true, ((mkRat (20247) 200000))⟩,
    ⟨139, true, ((mkRat (175971) 1000000))⟩,
    ⟨136, true, ((mkRat (171749) 1000000))⟩,
    ⟨346, true, ((mkRat (195009) 1000000))⟩,
    ⟨358, true, ((mkRat (281363) 1000000))⟩,
    ⟨369, true, ((mkRat (40439) 250000))⟩,
    ⟨134, true, ((mkRat (15307) 100000))⟩,
    ⟨15, true, ((mkRat (60253) 250000))⟩,
    ⟨25, true, ((mkRat (122707) 500000))⟩,
    ⟨56, true, ((mkRat (143073) 1000000))⟩,
    ⟨379, true, ((mkRat (42269) 250000))⟩,
    ⟨135, true, ((mkRat (109483) 500000))⟩,
    ⟨157, true, ((mkRat (132673) 500000))⟩,
    ⟨49, true, ((mkRat (22919) 100000))⟩,
    ⟨245, true, ((mkRat (18003) 125000))⟩,
    ⟨258, true, ((mkRat (304827) 1000000))⟩,
    ⟨578, true, ((mkRat (145113) 1000000))⟩,
    ⟨579, true, ((mkRat (114763) 1000000))⟩,
    ⟨45, true, ((mkRat (235377) 1000000))⟩,
    ⟨368, true, ((mkRat (3959) 20000))⟩,
    ⟨389, true, ((mkRat (168977) 1000000))⟩,
    ⟨456, true, ((mkRat (55327) 500000))⟩,
    ⟨567, true, ((mkRat (146041) 1000000))⟩,
    ⟨289, true, ((mkRat (35357) 200000))⟩,
    ⟨13, true, ((mkRat (778731) 1000000))⟩,
    ⟨16, false, ((mkRat (180769) 250000))⟩,
    ⟨17, true, ((mkRat (299679) 500000))⟩,
    ⟨28, true, ((mkRat (643241) 1000000))⟩,
    ⟨35, true, ((mkRat (329073) 1000000))⟩,
    ⟨38, true, ((mkRat (175859) 250000))⟩,
    ⟨358, false, ((mkRat (508291) 1000000))⟩,
    ⟨48, true, ((mkRat (41519) 100000))⟩,
    ⟨78, true, ((mkRat (331113) 1000000))⟩,
    ⟨79, true, ((mkRat (154499) 500000))⟩,
    ⟨138, true, ((mkRat (109487) 250000))⟩,
    ⟨347, true, ((mkRat (88769) 250000))⟩,
    ⟨348, true, ((mkRat (354977) 1000000))⟩,
    ⟨457, true, ((mkRat (8247) 25000))⟩,
    ⟨238, true, ((mkRat (130479) 1000000))⟩,
    ⟨15, false, ((mkRat (219893) 500000))⟩,
    ⟨459, true, ((mkRat (30797) 250000))⟩,
    ⟨345, true, ((mkRat (128141) 500000))⟩,
    ⟨358, true, ((mkRat (310451) 1000000))⟩,
    ⟨359, true, ((mkRat (3641) 15625))⟩,
    ⟨35, false, ((mkRat (496713) 1000000))⟩,
    ⟨45, false, ((mkRat (403017) 1000000))⟩,
    ⟨135, false, ((mkRat (372723) 1000000))⟩,
    ⟨158, false, ((mkRat (265709) 500000))⟩,
    ⟨578, true, ((mkRat (77371) 500000))⟩,
    ⟨16, false, ((mkRat (87533) 125000))⟩,
    ⟨46, false, ((mkRat (346861) 500000))⟩,
    ⟨346, true, ((mkRat (103271) 500000))⟩,
    ⟨467, true, ((mkRat (405311) 1000000))⟩,
    ⟨469, true, ((mkRat (124151) 1000000))⟩,
    ⟨678, true, ((mkRat (74571) 500000))⟩,
    ⟨59, true, ((mkRat (102267) 1000000))⟩,
    ⟨258, false, ((mkRat (526641) 1000000))⟩,
    ⟨345, false, ((mkRat (207213) 500000))⟩,
    ⟨458, false, ((mkRat (509041) 1000000))⟩,
    ⟨35, false, ((mkRat (246051) 500000))⟩,
    ⟨145, true, ((mkRat (12553) 125000))⟩,
    ⟨358, true, ((mkRat (77741) 250000))⟩,
    ⟨49, false, ((mkRat (55013) 100000))⟩,
    ⟨56, true, ((mkRat (14569) 100000))⟩,
    ⟨368, false, ((mkRat (35589) 100000))⟩,
    ⟨689, true, ((mkRat (26703) 200000))⟩,
    ⟨19, true, ((mkRat (127289) 500000))⟩,
    ⟨159, true, ((mkRat (73801) 500000))⟩,
    ⟨679, true, ((mkRat (194159) 1000000))⟩,
    ⟨13, true, ((mkRat (789051) 1000000))⟩,
    ⟨18, true, ((mkRat (220289) 500000))⟩,
    ⟨46, false, ((mkRat (68883) 100000))⟩,
    ⟨35, true, ((mkRat (33169) 100000))⟩,
    ⟨38, true, ((mkRat (367827) 500000))⟩,
    ⟨358, false, ((mkRat (252837) 500000))⟩,
    ⟨79, true, ((mkRat (31003) 100000))⟩,
    ⟨158, true, ((mkRat (166801) 500000))⟩,
    ⟨458, true, ((mkRat (77297) 250000))⟩,
    ⟨467, true, ((mkRat (41131) 100000))⟩,
    ⟨468, true, ((mkRat (175333) 500000))⟩,
    ⟨139, true, ((mkRat (7269) 40000))⟩,
    ⟨346, true, ((mkRat (104239) 500000))⟩,
    ⟨369, true, ((mkRat (175193) 1000000))⟩,
    ⟨134, true, ((mkRat (39721) 250000))⟩,
    ⟨15, true, ((mkRat (64773) 250000))⟩,
    ⟨25, true, ((mkRat (273731) 1000000))⟩,
    ⟨56, true, ((mkRat (30707) 200000))⟩,
    ⟨358, true, ((mkRat (156803) 500000))⟩,
    ⟨45, true, ((mkRat (249941) 1000000))⟩,
    ⟨59, true, ((mkRat (51929) 500000))⟩,
    ⟨258, true, ((mkRat (65593) 200000))⟩,
    ⟨135, true, ((mkRat (232113) 1000000))⟩,
    ⟨379, true, ((mkRat (2961) 15625))⟩,
    ⟨157, true, ((mkRat (284409) 1000000))⟩,
    ⟨159, true, ((mkRat (148717) 1000000))⟩,
    ⟨49, true, ((mkRat (57627) 250000))⟩,
    ⟨245, true, ((mkRat (150023) 1000000))⟩,
    ⟨25, true, ((mkRat (139047) 500000))⟩,
    ⟨368, true, ((mkRat (43053) 200000))⟩,
    ⟨358, true, ((mkRat (315177) 1000000))⟩,
    ⟨579, true, ((mkRat (6429) 50000))⟩,
    ⟨389, true, ((mkRat (6973) 40000))⟩,
    ⟨456, true, ((mkRat (113179) 1000000))⟩,
    ⟨568, true, ((mkRat (89403) 500000))⟩,
    ⟨13, true, ((mkRat (164579) 200000))⟩,
    ⟨17, true, ((mkRat (636501) 1000000))⟩,
    ⟨28, true, ((mkRat (699059) 1000000))⟩,
    ⟨35, true, ((mkRat (67907) 200000))⟩,
    ⟨38, true, ((mkRat (11683) 15625))⟩,
    ⟨358, false, ((mkRat (497829) 1000000))⟩,
    ⟨48, true, ((mkRat (104127) 250000))⟩,
    ⟨79, true, ((mkRat (162719) 500000))⟩,
    ⟨138, false, ((mkRat (398567) 500000))⟩,
    ⟨138, true, ((mkRat (8981) 20000))⟩,
    ⟨158, true, ((mkRat (334717) 1000000))⟩,
    ⟨347, true, ((mkRat (23469) 62500))⟩,
    ⟨348, true, ((mkRat (14413) 40000))⟩,
    ⟨457, true, ((mkRat (5387) 15625))⟩,
    ⟨238, true, ((mkRat (13537) 100000))⟩,
    ⟨15, false, ((mkRat (416177) 1000000))⟩,
    ⟨459, true, ((mkRat (12531) 100000))⟩,
    ⟨345, true, ((mkRat (268601) 1000000))⟩,
    ⟨358, true, ((mkRat (67447) 200000))⟩,
    ⟨359, true, ((mkRat (122763) 500000))⟩,
    ⟨35, false, ((mkRat (46983) 100000))⟩,
    ⟨45, false, ((mkRat (95059) 250000))⟩,
    ⟨135, false, ((mkRat (172047) 500000))⟩,
    ⟨16, false, ((mkRat (679137) 1000000))⟩,
    ⟨46, false, ((mkRat (672353) 1000000))⟩,
    ⟨136, true, ((mkRat (3263) 15625))⟩,
    ⟨369, true, ((mkRat (185973) 1000000))⟩,
    ⟨467, true, ((mkRat (21197) 50000))⟩,
    ⟨469, true, ((mkRat (63307) 500000))⟩,
    ⟨258, false, ((mkRat (128761) 250000))⟩,
    ⟨345, false, ((mkRat (49671) 125000))⟩,
    ⟨145, true, ((mkRat (10127) 100000))⟩,
    ⟨358, true, ((mkRat (169009) 500000))⟩,
    ⟨49, false, ((mkRat (53369) 100000))⟩,
    ⟨56, true, ((mkRat (156631) 1000000))⟩,
    ⟨368, false, ((mkRat (175367) 500000))⟩,
    ⟨19, true, ((mkRat (132799) 500000))⟩,
    ⟨159, true, ((mkRat (30119) 200000))⟩,
    ⟨13, true, ((mkRat (41537) 50000))⟩,
    ⟨18, true, ((mkRat (225799) 500000))⟩,
    ⟨34, true, ((mkRat (858077) 1000000))⟩,
    ⟨35, true, ((mkRat (342631) 1000000))⟩,
    ⟨38, true, ((mkRat (773649) 1000000))⟩,
    ⟨358, false, ((mkRat (494733) 1000000))⟩,
    ⟨123, true, ((mkRat (24677) 62500))⟩,
    ⟨158, true, ((mkRat (67319) 200000))⟩,
    ⟨458, true, ((mkRat (31131) 100000))⟩,
    ⟨124, true, ((mkRat (31829) 200000))⟩,
    ⟨346, true, ((mkRat (223019) 1000000))⟩,
    ⟨134, true, ((mkRat (165733) 1000000))⟩,
    ⟨15, true, ((mkRat (34593) 125000))⟩,
    ⟨25, true, ((mkRat (152423) 500000))⟩,
    ⟨56, true, ((mkRat (821) 5000))⟩,
    ⟨358, true, ((mkRat (346217) 1000000))⟩,
    ⟨45, true, ((mkRat (266091) 1000000))⟩,
    ⟨59, true, ((mkRat (110561) 1000000))⟩,
    ⟨245, true, ((mkRat (38677) 250000))⟩,
    ⟨258, true, ((mkRat (366493) 1000000))⟩,
    ⟨135, true, ((mkRat (244849) 1000000))⟩,
    ⟨156, true, ((mkRat (11633) 125000))⟩,
    ⟨345, true, ((mkRat (272633) 1000000))⟩,
    ⟨139, true, ((mkRat (199679) 1000000))⟩,
    ⟨49, true, ((mkRat (58441) 250000))⟩,
    ⟨19, true, ((mkRat (70423) 250000))⟩,
    ⟨25, true, ((mkRat (307199) 1000000))⟩,
    ⟨368, true, ((mkRat (2907) 12500))⟩,
    ⟨579, true, ((mkRat (142007) 1000000))⟩,
    ⟨389, true, ((mkRat (180031) 1000000))⟩,
    ⟨49, true, ((mkRat (239867) 1000000))⟩,
    ⟨456, true, ((mkRat (14643) 125000))⟩,
    ⟨289, true, ((mkRat (230777) 1000000))⟩,
    ⟨13, true, ((mkRat (27007) 31250))⟩,
    ⟨34, true, ((mkRat (176271) 200000))⟩,
    ⟨35, true, ((mkRat (1751) 5000))⟩,
    ⟨38, true, ((mkRat (789417) 1000000))⟩,
    ⟨358, false, ((mkRat (121791) 250000))⟩,
    ⟨39, true, ((mkRat (706287) 1000000))⟩,
    ⟨359, false, ((mkRat (45829) 125000))⟩,
    ⟨48, true, ((mkRat (425867) 1000000))⟩,
    ⟨79, true, ((mkRat (10799) 31250))⟩,
    ⟨138, true, ((mkRat (47271) 100000))⟩,
    ⟨348, true, ((mkRat (366031) 1000000))⟩,
    ⟨159, true, ((mkRat (157097) 1000000))⟩,
    ⟨238, true, ((mkRat (138533) 1000000))⟩,
    ⟨15, false, ((mkRat (49097) 125000))⟩,
    ⟨459, true, ((mkRat (129403) 1000000))⟩,
    ⟨345, true, ((mkRat (14357) 50000))⟩,
    ⟨358, true, ((mkRat (36693) 100000))⟩,
    ⟨359, true, ((mkRat (130293) 500000))⟩,
    ⟨35, false, ((mkRat (435141) 1000000))⟩,
    ⟨45, false, ((mkRat (43879) 125000))⟩,
    ⟨135, false, ((mkRat (4893) 15625))⟩,
    ⟨345, false, ((mkRat (372081) 1000000))⟩,
    ⟨16, false, ((mkRat (81191) 125000))⟩,
    ⟨46, false, ((mkRat (640919) 1000000))⟩,
    ⟨136, true, ((mkRat (47407) 200000))⟩,
    ⟨169, true, ((mkRat (99897) 500000))⟩,
    ⟨368, true, ((mkRat (123569) 500000))⟩,
    ⟨456, false, ((mkRat (78083) 500000))⟩,
    ⟨568, false, ((mkRat (259051) 1000000))⟩,
    ⟨258, false, ((mkRat (125851) 250000))⟩,
    ⟨145, true, ((mkRat (102719) 1000000))⟩,
    ⟨358, true, ((mkRat (47089) 125000))⟩,
    ⟨49, false, ((mkRat (12839) 25000))⟩,
    ⟨56, true, ((mkRat (166717) 1000000))⟩,
    ⟨146, true, ((mkRat (133009) 1000000))⟩,
    ⟨368, false, ((mkRat (172739) 500000))⟩,
    ⟨689, true, ((mkRat (150011) 1000000))⟩,
    ⟨34, true, ((mkRat (903431) 1000000))⟩,
    ⟨35, true, ((mkRat (352717) 1000000))⟩,
    ⟨38, true, ((mkRat (822429) 1000000))⟩,
    ⟨358, false, ((mkRat (484647) 1000000))⟩,
    ⟨123, true, ((mkRat (84607) 200000))⟩,
    ⟨158, true, ((mkRat (343097) 1000000))⟩,
    ⟨168, true, ((mkRat (88561) 200000))⟩,
    ⟨458, true, ((mkRat (315403) 1000000))⟩,
    ⟨368, true, ((mkRat (51257) 200000))⟩,
    ⟨134, true, ((mkRat (90221) 500000))⟩,
    ⟨25, true, ((mkRat (21957) 62500))⟩,
    ⟨56, true, ((mkRat (187009) 1000000))⟩,
    ⟨358, true, ((mkRat (392989) 1000000))⟩,
    ⟨45, true, ((mkRat (71161) 250000))⟩,
    ⟨568, true, ((mkRat (199063) 1000000))⟩,
    ⟨245, true, ((mkRat (176791) 1000000))⟩,
    ⟨156, true, ((mkRat (100159) 1000000))⟩,
    ⟨135, true, ((mkRat (275117) 1000000))⟩,
    ⟨568, true, ((mkRat (227587) 1000000))⟩,
    ⟨158, true, ((mkRat (21999) 62500))⟩,
    ⟨258, true, ((mkRat (211613) 500000))⟩,
    ⟨235, true, ((mkRat (293023) 1000000))⟩,
    ⟨258, true, ((mkRat (445473) 1000000))⟩,
    ⟨245, false, ((mkRat (108271) 500000))⟩,
    ⟨136, true, ((mkRat (258057) 1000000))⟩,
    ⟨18, false, ((mkRat (660397) 1000000))⟩,
    ⟨345, true, ((mkRat (324629) 1000000))⟩,
    ⟨14, false, ((mkRat (158767) 1000000))⟩,
    ⟨18, true, ((mkRat (525101) 1000000))⟩,
    ⟨15, true, ((mkRat (305571) 1000000))⟩,
    ⟨13, false, ((mkRat (966697) 1000000))⟩,
    ⟨16, true, ((mkRat (592739) 1000000))⟩,
    ⟨35, false, ((mkRat (379099) 1000000))⟩,
    ⟨35, true, ((mkRat (373009) 1000000))⟩,
    ⟨56, false, ((mkRat (193099) 1000000))⟩,
    ⟨36, false, ((mkRat (9909) 100000))⟩,
    ⟨56, true, ((mkRat (196059) 1000000))⟩]
theorem bittt_node_rmpppmmppppEndRecords_eq : bittt_node_rmpppmmppppEndRecords = bittt_node_rmpppmmppppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmppppEndArea0_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea1_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea2_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea3_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea4_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea5_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea6_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea7_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea8_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea9_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea10_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea11_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea12_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea13_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea14_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea15_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea16_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea17_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea18_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea19_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea20_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea21_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea22_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea23_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea24_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea25_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea26_checked :
    bittt_node_rmpppmmppppEnd.area.checkSlice .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 bittt_node_rmpppmmppppEndRecords (312,7) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppppEndArea_checked :
    bittt_node_rmpppmmppppEnd.area.check .bittt bittt_node_rmpppmmppppEndInput bittt_node_rmpppmmppppEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmppppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 7)] bittt_node_rmpppmmppppEndRecords_eq (by decide +kernel) bittt_node_rmpppmmppppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmppppEndArea0_checked, bittt_node_rmpppmmppppEndArea1_checked, bittt_node_rmpppmmppppEndArea2_checked, bittt_node_rmpppmmppppEndArea3_checked, bittt_node_rmpppmmppppEndArea4_checked, bittt_node_rmpppmmppppEndArea5_checked, bittt_node_rmpppmmppppEndArea6_checked, bittt_node_rmpppmmppppEndArea7_checked, bittt_node_rmpppmmppppEndArea8_checked, bittt_node_rmpppmmppppEndArea9_checked, bittt_node_rmpppmmppppEndArea10_checked, bittt_node_rmpppmmppppEndArea11_checked, bittt_node_rmpppmmppppEndArea12_checked, bittt_node_rmpppmmppppEndArea13_checked, bittt_node_rmpppmmppppEndArea14_checked, bittt_node_rmpppmmppppEndArea15_checked, bittt_node_rmpppmmppppEndArea16_checked, bittt_node_rmpppmmppppEndArea17_checked, bittt_node_rmpppmmppppEndArea18_checked, bittt_node_rmpppmmppppEndArea19_checked, bittt_node_rmpppmmppppEndArea20_checked, bittt_node_rmpppmmppppEndArea21_checked, bittt_node_rmpppmmppppEndArea22_checked, bittt_node_rmpppmmppppEndArea23_checked, bittt_node_rmpppmmppppEndArea24_checked, bittt_node_rmpppmmppppEndArea25_checked, bittt_node_rmpppmmppppEndArea26_checked]

theorem bittt_node_rmpppmmppppEnd_checked : bittt_node_rmpppmmppppEnd.check .bittt bittt_node_rmpppmmppppEndInput (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmpppmmppppEndSigns_checked bittt_node_rmpppmmppppEndArea_checked
  rw [← bittt_node_rmpppmmppppEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmpppp : Branch :=
  .refine bittt_node_rmpppmmppppStage0 (.area bittt_node_rmpppmmppppEnd)

theorem bittt_node_rmpppmmpppp_checked : bittt_node_rmpppmmpppp.check .bittt [((mkRat (347) 500), 1), ((mkRat (485339) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (113349) 500000), (mkRat (595271) 1000000)), ((mkRat (311729) 1000000), (mkRat (311971) 500000)), ((mkRat (393183) 1000000), (mkRat (907) 1000)), ((mkRat (32391) 250000), (mkRat (521869) 1000000)), ((mkRat (369411) 500000), 1), ((mkRat (481969) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (788643) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))] (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  change bittt_node_rmpppmmppppStage0.check .bittt bittt_node_rmpppmmppppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) && (bittt_node_rmpppmmppppEnd.check .bittt bittt_node_rmpppmmppppEndInput (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true
  rw [bittt_node_rmpppmmppppStage0_checked, bittt_node_rmpppmmppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
