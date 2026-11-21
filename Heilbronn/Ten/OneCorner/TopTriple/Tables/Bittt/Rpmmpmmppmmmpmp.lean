module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpmmppmmmpmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmppmmmpmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-5686702937) 45350000000)),
    .box (0, 3, 9) true ((mkRat (119985381) 14171875000)),
    .box (0, 4, 9) false ((mkRat (-2300158127) 226750000000)),
    .box (0, 5, 8) true ((mkRat (141667479) 1562500000)),
    .box (1, 5, 7) true ((mkRat (4916189333) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-8967100879) 250000000000)),
    .box (2, 5, 7) false ((mkRat (457575801) 6250000000)),
    .box (2, 6, 7) false ((mkRat (18138578909) 200000000000)),
    .box (3, 4, 5) true ((mkRat (8497683) 125000000)),
    .box (3, 5, 8) false ((mkRat (9115918629) 250000000000)),
    .box (4, 5, 7) true ((mkRat (5819962560031) 226750000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 8, ((5, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .capacity ⟨(1, 4, 8), [], 6, ((1, 6, 8), true)⟩ false ((mkRat (66618579) 250000000)),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (118428671) 500000000))),
    (.cost (0, 1, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 5) true .box, ((mkRat (96423) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (101769149) 125000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (124226149) 226750000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19729) 25000))),
    (.cap (1, 3, 8) true .box, ((mkRat (418087277) 500000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (96157317857) 226750000000))),
    (.cap (1, 5, 8) true .box, ((mkRat (19302852751) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (9557524661) 12500000000)))], #[⟨.relation (.plucker ⟨1, 0, 3, 4, 6⟩), [19, 1, 22, 0, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (26719) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [29, 0, 20, 4, 52], ⟨areaIndex (1, 2, 3), true, ((mkRat (134079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 18, 10, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (1149) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 7, 32, 4, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (319) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [28, 20, 35, 61, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (48793) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [16, 8, 21, 4, 17, 7, 46], ⟨areaIndex (2, 4, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [61, 11, 26, 1, 17, 7, 48], ⟨areaIndex (1, 3, 5), true, ((mkRat (30999) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [11, 19, 37, 0, 12, 66, 53], ⟨areaIndex (0, 5, 6), true, ((mkRat (93109) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [14, 62, 44, 0, 15, 19, 55], ⟨areaIndex (0, 6, 9), true, ((mkRat (6469) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 21, 63, 2, 7, 17, 48], ⟨areaIndex (1, 3, 5), true, ((mkRat (134109) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [20, 6, 9, 17, 3, 26, 46], ⟨areaIndex (2, 5, 8), true, ((mkRat (155031) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 2 5), [17, 9, 6, 20, 2, 64, 45], ⟨areaIndex (3, 5, 8), true, ((mkRat (152197) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 5 8), [69, 38, 71, 22, 20, 37, 57], ⟨areaIndex (3, 4, 6), true, ((mkRat (29519) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 37, 63, 67, 7, 31, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (110349) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 8)), [20, 52, 0], ⟨areaIndex (0, 1, 8), true, ((mkRat (53157) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [72, 50, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (31211) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [73, 8, 67], ⟨areaIndex (0, 3, 6), true, ((mkRat (389567) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 67], ⟨areaIndex (0, 4, 5), true, ((mkRat (186109) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [39, 12, 68], ⟨areaIndex (0, 4, 9), true, ((mkRat (9047) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [72, 19, 22], ⟨areaIndex (1, 3, 4), true, ((mkRat (76019) 250000))⟩⟩,
    ⟨.relation (.quad (1, 3, 7, 4) [6, 9] false), [56], ⟨areaIndex (1, 3, 7), true, ((mkRat (79983) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [45, 17, 6, 2, 7, 79, 63], ⟨areaIndex (3, 4, 5), true, ((mkRat (52521) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [45, 17, 6, 2, 76, 19, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (6029) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [45, 17, 6, 2, 9, 20, 64], ⟨areaIndex (3, 5, 8), true, ((mkRat (208519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [48, 65, 77, 6, 10, 30, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [50, 81, 77, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (269297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [50, 81, 77, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (100023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [50, 81, 77, 8, 50], ⟨areaIndex (0, 4, 5), false, ((mkRat (688267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [50, 81, 77, 8, 47, 53], ⟨areaIndex (1, 4, 5), false, ((mkRat (465641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [75, 82, 67, 8, 78, 34, 39], ⟨areaIndex (4, 5, 9), true, ((mkRat (61683) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [87, 37, 67, 12, 48, 49], ⟨areaIndex (0, 2, 6), false, ((mkRat (48867) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [87, 37, 67, 12, 7, 81], ⟨areaIndex (3, 4, 6), true, ((mkRat (70813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [87, 37, 67, 12, 9, 33, 83], ⟨areaIndex (3, 6, 8), true, ((mkRat (293187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [87, 37, 67, 12, 10, 34, 84], ⟨areaIndex (3, 6, 9), true, ((mkRat (24279) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [55, 92, 25, 19, 17, 26, 70], ⟨areaIndex (2, 5, 6), true, ((mkRat (99899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [88, 37, 24, 22, 61, 63, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (54057) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [88, 37, 24, 22, 20, 33, 83], ⟨areaIndex (3, 6, 8), true, ((mkRat (159779) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [59, 43, 41, 89, 63, 26, 28], ⟨areaIndex (2, 3, 9), true, ((mkRat (12151) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [84, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [64, 0, 20, 4, 52], ⟨areaIndex (1, 2, 3), true, ((mkRat (27477) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [28, 20, 35, 99, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (12247) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [99, 77, 26, 1, 17, 7, 48], ⟨areaIndex (1, 3, 5), true, ((mkRat (5509) 40000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [77, 19, 37, 0, 12, 101, 53], ⟨areaIndex (0, 5, 6), true, ((mkRat (51093) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 21, 63, 85, 7, 17, 48], ⟨areaIndex (1, 3, 5), true, ((mkRat (17281) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [20, 86, 9, 17, 74, 26, 46], ⟨areaIndex (2, 5, 8), true, ((mkRat (86753) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [82, 8, 102], ⟨areaIndex (0, 3, 6), true, ((mkRat (13061) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 102], ⟨areaIndex (0, 4, 5), true, ((mkRat (97593) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [45, 17, 86, 85, 105, 19, 95], ⟨areaIndex (3, 5, 6), true, ((mkRat (12729) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [45, 17, 86, 85, 9, 20, 100], ⟨areaIndex (3, 5, 8), true, ((mkRat (106511) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [90, 94, 102, 86, 7, 63, 91], ⟨areaIndex (3, 4, 5), true, ((mkRat (27521) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [90, 94, 102, 86, 98, 97, 93], ⟨areaIndex (3, 5, 9), true, ((mkRat (63307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [50, 109, 106, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (141003) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [50, 109, 106, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (50863) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [50, 109, 106, 8, 50], ⟨areaIndex (0, 4, 5), false, ((mkRat (678183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [50, 109, 106, 8, 47, 53], ⟨areaIndex (1, 4, 5), false, ((mkRat (464161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 8, true⟩, [50, 109, 106, 8, 52, 58], ⟨areaIndex (3, 5, 8), false, ((mkRat (560467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [113, 37, 102, 12, 48, 49], ⟨areaIndex (0, 2, 6), false, ((mkRat (778629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [113, 37, 102, 12, 7, 109], ⟨areaIndex (3, 4, 6), true, ((mkRat (29023) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [113, 37, 102, 12, 98, 34, 110], ⟨areaIndex (3, 6, 9), true, ((mkRat (126427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [55, 96, 25, 19, 17, 26, 104], ⟨areaIndex (2, 5, 6), true, ((mkRat (101953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [114, 37, 24, 22, 99, 63, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (4353) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [114, 37, 24, 22, 20, 33, 108], ⟨areaIndex (3, 6, 8), true, ((mkRat (32261) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [110, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (156307) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [100, 103, 26, 20, 115], ⟨areaIndex (1, 2, 3), true, ((mkRat (34831) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [28, 20, 35, 123, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (24551) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [123, 106, 26, 1, 17, 7, 48], ⟨areaIndex (1, 3, 5), true, ((mkRat (8811) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [106, 19, 37, 0, 12, 125, 53], ⟨areaIndex (0, 5, 6), true, ((mkRat (104003) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [20, 112, 9, 17, 74, 26, 46], ⟨areaIndex (2, 5, 8), true, ((mkRat (5459) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [107, 8, 126], ⟨areaIndex (0, 3, 6), true, ((mkRat (53537) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 126], ⟨areaIndex (0, 4, 5), true, ((mkRat (197003) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [45, 17, 112, 111, 128, 19, 120], ⟨areaIndex (3, 5, 6), true, ((mkRat (25729) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [45, 17, 112, 111, 9, 20, 124], ⟨areaIndex (3, 5, 8), true, ((mkRat (10711) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [116, 119, 126, 112, 7, 63, 117], ⟨areaIndex (3, 4, 5), true, ((mkRat (111457) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [116, 119, 126, 112, 122, 97, 118], ⟨areaIndex (3, 5, 9), true, ((mkRat (12923) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [50, 132, 129, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (5691) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [50, 132, 129, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (102067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [50, 132, 129, 8, 50], ⟨areaIndex (0, 4, 5), false, ((mkRat (675437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [50, 132, 129, 8, 47, 53], ⟨areaIndex (1, 4, 5), false, ((mkRat (231879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 8, true⟩, [50, 132, 129, 8, 52, 58], ⟨areaIndex (3, 5, 8), false, ((mkRat (278469) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [136, 37, 126, 12, 48, 49], ⟨areaIndex (0, 2, 6), false, ((mkRat (777729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [136, 37, 126, 12, 7, 132], ⟨areaIndex (3, 4, 6), true, ((mkRat (146083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [136, 37, 126, 12, 122, 34, 133], ⟨areaIndex (3, 6, 9), true, ((mkRat (64113) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [55, 121, 25, 19, 17, 26, 127], ⟨areaIndex (2, 5, 6), true, ((mkRat (20417) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [137, 37, 24, 22, 123, 63, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (27307) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [137, 37, 24, 22, 20, 33, 131], ⟨areaIndex (3, 6, 8), true, ((mkRat (323423) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [133, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (31523) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [124, 125, 26, 20, 138], ⟨areaIndex (1, 2, 3), true, ((mkRat (28149) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [28, 20, 35, 146, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (24593) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [146, 129, 26, 1, 17, 7, 48], ⟨areaIndex (1, 3, 5), true, ((mkRat (71021) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [129, 19, 37, 0, 12, 148, 53], ⟨areaIndex (0, 5, 6), true, ((mkRat (52201) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [20, 135, 9, 17, 74, 26, 46], ⟨areaIndex (2, 5, 8), true, ((mkRat (6997) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [130, 8, 149], ⟨areaIndex (0, 3, 6), true, ((mkRat (430449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 149], ⟨areaIndex (0, 4, 5), true, ((mkRat (98701) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [45, 17, 135, 134, 151, 19, 143], ⟨areaIndex (3, 5, 6), true, ((mkRat (129) 1000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [45, 17, 135, 134, 9, 20, 147], ⟨areaIndex (3, 5, 8), true, ((mkRat (214559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [139, 142, 149, 135, 7, 63, 140], ⟨areaIndex (3, 4, 5), true, ((mkRat (2791) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [139, 142, 149, 135, 145, 97, 141], ⟨areaIndex (3, 5, 9), true, ((mkRat (16237) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [50, 155, 152, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (71277) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [50, 155, 152, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (51071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [50, 155, 152, 8, 50], ⟨areaIndex (0, 4, 5), false, ((mkRat (675071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [50, 155, 152, 8, 47, 53], ⟨areaIndex (1, 4, 5), false, ((mkRat (92741) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 8, true⟩, [50, 155, 152, 8, 52, 58], ⟨areaIndex (3, 5, 8), false, ((mkRat (556163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [159, 37, 149, 12, 48, 49], ⟨areaIndex (0, 2, 6), false, ((mkRat (97201) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [159, 37, 149, 12, 7, 155], ⟨areaIndex (3, 4, 6), true, ((mkRat (146213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [159, 37, 149, 12, 145, 34, 156], ⟨areaIndex (3, 6, 9), true, ((mkRat (64349) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [55, 144, 25, 19, 17, 26, 150], ⟨areaIndex (2, 5, 6), true, ((mkRat (102111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [160, 37, 24, 22, 146, 63, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (54757) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [160, 37, 24, 22, 20, 33, 154], ⟨areaIndex (3, 6, 8), true, ((mkRat (323639) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [156, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (39487) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [147, 148, 26, 20, 161], ⟨areaIndex (1, 2, 3), true, ((mkRat (35293) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [28, 20, 35, 169, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (49211) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [169, 152, 26, 1, 17, 7, 48], ⟨areaIndex (1, 3, 5), true, ((mkRat (142323) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [152, 19, 37, 0, 12, 171, 53], ⟨areaIndex (0, 5, 6), true, ((mkRat (208987) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [20, 158, 9, 17, 74, 26, 46], ⟨areaIndex (2, 5, 8), true, ((mkRat (174977) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [153, 8, 172], ⟨areaIndex (0, 3, 6), true, ((mkRat (430987) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 172], ⟨areaIndex (0, 4, 5), true, ((mkRat (394987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [45, 17, 158, 157, 174, 19, 166], ⟨areaIndex (3, 5, 6), true, ((mkRat (129141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [45, 17, 158, 157, 9, 20, 170], ⟨areaIndex (3, 5, 8), true, ((mkRat (53661) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [162, 165, 172, 158, 7, 63, 163], ⟨areaIndex (3, 4, 5), true, ((mkRat (111669) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [162, 165, 172, 158, 168, 97, 164], ⟨areaIndex (3, 5, 9), true, ((mkRat (130061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [50, 178, 175, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (71309) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [50, 178, 175, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (102159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [50, 178, 175, 8, 50], ⟨areaIndex (0, 4, 5), false, ((mkRat (675013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [50, 178, 175, 8, 47, 53], ⟨areaIndex (1, 4, 5), false, ((mkRat (28981) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 8, true⟩, [50, 178, 175, 8, 52, 58], ⟨areaIndex (3, 5, 8), false, ((mkRat (277993) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [182, 37, 172, 12, 48, 49], ⟨areaIndex (0, 2, 6), false, ((mkRat (777589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [182, 37, 172, 12, 7, 178], ⟨areaIndex (3, 4, 6), true, ((mkRat (146233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [182, 37, 172, 12, 168, 34, 179], ⟨areaIndex (3, 6, 9), true, ((mkRat (25763) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [55, 167, 25, 19, 17, 26, 173], ⟨areaIndex (2, 5, 6), true, ((mkRat (102117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [183, 37, 24, 22, 169, 63, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (137) 1250))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [183, 37, 24, 22, 20, 33, 177], ⟨areaIndex (3, 6, 8), true, ((mkRat (80923) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [179, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (316061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [170, 171, 26, 20, 184], ⟨areaIndex (1, 2, 3), true, ((mkRat (883) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [28, 20, 35, 192, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (19687) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [192, 175, 26, 1, 17, 7, 48], ⟨areaIndex (1, 3, 5), true, ((mkRat (17799) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [175, 19, 37, 0, 12, 194, 53], ⟨areaIndex (0, 5, 6), true, ((mkRat (20903) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [20, 181, 9, 17, 74, 26, 46], ⟨areaIndex (2, 5, 8), true, ((mkRat (174989) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [176, 8, 195], ⟨areaIndex (0, 3, 6), true, ((mkRat (431171) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 195], ⟨areaIndex (0, 4, 5), true, ((mkRat (39503) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [45, 17, 181, 180, 197, 19, 189], ⟨areaIndex (3, 5, 6), true, ((mkRat (4037) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [45, 17, 181, 180, 9, 20, 193], ⟨areaIndex (3, 5, 8), true, ((mkRat (26833) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [185, 188, 195, 181, 7, 63, 186], ⟨areaIndex (3, 4, 5), true, ((mkRat (55837) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [185, 188, 195, 181, 191, 97, 187], ⟨areaIndex (3, 5, 9), true, ((mkRat (130101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [50, 201, 198, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (285267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [50, 201, 198, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (102163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [50, 201, 198, 8, 50], ⟨areaIndex (0, 4, 5), false, ((mkRat (675003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [50, 201, 198, 8, 47, 53], ⟨areaIndex (1, 4, 5), false, ((mkRat (92739) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 8, true⟩, [50, 201, 198, 8, 52, 58], ⟨areaIndex (3, 5, 8), false, ((mkRat (69493) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [205, 37, 195, 12, 48, 49], ⟨areaIndex (0, 2, 6), false, ((mkRat (388793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [205, 37, 195, 12, 7, 201], ⟨areaIndex (3, 4, 6), true, ((mkRat (146237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [205, 37, 195, 12, 191, 34, 202], ⟨areaIndex (3, 6, 9), true, ((mkRat (32211) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [55, 190, 25, 19, 17, 26, 196], ⟨areaIndex (2, 5, 6), true, ((mkRat (51059) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [206, 37, 24, 22, 192, 63, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (54811) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [206, 37, 24, 22, 20, 33, 200], ⟨areaIndex (3, 6, 8), true, ((mkRat (40463) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [202, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (316101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [193, 194, 26, 20, 207], ⟨areaIndex (1, 2, 3), true, ((mkRat (70653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [28, 20, 35, 215, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (49219) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [215, 198, 26, 1, 17, 7, 48], ⟨areaIndex (1, 3, 5), true, ((mkRat (17801) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [198, 19, 37, 0, 12, 217, 53], ⟨areaIndex (0, 5, 6), true, ((mkRat (2613) 12500))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [20, 204, 9, 17, 74, 26, 46], ⟨areaIndex (2, 5, 8), true, ((mkRat (174991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [199, 8, 218], ⟨areaIndex (0, 3, 6), true, ((mkRat (53903) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 218], ⟨areaIndex (0, 4, 5), true, ((mkRat (2469) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [45, 17, 204, 203, 220, 19, 212], ⟨areaIndex (3, 5, 6), true, ((mkRat (32299) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [208, 211, 218, 204, 7, 63, 209], ⟨areaIndex (3, 4, 5), true, ((mkRat (4467) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [208, 211, 218, 204, 214, 97, 210], ⟨areaIndex (3, 5, 9), true, ((mkRat (130111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [50, 223, 221, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (142637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [50, 223, 221, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (25541) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [50, 223, 221, 8, 50], ⟨areaIndex (0, 4, 5), false, ((mkRat (675001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 8, true⟩, [50, 223, 221, 8, 52, 58], ⟨areaIndex (3, 5, 8), false, ((mkRat (277967) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [227, 37, 218, 12, 48, 49], ⟨areaIndex (0, 2, 6), false, ((mkRat (155517) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [227, 37, 218, 12, 7, 223], ⟨areaIndex (3, 4, 6), true, ((mkRat (73119) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [227, 37, 218, 12, 214, 34, 224], ⟨areaIndex (3, 6, 9), true, ((mkRat (128851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [55, 213, 25, 19, 17, 26, 219], ⟨areaIndex (2, 5, 6), true, ((mkRat (102119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [206, 37, 24, 22, 215, 63, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (109627) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [224, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (316111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [216, 217, 26, 20, 228], ⟨areaIndex (1, 2, 3), true, ((mkRat (2208) 15625))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [235, 221, 26, 1, 17, 7, 48], ⟨areaIndex (1, 3, 5), true, ((mkRat (35603) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [221, 19, 37, 0, 12, 236, 53], ⟨areaIndex (0, 5, 6), true, ((mkRat (104521) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [232, 226, 237], ⟨areaIndex (0, 2, 6), true, ((mkRat (16533) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [222, 8, 237], ⟨areaIndex (0, 3, 6), true, ((mkRat (215619) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [37, 12, 237], ⟨areaIndex (0, 4, 5), true, ((mkRat (197521) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [45, 17, 226, 225, 239, 19, 233], ⟨areaIndex (3, 5, 6), true, ((mkRat (129199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [229, 232, 237, 226, 7, 63, 230], ⟨areaIndex (3, 4, 5), true, ((mkRat (223351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [229, 232, 237, 226, 234, 97, 231], ⟨areaIndex (3, 5, 9), true, ((mkRat (130113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [50, 242, 240, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (11411) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [50, 242, 240, 8, 50], ⟨areaIndex (0, 4, 5), false, ((mkRat (27) 40))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [50, 242, 240, 8, 47, 53], ⟨areaIndex (1, 4, 5), false, ((mkRat (231847) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [245, 37, 237, 12, 234, 34, 243], ⟨areaIndex (3, 6, 9), true, ((mkRat (128853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [246, 37, 24, 22, 235, 63, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (109629) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [241, 8, 237], ⟨areaIndex (0, 3, 6), true, ((mkRat (431241) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [243, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (316113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [45, 17, 226, 244, 249, 19, 248], ⟨areaIndex (3, 5, 6), true, ((mkRat (323) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [229, 232, 237, 226, 250, 97, 247], ⟨areaIndex (3, 5, 9), true, ((mkRat (65057) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [251, 8, 237], ⟨areaIndex (0, 3, 6), true, ((mkRat (215621) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [252, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (158057) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 74 (0, 1, 8) false, [((mkRat (-53157) 125000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 80 (1, 3, 7) true, [((mkRat (-79983) 250000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 20 (1, 3, 8) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 23 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 238 (0, 2, 6) true, [((mkRat (-16533) 40000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 38 (4, 6, 8) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 60 (0, 1, 6) false, [((mkRat (-26719) 200000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 41 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 36 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 37 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    ⟨.endpoint 240 (0, 4, 5) false, [((mkRat (-197521) 500000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 19 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 253 (0, 3, 6) true, [((mkRat (-215621) 500000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 254 (0, 3, 9) true, [((mkRat (-158057) 500000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 25 (1, 6, 8) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (1, 3, 7, 4) [6, 9] false), [((mkRat (-93) 125), []), (-1, [0]), (1, [0, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.relation (.quad (1, 3, 7, 8) [6, 9] false), [((mkRat (-93) 125), []), (-1, [0]), (1, [0, 10]), (-1, [2, 8]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] false), [((mkRat (-93) 125), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 35 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 40 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 21 (1, 4, 5) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 42 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 12 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩],
    [⟨0, 10, true, ((mkRat (53157) 125000))⟩,
    ⟨1, 9, true, ((mkRat (103233) 250000))⟩,
    ⟨2, 2, false, ((mkRat (31771) 125000))⟩,
    ⟨2, 10, true, ((mkRat (64559) 100000))⟩,
    ⟨2, 11, true, ((mkRat (34313) 40000))⟩,
    ⟨3, 0, false, ((mkRat (185081) 200000))⟩,
    ⟨4, 4, false, ((mkRat (764709) 1000000))⟩,
    ⟨5, 7, true, ((mkRat (16533) 40000))⟩,
    ⟨6, 7, false, ((mkRat (443767) 500000))⟩,
    ⟨7, 6, true, ((mkRat (144363) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (440553) 500000))⟩,
    ⟨9, 12, false, ((mkRat (216131) 250000))⟩,
    ⟨10, 6, false, ((mkRat (597023) 1000000))⟩,
    ⟨11, 4, true, ((mkRat (203321) 500000))⟩,
    ⟨12, 7, true, ((mkRat (428189) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (444667) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (350061) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (435233) 500000))⟩,
    ⟨16, 1, false, ((mkRat (185081) 200000))⟩,
    ⟨17, 9, true, ((mkRat (26327) 62500))⟩,
    ⟨18, 8, true, ((mkRat (746763) 1000000))⟩,
    ⟨19, 5, false, ((mkRat (382389) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (369397) 1000000))⟩,
    ⟨21, 8, true, ((mkRat (190859) 250000))⟩,
    ⟨22, 2, true, ((mkRat (6281) 62500))⟩,
    ⟨23, 3, true, ((mkRat (6281) 62500))⟩,
    ⟨24, 10, false, ((mkRat (13766) 15625))⟩,
    ⟨2, 2, false, ((mkRat (63401) 250000))⟩,
    ⟨2, 10, true, ((mkRat (40859) 62500))⟩,
    ⟨2, 11, true, ((mkRat (216277) 250000))⟩,
    ⟨25, 9, false, ((mkRat (17617) 20000))⟩,
    ⟨3, 0, false, ((mkRat (183821) 200000))⟩,
    ⟨4, 4, false, ((mkRat (5589) 8000))⟩,
    ⟨26, 3, true, ((mkRat (114571) 1000000))⟩,
    ⟨5, 7, true, ((mkRat (223321) 500000))⟩,
    ⟨7, 6, true, ((mkRat (145353) 1000000))⟩,
    ⟨27, 13, false, ((mkRat (439331) 500000))⟩,
    ⟨8, 13, false, ((mkRat (876357) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (863601) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (51723) 100000))⟩,
    ⟨28, 5, true, ((mkRat (26773) 200000))⟩,
    ⟨11, 4, true, ((mkRat (410379) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (480021) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (88309) 250000))⟩,
    ⟨15, 7, false, ((mkRat (430519) 500000))⟩,
    ⟨16, 1, false, ((mkRat (183821) 200000))⟩,
    ⟨29, 3, false, ((mkRat (198721) 500000))⟩,
    ⟨17, 9, true, ((mkRat (217963) 500000))⟩,
    ⟨19, 5, false, ((mkRat (365131) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (395427) 1000000))⟩,
    ⟨21, 8, true, ((mkRat (19323) 25000))⟩,
    ⟨21, 10, false, ((mkRat (110103) 125000))⟩,
    ⟨30, 9, false, ((mkRat (878631) 1000000))⟩,
    ⟨22, 2, true, ((mkRat (20237) 200000))⟩,
    ⟨24, 10, false, ((mkRat (440189) 500000))⟩,
    ⟨2, 2, false, ((mkRat (253281) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (81813) 125000))⟩,
    ⟨2, 11, true, ((mkRat (433049) 500000))⟩,
    ⟨25, 9, false, ((mkRat (5491) 6250))⟩,
    ⟨3, 0, false, ((mkRat (458813) 500000))⟩,
    ⟨4, 4, false, ((mkRat (170919) 250000))⟩,
    ⟨26, 3, true, ((mkRat (31151) 250000))⟩,
    ⟨7, 6, true, ((mkRat (145587) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (856193) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (431493) 500000))⟩,
    ⟨10, 6, false, ((mkRat (485391) 1000000))⟩,
    ⟨28, 5, true, ((mkRat (33631) 250000))⟩,
    ⟨11, 4, true, ((mkRat (102951) 250000))⟩,
    ⟨31, 6, true, ((mkRat (38203) 250000))⟩,
    ⟨12, 7, true, ((mkRat (124813) 250000))⟩,
    ⟨14, 13, true, ((mkRat (2849) 8000))⟩,
    ⟨15, 7, false, ((mkRat (428703) 500000))⟩,
    ⟨16, 1, false, ((mkRat (458813) 500000))⟩,
    ⟨29, 3, false, ((mkRat (19849) 50000))⟩,
    ⟨17, 9, true, ((mkRat (437267) 1000000))⟩,
    ⟨19, 5, false, ((mkRat (359183) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (414017) 1000000))⟩,
    ⟨21, 8, true, ((mkRat (774137) 1000000))⟩,
    ⟨21, 10, false, ((mkRat (880367) 1000000))⟩,
    ⟨30, 9, false, ((mkRat (438473) 500000))⟩],
    [((mkRat (347) 500), (mkRat (458813) 500000)), ((mkRat (347) 500), (mkRat (458813) 500000)), ((mkRat (20237) 200000), (mkRat (253281) 1000000)), ((mkRat (31151) 250000), (mkRat (19849) 50000)), ((mkRat (102951) 250000), (mkRat (170919) 250000)), ((mkRat (33631) 250000), (mkRat (359183) 1000000)), ((mkRat (38203) 250000), (mkRat (485391) 1000000)), ((mkRat (124813) 250000), (mkRat (428703) 500000)), ((mkRat (774137) 1000000), 1), ((mkRat (437267) 1000000), (mkRat (438473) 500000)), ((mkRat (81813) 125000), (mkRat (880367) 1000000)), ((mkRat (433049) 500000), 1), ((mkRat (414017) 1000000), (mkRat (431493) 500000)), ((mkRat (2849) 8000), (mkRat (856193) 1000000))]⟩⟩

def bittt_node_rpmmpmmppmmmpmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-376311682129) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-68773521467) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-3706275143) 50000000000)),
    .box (0, 5, 8) true ((mkRat (-40449760631) 1000000000000)),
    .box (1, 3, 5) false ((mkRat (3523819397) 50000000000)),
    .box (1, 5, 7) true ((mkRat (-83672037421) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-1812560691) 6250000000)),
    .box (1, 8, 9) false ((mkRat (14307573433) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-1911836787) 125000000000)),
    .box (2, 5, 8) false ((mkRat (327793501) 62500000000)),
    .box (2, 6, 7) false ((mkRat (-65973772211) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-73405865153) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-14616584713) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-38205765701) 250000000000)),
    .box (3, 5, 9) false ((mkRat (35269400737) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-106638372553) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-80355317101) 1000000000000)),
    .box (5, 6, 7) false ((mkRat (-1581374387) 125000000000)),
    .box (5, 6, 8) false ((mkRat (13161054279) 1000000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(3, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(3, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .capacity ⟨(1, 4, 8), [], 6, ((1, 6, 8), true)⟩ false ((mkRat (30993525351) 125000000000)),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (35723997) 125000000))),
    (.floor (0, 1, 8) false, ((mkRat (28389111) 62500000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 2, 5) true, ((mkRat (11669957) 125000000))),
    (.floor (0, 3, 4) true, ((mkRat (44972625431) 50000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (15001754281) 100000000000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (210509368969) 250000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (458813) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (116208615453) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (458813) 500000))),
    (.cap (0, 2, 5) true .box, ((mkRat (164797829779) 500000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (49369597213) 50000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (159722989531) 200000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (41682110719) 62500000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (5413356987) 10000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (775761) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (165578952621) 200000000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (5391320481) 12500000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (20395893317) 50000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (524690943153) 1000000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (45143319981) 62500000000)))], #[⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [16, 2, 18, 0, 42], ⟨areaIndex (1, 3, 5), true, ((mkRat (63783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [19, 8, 57, 7, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (30663) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 19, 10, 47], ⟨areaIndex (1, 3, 9), true, ((mkRat (144201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [29, 7, 31, 4, 48], ⟨areaIndex (2, 3, 4), true, ((mkRat (8577) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [29, 21, 34, 16, 51], ⟨areaIndex (2, 3, 8), true, ((mkRat (50591) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [58, 12, 36, 7, 49], ⟨areaIndex (3, 4, 6), true, ((mkRat (73403) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [17, 8, 22, 4, 18, 7, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (14771) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [16, 11, 28, 1, 18, 7, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (29239) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [11, 20, 36, 0, 12, 64, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (96137) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [14, 59, 41, 0, 15, 20, 52], ⟨areaIndex (0, 6, 9), true, ((mkRat (26151) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 22, 60, 2, 7, 18, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (81087) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [21, 6, 9, 18, 3, 28, 43], ⟨areaIndex (2, 5, 8), true, ((mkRat (93489) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [36, 12, 65], ⟨areaIndex (0, 4, 5), true, ((mkRat (189137) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [37, 12, 66], ⟨areaIndex (0, 4, 9), true, ((mkRat (72651) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [62, 20, 23], ⟨areaIndex (1, 3, 4), true, ((mkRat (166403) 500000))⟩⟩,
    ⟨.relation (.quad (1, 3, 7, 4) [6, 9] false), [54], ⟨areaIndex (1, 3, 7), true, ((mkRat (168041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [42, 18, 6, 2, 7, 71, 60], ⟨areaIndex (3, 4, 5), true, ((mkRat (2431) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [42, 18, 6, 2, 9, 21, 61], ⟨areaIndex (3, 5, 8), true, ((mkRat (3631) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 67, 8, 2, 70, 25, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (63961) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [45, 63, 69, 6, 10, 30, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (6147) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [47, 73, 69, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (50497) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [47, 73, 69, 8, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (162823) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [78, 36, 65, 12, 45, 46], ⟨areaIndex (0, 2, 6), false, ((mkRat (702629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [78, 36, 65, 12, 5, 63], ⟨areaIndex (2, 4, 6), true, ((mkRat (12019) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [78, 36, 65, 12, 7, 73], ⟨areaIndex (3, 4, 6), true, ((mkRat (40787) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [78, 36, 65, 12, 9, 32, 74], ⟨areaIndex (3, 6, 8), true, ((mkRat (312061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [78, 36, 65, 12, 10, 33, 76], ⟨areaIndex (3, 6, 9), true, ((mkRat (61917) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [52, 82, 27, 20, 18, 28, 68], ⟨areaIndex (2, 5, 6), true, ((mkRat (25889) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [53, 36, 26, 23, 21, 32, 74], ⟨areaIndex (3, 6, 8), true, ((mkRat (341971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [56, 40, 39, 75, 60, 28, 29], ⟨areaIndex (2, 3, 9), true, ((mkRat (19739) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 81, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (182811) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [76, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (15447) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [61, 67, 28, 21, 55], ⟨areaIndex (1, 2, 3), true, ((mkRat (154283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [29, 21, 34, 89, 51], ⟨areaIndex (2, 3, 8), true, ((mkRat (50847) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [36, 4, 84, 7, 80, 8, 87], ⟨areaIndex (2, 4, 5), true, ((mkRat (15449) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [89, 69, 28, 1, 18, 7, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (164183) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [69, 20, 36, 0, 12, 92, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (212419) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [21, 77, 9, 18, 3, 28, 43], ⟨areaIndex (2, 5, 8), true, ((mkRat (12047) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [36, 12, 93], ⟨areaIndex (0, 4, 5), true, ((mkRat (398419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [42, 18, 77, 2, 9, 21, 90], ⟨areaIndex (3, 5, 8), true, ((mkRat (238153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [79, 84, 93, 77, 7, 60, 81], ⟨areaIndex (3, 4, 5), true, ((mkRat (50659) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [79, 84, 93, 77, 88, 86, 83], ⟨areaIndex (3, 5, 9), true, ((mkRat (26659) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [47, 97, 95, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (36099) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [47, 97, 95, 8, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (641097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [47, 97, 95, 8, 47], ⟨areaIndex (3, 4, 5), false, ((mkRat (495973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [100, 36, 93, 12, 45, 46], ⟨areaIndex (0, 2, 6), false, ((mkRat (69921) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [100, 36, 93, 12, 5, 91], ⟨areaIndex (2, 4, 6), true, ((mkRat (24617) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [100, 36, 93, 12, 7, 97], ⟨areaIndex (3, 4, 6), true, ((mkRat (167221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [100, 36, 93, 12, 88, 33, 98], ⟨areaIndex (3, 6, 9), true, ((mkRat (13017) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [52, 85, 27, 20, 18, 28, 94], ⟨areaIndex (2, 5, 6), true, ((mkRat (20841) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [53, 36, 26, 23, 21, 32, 96], ⟨areaIndex (3, 6, 8), true, ((mkRat (86313) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 104, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (727171) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [98, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (63859) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [90, 92, 28, 21, 55], ⟨areaIndex (1, 2, 3), true, ((mkRat (154831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [29, 21, 34, 110, 51], ⟨areaIndex (2, 3, 8), true, ((mkRat (101759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [28, 95, 91, 8, 101], ⟨areaIndex (0, 2, 5), true, ((mkRat (25919) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [36, 4, 106, 7, 103, 8, 108], ⟨areaIndex (2, 4, 5), true, ((mkRat (156529) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [110, 95, 28, 1, 18, 7, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (2622) 15625))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [95, 20, 36, 0, 12, 114, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (216503) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [21, 112, 9, 18, 3, 28, 43], ⟨areaIndex (2, 5, 8), true, ((mkRat (194781) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 36, 60, 115, 7, 106, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (17993) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [117, 8, 115], ⟨areaIndex (0, 3, 6), true, ((mkRat (453447) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [36, 12, 115], ⟨areaIndex (0, 4, 5), true, ((mkRat (402503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [42, 18, 112, 99, 9, 21, 111], ⟨areaIndex (3, 5, 8), true, ((mkRat (240089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [102, 106, 115, 112, 7, 60, 104], ⟨areaIndex (3, 4, 5), true, ((mkRat (127637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [102, 106, 115, 112, 109, 86, 105], ⟨areaIndex (3, 5, 9), true, ((mkRat (68119) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [47, 121, 119, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (291663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [47, 121, 119, 8, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (319559) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [47, 121, 119, 8, 47], ⟨areaIndex (3, 4, 5), false, ((mkRat (491889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [47, 104, 12, 118, 44, 45], ⟨areaIndex (0, 2, 6), false, ((mkRat (697683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [124, 36, 115, 12, 5, 113], ⟨areaIndex (2, 4, 6), true, ((mkRat (123763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [124, 36, 115, 12, 7, 121], ⟨areaIndex (3, 4, 6), true, ((mkRat (168027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [124, 36, 115, 12, 109, 33, 122], ⟨areaIndex (3, 6, 9), true, ((mkRat (6611) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [52, 107, 27, 20, 18, 28, 116], ⟨areaIndex (2, 5, 6), true, ((mkRat (104433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [53, 36, 26, 23, 21, 32, 120], ⟨areaIndex (3, 6, 8), true, ((mkRat (346353) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 128, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (145273) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [122, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (161119) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [111, 114, 28, 21, 55], ⟨areaIndex (1, 2, 3), true, ((mkRat (77777) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [29, 21, 34, 134, 51], ⟨areaIndex (2, 3, 8), true, ((mkRat (50923) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [28, 119, 113, 8, 125], ⟨areaIndex (0, 2, 5), true, ((mkRat (52847) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [36, 4, 130, 7, 127, 8, 132], ⟨areaIndex (2, 4, 5), true, ((mkRat (157071) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [134, 119, 28, 1, 18, 7, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (33763) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [119, 20, 36, 0, 12, 138, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (108689) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [21, 136, 9, 18, 3, 28, 43], ⟨areaIndex (2, 5, 8), true, ((mkRat (196307) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 36, 60, 139, 7, 130, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (144299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [141, 8, 139], ⟨areaIndex (0, 3, 6), true, ((mkRat (454677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [36, 12, 139], ⟨areaIndex (0, 4, 5), true, ((mkRat (201689) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [42, 18, 136, 123, 9, 21, 135], ⟨areaIndex (3, 5, 8), true, ((mkRat (9663) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [126, 130, 139, 136, 7, 60, 128], ⟨areaIndex (3, 4, 5), true, ((mkRat (25599) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [126, 130, 139, 136, 133, 86, 129], ⟨areaIndex (3, 5, 9), true, ((mkRat (68617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [47, 145, 143, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (146139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [47, 145, 143, 8, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (319201) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [47, 145, 143, 8, 47], ⟨areaIndex (3, 4, 5), false, ((mkRat (245507) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [47, 128, 12, 142, 44, 45], ⟨areaIndex (0, 2, 6), false, ((mkRat (348467) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [148, 36, 139, 12, 5, 137], ⟨areaIndex (2, 4, 6), true, ((mkRat (6199) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [148, 36, 139, 12, 7, 145], ⟨areaIndex (3, 4, 6), true, ((mkRat (526) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [148, 36, 139, 12, 133, 33, 146], ⟨areaIndex (3, 6, 9), true, ((mkRat (66419) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [52, 131, 27, 20, 18, 28, 140], ⟨areaIndex (2, 5, 6), true, ((mkRat (26151) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [53, 36, 26, 23, 21, 32, 144], ⟨areaIndex (3, 6, 8), true, ((mkRat (173599) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 152, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (90759) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [146, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (161617) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [135, 138, 28, 21, 55], ⟨areaIndex (1, 2, 3), true, ((mkRat (155777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [29, 21, 34, 158, 51], ⟨areaIndex (2, 3, 8), true, ((mkRat (101873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [28, 143, 137, 8, 149], ⟨areaIndex (0, 2, 5), true, ((mkRat (106151) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [36, 4, 154, 7, 151, 8, 156], ⟨areaIndex (2, 4, 5), true, ((mkRat (78687) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [158, 143, 28, 1, 18, 7, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (169061) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [143, 20, 36, 0, 12, 162, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (21757) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [21, 160, 9, 18, 3, 28, 43], ⟨areaIndex (2, 5, 8), true, ((mkRat (49163) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 36, 60, 163, 7, 154, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (28899) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [165, 8, 163], ⟨areaIndex (0, 3, 6), true, ((mkRat (91013) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [36, 12, 163], ⟨areaIndex (0, 4, 5), true, ((mkRat (40357) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [42, 18, 160, 147, 9, 21, 159], ⟨areaIndex (3, 5, 8), true, ((mkRat (241917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [150, 154, 163, 160, 7, 60, 152], ⟨areaIndex (3, 4, 5), true, ((mkRat (25637) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [150, 154, 163, 160, 157, 86, 153], ⟨areaIndex (3, 5, 9), true, ((mkRat (34399) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [47, 169, 167, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (292413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [47, 169, 167, 8, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (319011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [47, 169, 167, 8, 47], ⟨areaIndex (3, 4, 5), false, ((mkRat (245411) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [47, 152, 12, 166, 44, 45], ⟨areaIndex (0, 2, 6), false, ((mkRat (696661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [172, 36, 163, 12, 5, 161], ⟨areaIndex (2, 4, 6), true, ((mkRat (62049) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [172, 36, 163, 12, 7, 169], ⟨areaIndex (3, 4, 6), true, ((mkRat (42119) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [172, 36, 163, 12, 157, 33, 170], ⟨areaIndex (3, 6, 9), true, ((mkRat (6653) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [52, 155, 27, 20, 18, 28, 164], ⟨areaIndex (2, 5, 6), true, ((mkRat (104643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [53, 36, 26, 23, 21, 32, 168], ⟨areaIndex (3, 6, 8), true, ((mkRat (347393) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 176, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (181479) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [170, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (80899) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [159, 162, 28, 21, 55], ⟨areaIndex (1, 2, 3), true, ((mkRat (77917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [29, 21, 34, 182, 51], ⟨areaIndex (2, 3, 8), true, ((mkRat (2547) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [28, 167, 161, 8, 173], ⟨areaIndex (0, 2, 5), true, ((mkRat (53143) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [36, 4, 178, 7, 175, 8, 180], ⟨areaIndex (2, 4, 5), true, ((mkRat (4921) 31250))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [182, 167, 28, 1, 18, 7, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (169119) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [167, 20, 36, 0, 12, 186, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (217613) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [21, 184, 9, 18, 3, 28, 43], ⟨areaIndex (2, 5, 8), true, ((mkRat (98377) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 36, 60, 187, 7, 178, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (7227) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [189, 8, 187], ⟨areaIndex (0, 3, 6), true, ((mkRat (455153) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [36, 12, 187], ⟨areaIndex (0, 4, 5), true, ((mkRat (403613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [42, 18, 184, 171, 9, 21, 183], ⟨areaIndex (3, 5, 8), true, ((mkRat (242017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [174, 178, 187, 184, 7, 60, 176], ⟨areaIndex (3, 4, 5), true, ((mkRat (256489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [174, 178, 187, 184, 181, 86, 177], ⟨areaIndex (3, 5, 9), true, ((mkRat (137719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [47, 193, 191, 8, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (637903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [47, 193, 191, 8, 47], ⟨areaIndex (3, 4, 5), false, ((mkRat (490779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [47, 176, 12, 190, 44, 45], ⟨areaIndex (0, 2, 6), false, ((mkRat (174129) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [195, 36, 187, 12, 5, 185], ⟨areaIndex (2, 4, 6), true, ((mkRat (15517) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [195, 36, 187, 12, 7, 193], ⟨areaIndex (3, 4, 6), true, ((mkRat (42131) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [195, 36, 187, 12, 181, 33, 194], ⟨areaIndex (3, 6, 9), true, ((mkRat (66569) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [52, 179, 27, 20, 18, 28, 188], ⟨areaIndex (2, 5, 6), true, ((mkRat (20931) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [53, 36, 26, 23, 21, 32, 192], ⟨areaIndex (3, 6, 8), true, ((mkRat (347449) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 199, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (181467) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [194, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (323719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [183, 186, 28, 21, 55], ⟨areaIndex (1, 2, 3), true, ((mkRat (155847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [29, 21, 34, 205, 51], ⟨areaIndex (2, 3, 8), true, ((mkRat (101881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [28, 191, 185, 8, 196], ⟨areaIndex (0, 2, 5), true, ((mkRat (53161) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [36, 4, 201, 7, 198, 8, 203], ⟨areaIndex (2, 4, 5), true, ((mkRat (78751) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [205, 191, 28, 1, 18, 7, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (42283) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [191, 20, 36, 0, 12, 209, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (217623) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [21, 207, 9, 18, 3, 28, 43], ⟨areaIndex (2, 5, 8), true, ((mkRat (98391) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 36, 60, 210, 7, 201, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (144553) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [212, 8, 210], ⟨areaIndex (0, 3, 6), true, ((mkRat (56897) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [36, 12, 210], ⟨areaIndex (0, 4, 5), true, ((mkRat (403623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [197, 201, 210, 207, 7, 60, 199], ⟨areaIndex (3, 4, 5), true, ((mkRat (32067) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [197, 201, 210, 207, 204, 86, 200], ⟨areaIndex (3, 5, 9), true, ((mkRat (137763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [47, 215, 214, 8, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (19933) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [47, 215, 214, 8, 47], ⟨areaIndex (3, 4, 5), false, ((mkRat (490769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [47, 199, 12, 213, 44, 45], ⟨areaIndex (0, 2, 6), false, ((mkRat (87059) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [217, 36, 210, 12, 5, 208], ⟨areaIndex (2, 4, 6), true, ((mkRat (124149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [217, 36, 210, 12, 7, 215], ⟨areaIndex (3, 4, 6), true, ((mkRat (5267) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [217, 36, 210, 12, 204, 33, 216], ⟨areaIndex (3, 6, 9), true, ((mkRat (26633) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [52, 202, 27, 20, 18, 28, 211], ⟨areaIndex (2, 5, 6), true, ((mkRat (52329) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 221, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (90731) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [216, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (323763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [206, 209, 28, 21, 55], ⟨areaIndex (1, 2, 3), true, ((mkRat (3117) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [28, 214, 208, 8, 218], ⟨areaIndex (0, 2, 5), true, ((mkRat (26583) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [36, 4, 223, 7, 220, 8, 224], ⟨areaIndex (2, 4, 5), true, ((mkRat (157511) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [226, 214, 28, 1, 18, 7, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (33827) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [214, 20, 36, 0, 12, 229, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (1741) 8000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 36, 60, 230, 7, 223, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (36139) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [231, 8, 230], ⟨areaIndex (0, 3, 6), true, ((mkRat (455181) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [36, 12, 230], ⟨areaIndex (0, 4, 5), true, ((mkRat (3229) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [219, 223, 230, 227, 7, 60, 221], ⟨areaIndex (3, 4, 5), true, ((mkRat (5131) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [219, 223, 230, 227, 225, 86, 222], ⟨areaIndex (3, 5, 9), true, ((mkRat (68889) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [47, 234, 233, 8, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (318921) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [47, 234, 233, 8, 47], ⟨areaIndex (3, 4, 5), false, ((mkRat (490767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [47, 221, 12, 232, 44, 45], ⟨areaIndex (0, 2, 6), false, ((mkRat (696453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [236, 36, 230, 12, 7, 234], ⟨areaIndex (3, 4, 6), true, ((mkRat (168549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [236, 36, 230, 12, 225, 33, 235], ⟨areaIndex (3, 6, 9), true, ((mkRat (5327) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [235, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (161889) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [28, 233, 228, 8, 237], ⟨areaIndex (0, 2, 5), true, ((mkRat (53167) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [238, 223, 230, 242, 7, 60, 239], ⟨areaIndex (3, 4, 5), true, ((mkRat (128277) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [238, 223, 230, 242, 241, 86, 240], ⟨areaIndex (3, 5, 9), true, ((mkRat (137783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [47, 243, 233, 8, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (318919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [245, 36, 230, 12, 7, 243], ⟨areaIndex (3, 4, 6), true, ((mkRat (168551) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [47, 246, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (725841) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [244, 8, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (323783) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 34 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 72 (1, 3, 7) true, [((mkRat (-168041) 500000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 21 (1, 3, 8) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 38 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 24 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 18 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 22 (1, 4, 5) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 39 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 35 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 36 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 233 (0, 4, 5) false, [((mkRat (-3229) 8000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 12 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 20 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 247 (0, 3, 6) true, [((mkRat (725841) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 248 (0, 3, 9) true, [((mkRat (-323783) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (1, 3, 7, 4) [6, 9] false), [((mkRat (-93) 125), []), (-1, [0]), (1, [0, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] false), [((mkRat (-93) 125), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩],
    [⟨0, 2, true, ((mkRat (25337) 250000))⟩,
    ⟨1, 10, false, ((mkRat (880093) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (43743) 100000))⟩,
    ⟨3, 2, false, ((mkRat (126569) 500000))⟩,
    ⟨3, 10, true, ((mkRat (163671) 250000))⟩,
    ⟨3, 11, true, ((mkRat (866411) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (876901) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (917271) 1000000))⟩,
    ⟨6, 4, false, ((mkRat (681663) 1000000))⟩,
    ⟨7, 3, true, ((mkRat (125851) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (853031) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (862517) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (474311) 1000000))⟩,
    ⟨11, 5, true, ((mkRat (26947) 200000))⟩,
    ⟨12, 4, true, ((mkRat (420581) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (155831) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (252949) 500000))⟩,
    ⟨15, 7, false, ((mkRat (211477) 250000))⟩,
    ⟨16, 13, true, ((mkRat (182871) 500000))⟩,
    ⟨17, 1, false, ((mkRat (917271) 1000000))⟩,
    ⟨18, 3, false, ((mkRat (39687) 100000))⟩,
    ⟨19, 9, true, ((mkRat (27349) 62500))⟩,
    ⟨20, 5, false, ((mkRat (357659) 1000000))⟩,
    ⟨21, 12, true, ((mkRat (10419) 25000))⟩,
    ⟨22, 8, true, ((mkRat (387299) 500000))⟩,
    ⟨23, 9, false, ((mkRat (438349) 500000))⟩,
    ⟨0, 2, true, ((mkRat (101387) 1000000))⟩,
    ⟨1, 10, false, ((mkRat (880049) 1000000))⟩,
    ⟨3, 2, false, ((mkRat (63279) 250000))⟩,
    ⟨3, 10, true, ((mkRat (654727) 1000000))⟩,
    ⟨3, 11, true, ((mkRat (866471) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (458601) 500000))⟩,
    ⟨6, 4, false, ((mkRat (681131) 1000000))⟩,
    ⟨7, 3, true, ((mkRat (12619) 100000))⟩,
    ⟨8, 13, false, ((mkRat (106571) 125000))⟩,
    ⟨9, 12, false, ((mkRat (43061) 50000))⟩,
    ⟨10, 6, false, ((mkRat (470747) 1000000))⟩,
    ⟨11, 5, true, ((mkRat (135641) 1000000))⟩,
    ⟨12, 4, true, ((mkRat (420741) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (156839) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (508029) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (168999) 200000))⟩,
    ⟨16, 13, true, ((mkRat (366037) 1000000))⟩,
    ⟨17, 1, false, ((mkRat (458601) 500000))⟩,
    ⟨18, 3, false, ((mkRat (99211) 250000))⟩,
    ⟨19, 9, true, ((mkRat (21883) 50000))⟩,
    ⟨20, 5, false, ((mkRat (357387) 1000000))⟩,
    ⟨21, 12, true, ((mkRat (83531) 200000))⟩,
    ⟨22, 8, true, ((mkRat (387339) 500000))⟩,
    ⟨23, 9, false, ((mkRat (175327) 200000))⟩,
    ⟨1, 10, false, ((mkRat (880039) 1000000))⟩,
    ⟨6, 4, false, ((mkRat (340083) 500000))⟩,
    ⟨7, 3, true, ((mkRat (31731) 250000))⟩,
    ⟨8, 13, false, ((mkRat (2131) 2500))⟩,
    ⟨9, 12, false, ((mkRat (430589) 500000))⟩,
    ⟨10, 6, false, ((mkRat (117257) 250000))⟩,
    ⟨11, 5, true, ((mkRat (135657) 1000000))⟩,
    ⟨12, 4, true, ((mkRat (420843) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (157481) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (509047) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (10557) 12500))⟩,
    ⟨16, 13, true, ((mkRat (366127) 1000000))⟩,
    ⟨20, 5, false, ((mkRat (178521) 500000))⟩,
    ⟨21, 12, true, ((mkRat (209041) 500000))⟩,
    ⟨22, 8, true, ((mkRat (24209) 31250))⟩,
    ⟨23, 9, false, ((mkRat (876513) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (101387) 1000000), (mkRat (63279) 250000)), ((mkRat (31731) 250000), (mkRat (99211) 250000)), ((mkRat (420843) 1000000), (mkRat (340083) 500000)), ((mkRat (135657) 1000000), (mkRat (178521) 500000)), ((mkRat (157481) 1000000), (mkRat (117257) 250000)), ((mkRat (509047) 1000000), (mkRat (10557) 12500)), ((mkRat (24209) 31250), 1), ((mkRat (21883) 50000), (mkRat (876513) 1000000)), ((mkRat (654727) 1000000), (mkRat (880039) 1000000)), ((mkRat (866471) 1000000), 1), ((mkRat (209041) 500000), (mkRat (430589) 500000)), ((mkRat (366127) 1000000), (mkRat (2131) 2500))]⟩⟩

def bittt_node_rpmmpmmppmmmpmpEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-24395531797) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-18518633669) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-49882609) 625000000)),
    .box (0, 5, 8) true ((mkRat (-10087474083) 200000000000)),
    .box (1, 3, 5) false ((mkRat (33058606879) 500000000000)),
    .box (1, 5, 7) true ((mkRat (-10835445833) 125000000000)),
    .box (1, 5, 8) true ((mkRat (-293198713519) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (33645578489) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-2125060057) 125000000000)),
    .box (2, 5, 8) false ((mkRat (508837663) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-75786209) 1000000000)),
    .box (2, 6, 8) false ((mkRat (-40440827233) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-32100372731) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-156429107241) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (6409739313) 100000000000)),
    .box (3, 6, 8) false ((mkRat (-474471433) 3906250000)),
    .box (4, 5, 7) true ((mkRat (-5225908067) 62500000000)),
    .box (4, 6, 7) true ((mkRat (114612909) 1250000000)),
    .box (5, 6, 7) false ((mkRat (-2875549909) 100000000000)),
    .box (5, 6, 8) false ((mkRat (-457060619) 100000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(3, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(3, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .capacity ⟨(1, 4, 8), [], 6, ((1, 6, 8), true)⟩ false ((mkRat (61850306199) 250000000000)),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false)], ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (146032521) 500000000))),
    (.floor (0, 1, 8) false, ((mkRat (227190269) 500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 2, 5) true, ((mkRat (47072979) 500000000))),
    (.floor (0, 3, 4) true, ((mkRat (56222027131) 62500000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (34894128069) 125000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (75227085587) 500000000000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (210314877201) 250000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (458601) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (29019812679) 125000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (458601) 500000))),
    (.cap (0, 2, 5) true .box, ((mkRat (81869909121) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (246782889103) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (24936553367) 31250000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (165736967733) 250000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (135293728343) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (387563) 500000))),
    (.cap (1, 3, 8) true .box, ((mkRat (827522551907) 1000000000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (107426466373) 250000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (516326945771) 1000000000000)))], #[⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [12, 2, 14, 0, 28], ⟨areaIndex (1, 3, 5), true, ((mkRat (64477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [15, 8, 41, 7, 29], ⟨areaIndex (3, 4, 5), true, ((mkRat (154761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 7, 24, 4, 34], ⟨areaIndex (2, 3, 4), true, ((mkRat (27471) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [23, 17, 26, 12, 37], ⟨areaIndex (2, 3, 8), true, ((mkRat (50659) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [42, 11, 27, 7, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (147901) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [13, 8, 18, 4, 14, 7, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (147789) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [12, 10, 22, 1, 14, 7, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (146431) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [10, 16, 27, 0, 11, 47, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (96199) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 18, 43, 2, 7, 14, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (163237) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [17, 6, 9, 14, 3, 22, 29], ⟨areaIndex (2, 5, 8), true, ((mkRat (7507) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 11, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (189199) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [45, 16, 19], ⟨areaIndex (1, 3, 4), true, ((mkRat (333901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [28, 14, 6, 2, 7, 52, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (24361) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [28, 14, 6, 2, 9, 17, 44], ⟨areaIndex (3, 5, 8), true, ((mkRat (46633) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [33, 53, 51, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (101033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [33, 53, 51, 8, 33], ⟨areaIndex (0, 4, 5), false, ((mkRat (325261) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [56, 27, 48, 11, 31, 32], ⟨areaIndex (0, 2, 6), false, ((mkRat (701769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [56, 27, 48, 11, 5, 46], ⟨areaIndex (2, 4, 6), true, ((mkRat (120343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [56, 27, 48, 11, 7, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (40857) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [56, 27, 48, 11, 9, 25, 54], ⟨areaIndex (3, 6, 8), true, ((mkRat (312603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [38, 60, 21, 16, 14, 22, 50], ⟨areaIndex (2, 5, 6), true, ((mkRat (103639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [39, 27, 20, 19, 17, 25, 54], ⟨areaIndex (3, 6, 8), true, ((mkRat (171411) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [33, 59, 11], ⟨areaIndex (0, 3, 6), false, ((mkRat (45669) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [44, 49, 22, 17, 40], ⟨areaIndex (1, 2, 3), true, ((mkRat (157033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [23, 17, 26, 64, 37], ⟨areaIndex (2, 3, 8), true, ((mkRat (102107) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [27, 4, 61, 7, 58, 8, 63], ⟨areaIndex (2, 4, 5), true, ((mkRat (7737) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [64, 51, 22, 1, 14, 7, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (6617) 40000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [51, 16, 27, 0, 11, 67, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (212717) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [17, 55, 9, 14, 3, 22, 29], ⟨areaIndex (2, 5, 8), true, ((mkRat (96443) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 11, 68], ⟨areaIndex (0, 4, 5), true, ((mkRat (398717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [28, 14, 55, 2, 9, 17, 65], ⟨areaIndex (3, 5, 8), true, ((mkRat (7457) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [57, 61, 68, 55, 7, 43, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (253671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [33, 72, 70, 8, 33], ⟨areaIndex (0, 4, 5), false, ((mkRat (640461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [33, 72, 70, 8, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (99083) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [73, 27, 68, 11, 31, 32], ⟨areaIndex (0, 2, 6), false, ((mkRat (139677) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [73, 27, 68, 11, 5, 66], ⟨areaIndex (2, 4, 6), true, ((mkRat (123243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [73, 27, 68, 11, 7, 72], ⟨areaIndex (3, 4, 6), true, ((mkRat (167457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [38, 62, 21, 16, 14, 22, 69], ⟨areaIndex (2, 5, 6), true, ((mkRat (4169) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [39, 27, 20, 19, 17, 25, 71], ⟨areaIndex (3, 6, 8), true, ((mkRat (172959) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [33, 77, 11], ⟨areaIndex (0, 3, 6), false, ((mkRat (29067) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [65, 67, 22, 17, 40], ⟨areaIndex (1, 2, 3), true, ((mkRat (39429) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [23, 17, 26, 81, 37], ⟨areaIndex (2, 3, 8), true, ((mkRat (102189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [22, 70, 66, 8, 74], ⟨areaIndex (0, 2, 5), true, ((mkRat (20779) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [27, 4, 78, 7, 76, 8, 80], ⟨areaIndex (2, 4, 5), true, ((mkRat (31339) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [81, 70, 22, 1, 14, 7, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (423) 2500))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [70, 16, 27, 0, 11, 85, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (108429) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [17, 83, 9, 14, 3, 22, 29], ⟨areaIndex (2, 5, 8), true, ((mkRat (48763) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 27, 43, 86, 7, 78, 31], ⟨areaIndex (3, 5, 6), true, ((mkRat (36031) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [88, 8, 86], ⟨areaIndex (0, 3, 6), true, ((mkRat (226991) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 11, 86], ⟨areaIndex (0, 4, 5), true, ((mkRat (201429) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [28, 14, 83, 2, 9, 17, 82], ⟨areaIndex (3, 5, 8), true, ((mkRat (240701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [75, 78, 86, 83, 7, 43, 77], ⟨areaIndex (3, 4, 5), true, ((mkRat (255581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [33, 92, 90, 8, 33], ⟨areaIndex (0, 4, 5), false, ((mkRat (638551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [33, 92, 90, 8, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (245637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [33, 77, 11, 89, 30, 31], ⟨areaIndex (0, 2, 6), false, ((mkRat (697069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [93, 27, 86, 11, 5, 84], ⟨areaIndex (2, 4, 6), true, ((mkRat (123897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [93, 27, 86, 11, 7, 92], ⟨areaIndex (3, 4, 6), true, ((mkRat (42059) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [38, 79, 21, 16, 14, 22, 87], ⟨areaIndex (2, 5, 6), true, ((mkRat (26117) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [39, 27, 20, 19, 17, 25, 91], ⟨areaIndex (3, 6, 8), true, ((mkRat (43387) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [33, 97, 11], ⟨areaIndex (0, 3, 6), false, ((mkRat (90737) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [82, 85, 22, 17, 40], ⟨areaIndex (1, 2, 3), true, ((mkRat (158489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [23, 17, 26, 101, 37], ⟨areaIndex (2, 3, 8), true, ((mkRat (51141) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [22, 90, 84, 8, 94], ⟨areaIndex (0, 2, 5), true, ((mkRat (4237) 40000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [27, 4, 98, 7, 96, 8, 100], ⟨areaIndex (2, 4, 5), true, ((mkRat (2457) 15625))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [101, 90, 22, 1, 14, 7, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (42563) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [90, 16, 27, 0, 11, 105, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (871) 4000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [17, 103, 9, 14, 3, 22, 29], ⟨areaIndex (2, 5, 8), true, ((mkRat (49147) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 27, 43, 106, 7, 98, 31], ⟨areaIndex (3, 5, 6), true, ((mkRat (9031) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [108, 8, 106], ⟨areaIndex (0, 3, 6), true, ((mkRat (227623) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 11, 106], ⟨areaIndex (0, 4, 5), true, ((mkRat (323) 800))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [28, 14, 103, 2, 9, 17, 102], ⟨areaIndex (3, 5, 8), true, ((mkRat (1211) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [95, 98, 106, 103, 7, 43, 97], ⟨areaIndex (3, 4, 5), true, ((mkRat (64069) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [33, 112, 110, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (292617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [33, 112, 110, 8, 33], ⟨areaIndex (0, 4, 5), false, ((mkRat (19933) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [33, 112, 110, 8, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (245191) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [33, 97, 11, 109, 30, 31], ⟨areaIndex (0, 2, 6), false, ((mkRat (139269) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [114, 27, 106, 11, 5, 104], ⟨areaIndex (2, 4, 6), true, ((mkRat (7757) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [114, 27, 106, 11, 7, 112], ⟨areaIndex (3, 4, 6), true, ((mkRat (4213) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [38, 99, 21, 16, 14, 22, 107], ⟨areaIndex (2, 5, 6), true, ((mkRat (104641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [39, 27, 20, 19, 17, 25, 111], ⟨areaIndex (3, 6, 8), true, ((mkRat (173973) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [33, 118, 11], ⟨areaIndex (0, 3, 6), false, ((mkRat (181403) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [102, 105, 22, 17, 40], ⟨areaIndex (1, 2, 3), true, ((mkRat (19841) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [23, 17, 26, 122, 37], ⟨areaIndex (2, 3, 8), true, ((mkRat (10231) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [22, 110, 104, 8, 115], ⟨areaIndex (0, 2, 5), true, ((mkRat (13299) 125000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [27, 4, 119, 7, 117, 8, 121], ⟨areaIndex (2, 4, 5), true, ((mkRat (157551) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [122, 110, 22, 1, 14, 7, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (170511) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [110, 16, 27, 0, 11, 126, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (54487) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [17, 124, 9, 14, 3, 22, 29], ⟨areaIndex (2, 5, 8), true, ((mkRat (196941) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 27, 43, 127, 7, 119, 31], ⟨areaIndex (3, 5, 6), true, ((mkRat (28939) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [129, 8, 127], ⟨areaIndex (0, 3, 6), true, ((mkRat (455643) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 11, 127], ⟨areaIndex (0, 4, 5), true, ((mkRat (100987) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [28, 14, 124, 113, 9, 17, 123], ⟨areaIndex (3, 5, 8), true, ((mkRat (4851) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [116, 119, 127, 124, 7, 43, 118], ⟨areaIndex (3, 4, 5), true, ((mkRat (256653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [33, 133, 131, 8, 33], ⟨areaIndex (0, 4, 5), false, ((mkRat (637479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [33, 133, 131, 8, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (61273) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [33, 118, 11, 130, 30, 31], ⟨areaIndex (0, 2, 6), false, ((mkRat (696081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [134, 27, 127, 11, 5, 125], ⟨areaIndex (2, 4, 6), true, ((mkRat (12423) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [134, 27, 127, 11, 7, 133], ⟨areaIndex (3, 4, 6), true, ((mkRat (6747) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [38, 120, 21, 16, 14, 22, 128], ⟨areaIndex (2, 5, 6), true, ((mkRat (104681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [39, 27, 20, 19, 17, 25, 132], ⟨areaIndex (3, 6, 8), true, ((mkRat (21759) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [33, 138, 11], ⟨areaIndex (0, 3, 6), false, ((mkRat (725457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [123, 126, 22, 17, 40], ⟨areaIndex (1, 2, 3), true, ((mkRat (39697) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [23, 17, 26, 142, 37], ⟨areaIndex (2, 3, 8), true, ((mkRat (102317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [22, 131, 125, 8, 135], ⟨areaIndex (0, 2, 5), true, ((mkRat (10653) 100000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [27, 4, 139, 7, 137, 8, 141], ⟨areaIndex (2, 4, 5), true, ((mkRat (3153) 20000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [142, 131, 22, 1, 14, 7, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (42643) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [131, 16, 27, 0, 11, 146, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (217993) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [17, 144, 9, 14, 3, 22, 29], ⟨areaIndex (2, 5, 8), true, ((mkRat (98523) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 27, 43, 147, 7, 139, 31], ⟨areaIndex (3, 5, 6), true, ((mkRat (144741) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [149, 8, 147], ⟨areaIndex (0, 3, 6), true, ((mkRat (227867) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 11, 147], ⟨areaIndex (0, 4, 5), true, ((mkRat (403993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [136, 139, 147, 144, 7, 43, 138], ⟨areaIndex (3, 4, 5), true, ((mkRat (64193) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [33, 152, 151, 8, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (292787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [33, 152, 151, 8, 33], ⟨areaIndex (0, 4, 5), false, ((mkRat (7967) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [33, 152, 151, 8, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (490139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [33, 138, 11, 150, 30, 31], ⟨areaIndex (0, 2, 6), false, ((mkRat (695937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [154, 27, 147, 11, 5, 145], ⟨areaIndex (2, 4, 6), true, ((mkRat (124267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [154, 27, 147, 11, 7, 152], ⟨areaIndex (3, 4, 6), true, ((mkRat (42181) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [38, 140, 21, 16, 14, 22, 148], ⟨areaIndex (2, 5, 6), true, ((mkRat (104693) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [33, 158, 11], ⟨areaIndex (0, 3, 6), false, ((mkRat (22669) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [143, 146, 22, 17, 40], ⟨areaIndex (1, 2, 3), true, ((mkRat (158803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [23, 17, 26, 161, 37], ⟨areaIndex (2, 3, 8), true, ((mkRat (102319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [22, 151, 145, 8, 155], ⟨areaIndex (0, 2, 5), true, ((mkRat (106567) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [27, 4, 159, 7, 157, 8, 160], ⟨areaIndex (2, 4, 5), true, ((mkRat (1971) 12500))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [161, 151, 22, 1, 14, 7, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (85293) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [151, 16, 27, 0, 11, 165, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (218003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 11, 166], ⟨areaIndex (0, 4, 5), true, ((mkRat (404003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 8, false⟩, [28, 14, 163, 153, 9, 17, 162], ⟨areaIndex (3, 5, 8), true, ((mkRat (242679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [156, 159, 166, 163, 7, 43, 158], ⟨areaIndex (3, 4, 5), true, ((mkRat (256819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [33, 169, 167, 8, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (490129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 8, false⟩, [39, 27, 20, 19, 17, 25, 168], ⟨areaIndex (3, 6, 8), true, ((mkRat (348217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [162, 165, 22, 17, 40], ⟨areaIndex (1, 2, 3), true, ((mkRat (79403) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [22, 167, 164, 8, 170], ⟨areaIndex (0, 2, 5), true, ((mkRat (106577) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [172, 167, 22, 1, 14, 7, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (170589) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [167, 16, 27, 0, 11, 174, 36], ⟨areaIndex (0, 5, 6), true, ((mkRat (43601) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [17, 173, 9, 14, 3, 22, 29], ⟨areaIndex (2, 5, 8), true, ((mkRat (197081) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [27, 11, 175], ⟨areaIndex (0, 4, 5), true, ((mkRat (80801) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [38, 171, 21, 16, 14, 22, 176], ⟨areaIndex (2, 5, 6), true, ((mkRat (104697) 1000000))⟩⟩]⟩, .unit ⟨[.physical ⟨.order, [(1, [0]), (-1, [1])]⟩,
    .endpoint 0 true,
    .endpoint 1 false,
    .endpoint 2 true,
    .endpoint 4 true,
    .endpoint 5 false,
    .endpoint 6 false,
    .endpoint 7 true,
    .physical ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    .physical ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    .endpoint 2 false,
    .endpoint 5 true,
    .endpoint 7 false,
    .physical ⟨.endpoint 177 (0, 4, 5) false, [((mkRat (-80801) 200000), []), (-1, [3, 5]), (1, [4])]⟩,
    .physical ⟨.endpoint 11 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    .endpoint 4 false,
    .physical ⟨.endpoint 175 (0, 5, 6) true, [((mkRat (-43601) 200000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    .endpoint 3 false,
    .physical ⟨.endpoint 14 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    .endpoint 0 false,
    .physical ⟨.endpoint 16 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    .physical ⟨.endpoint 19 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    .physical ⟨.endpoint 22 (2, 3, 5) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    .endpoint 1 true,
    .endpoint 3 true,
    .physical ⟨.endpoint 178 (2, 5, 6) false, [((mkRat (-104697) 1000000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    .physical ⟨.endpoint 27 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    .endpoint 6 true], [(20, [0]), (2, [0, 1]), (2, [0, 2]), (26, [0, 3]), (5, [0, 4]), (175, [0, 5]), (7, [0, 6]), (3, [0, 7]), (38, [8, 1]), (43, [8, 4]), (29, [8, 5]), (74, [8, 7]), (79, [9, 10]), (24, [9, 11]), (27, [9, 12]), (6, [13, 3]), (327, [14]), (5, [14, 2]), (26, [14, 3]), (122, [14, 15]), (241, [14, 5]), (45, [16, 17]), (126, [18]), (145, [18, 19]), (4, [18, 2]), (134, [18, 10]), (6, [18, 15]), (24, [18, 11]), (294, [20]), (20, [20, 3]), (10, [20, 17]), (206, [20, 4]), (11, [20, 5]), (78, [21, 11]), (526, [22]), (197, [22, 1]), (4, [22, 23]), (48, [22, 10]), (45, [22, 24]), (51, [22, 4]), (24, [22, 5]), (6, [25, 17]), (1000, [26]), (79, [26, 1]), (7, [26, 10]), (8, [19, 19, 15]), (2, [1, 3, 17]), (1, [19, 10, 6]), (1, [1, 17, 6]), (7, [1, 17, 7]), (14, [1, 4, 6]), (2, [2, 3, 10]), (1, [2, 10, 17]), (2, [2, 10, 15]), (8, [23, 10, 11]), (1, [23, 17, 5]), (5, [3, 10, 4]), (1, [3, 10, 6]), (1, [10, 17, 11]), (2, [10, 15, 12]), (8, [17, 4, 7]), (3, [17, 11, 27]), (12, [24, 11, 12]), (3, [17, 11, 7])]⟩⟩

def bittt_node_rpmmpmmppmmmpmpStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (123587) 200000)), ((mkRat (187033) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))]

def bittt_node_rpmmpmmppmmmpmpStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmmpmmppmmmpmpStage0SignData1 : List SignStep := (bittt_node_rpmmpmmppmmmpmpStage0.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmpmpStage0Facts1 : List SFact := bittt_node_rpmmpmmppmmmpmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmpStage0Facts0
theorem bittt_node_rpmmpmmppmmmpmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts0 bittt_node_rpmmpmmppmmmpmpStage0SignData1 = some bittt_node_rpmmpmmppmmmpmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0SignData2 : List SignStep := (bittt_node_rpmmpmmppmmmpmpStage0.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmpmpStage0Facts2 : List SFact := bittt_node_rpmmpmmppmmmpmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmpStage0Facts1
theorem bittt_node_rpmmpmmppmmmpmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts1 bittt_node_rpmmpmmppmmmpmpStage0SignData2 = some bittt_node_rpmmpmmppmmmpmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0SignData3 : List SignStep := (bittt_node_rpmmpmmppmmmpmpStage0.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmpmpStage0Facts3 : List SFact := bittt_node_rpmmpmmppmmmpmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmpStage0Facts2
theorem bittt_node_rpmmpmmppmmmpmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts2 bittt_node_rpmmpmmppmmmpmpStage0SignData3 = some bittt_node_rpmmpmmppmmmpmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0SignData4 : List SignStep := (bittt_node_rpmmpmmppmmmpmpStage0.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmpmpStage0Facts4 : List SFact := bittt_node_rpmmpmmppmmmpmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmpStage0Facts3
theorem bittt_node_rpmmpmmppmmmpmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts3 bittt_node_rpmmpmmppmmmpmpStage0SignData4 = some bittt_node_rpmmpmmppmmmpmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0SignData5 : List SignStep := (bittt_node_rpmmpmmppmmmpmpStage0.signs.drop 32).take 6
def bittt_node_rpmmpmmppmmmpmpStage0Facts5 : List SFact := bittt_node_rpmmpmmppmmmpmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmpStage0Facts4
theorem bittt_node_rpmmpmmppmmmpmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts4 bittt_node_rpmmpmmppmmmpmpStage0SignData5 = some bittt_node_rpmmpmmppmmmpmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts0 bittt_node_rpmmpmmppmmmpmpStage0.signs = some bittt_node_rpmmpmmppmmmpmpStage0Facts5 := by
  let chunks := bittt_node_rpmmpmmppmmmpmpStage0SignData1 ++ (bittt_node_rpmmpmmppmmmpmpStage0SignData2 ++ (bittt_node_rpmmpmmppmmmpmpStage0SignData3 ++ (bittt_node_rpmmpmmppmmmpmpStage0SignData4 ++ (bittt_node_rpmmpmmppmmmpmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmpmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts0 steps = some bittt_node_rpmmpmmppmmmpmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmpmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmpStage0Signs4_checked (bittt_node_rpmmpmmppmmmpmpStage0Signs5_checked)))))

theorem bittt_node_rpmmpmmppmmmpmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Seeds5_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Seeds6_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Seeds7_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage0.area.seeds (56,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Seeds_checked : bittt_node_rpmmpmmppmmmpmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmpStage0Seeds0_checked, bittt_node_rpmmpmmppmmmpmpStage0Seeds1_checked, bittt_node_rpmmpmmppmmmpmpStage0Seeds2_checked, bittt_node_rpmmpmmppmmmpmpStage0Seeds3_checked, bittt_node_rpmmpmmppmmmpmpStage0Seeds4_checked, bittt_node_rpmmpmmppmmmpmpStage0Seeds5_checked, bittt_node_rpmmpmmppmmmpmpStage0Seeds6_checked, bittt_node_rpmmpmmppmmmpmpStage0Seeds7_checked]

def bittt_node_rpmmpmmppmmmpmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (118428671) 500000000))⟩,
    ⟨18, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨25, false, ((mkRat (96423) 250000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (101769149) 125000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨134, false, ((mkRat (124226149) 226750000))⟩,
    ⟨137, false, ((mkRat (19729) 25000))⟩,
    ⟨138, false, ((mkRat (418087277) 500000000))⟩,
    ⟨147, false, ((mkRat (96157317857) 226750000000))⟩,
    ⟨158, false, ((mkRat (19302852751) 25000000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨457, false, ((mkRat (9557524661) 12500000000))⟩,
    ⟨16, true, ((mkRat (26719) 200000))⟩,
    ⟨123, true, ((mkRat (134079) 1000000))⟩,
    ⟨139, true, ((mkRat (1149) 8000))⟩,
    ⟨234, true, ((mkRat (319) 2500))⟩,
    ⟨238, true, ((mkRat (48793) 500000))⟩,
    ⟨245, true, ((mkRat (129833) 1000000))⟩,
    ⟨135, true, ((mkRat (30999) 250000))⟩,
    ⟨56, true, ((mkRat (93109) 500000))⟩,
    ⟨69, true, ((mkRat (6469) 62500))⟩,
    ⟨135, true, ((mkRat (134109) 1000000))⟩,
    ⟨258, true, ((mkRat (155031) 1000000))⟩,
    ⟨358, true, ((mkRat (152197) 1000000))⟩,
    ⟨346, true, ((mkRat (29519) 250000))⟩,
    ⟨356, true, ((mkRat (110349) 1000000))⟩,
    ⟨18, true, ((mkRat (53157) 125000))⟩,
    ⟨36, false, ((mkRat (31211) 40000))⟩,
    ⟨36, true, ((mkRat (389567) 1000000))⟩,
    ⟨45, true, ((mkRat (186109) 500000))⟩,
    ⟨49, true, ((mkRat (9047) 31250))⟩,
    ⟨134, true, ((mkRat (76019) 250000))⟩,
    ⟨137, true, ((mkRat (79983) 250000))⟩,
    ⟨345, true, ((mkRat (52521) 250000))⟩,
    ⟨356, true, ((mkRat (6029) 50000))⟩,
    ⟨358, true, ((mkRat (208519) 1000000))⟩,
    ⟨359, true, ((mkRat (29287) 250000))⟩,
    ⟨15, true, ((mkRat (269297) 1000000))⟩,
    ⟨25, true, ((mkRat (100023) 1000000))⟩,
    ⟨45, false, ((mkRat (688267) 1000000))⟩,
    ⟨145, false, ((mkRat (465641) 1000000))⟩,
    ⟨459, true, ((mkRat (61683) 500000))⟩,
    ⟨26, false, ((mkRat (48867) 62500))⟩,
    ⟨346, true, ((mkRat (70813) 500000))⟩,
    ⟨368, true, ((mkRat (293187) 1000000))⟩,
    ⟨369, true, ((mkRat (24279) 200000))⟩,
    ⟨256, true, ((mkRat (99899) 1000000))⟩,
    ⟨236, true, ((mkRat (54057) 500000))⟩,
    ⟨368, true, ((mkRat (159779) 500000))⟩,
    ⟨239, true, ((mkRat (12151) 125000))⟩,
    ⟨39, true, ((mkRat (75787) 250000))⟩,
    ⟨123, true, ((mkRat (27477) 200000))⟩,
    ⟨238, true, ((mkRat (12247) 125000))⟩,
    ⟨135, true, ((mkRat (5509) 40000))⟩,
    ⟨56, true, ((mkRat (51093) 250000))⟩,
    ⟨135, true, ((mkRat (17281) 125000))⟩,
    ⟨258, true, ((mkRat (86753) 500000))⟩,
    ⟨36, true, ((mkRat (13061) 31250))⟩,
    ⟨45, true, ((mkRat (97593) 250000))⟩,
    ⟨356, true, ((mkRat (12729) 100000))⟩,
    ⟨358, true, ((mkRat (106511) 500000))⟩,
    ⟨345, true, ((mkRat (27521) 125000))⟩,
    ⟨359, true, ((mkRat (63307) 500000))⟩,
    ⟨15, true, ((mkRat (141003) 500000))⟩,
    ⟨25, true, ((mkRat (50863) 500000))⟩,
    ⟨45, false, ((mkRat (678183) 1000000))⟩,
    ⟨145, false, ((mkRat (464161) 1000000))⟩,
    ⟨358, false, ((mkRat (560467) 1000000))⟩,
    ⟨26, false, ((mkRat (778629) 1000000))⟩,
    ⟨346, true, ((mkRat (29023) 200000))⟩,
    ⟨369, true, ((mkRat (126427) 1000000))⟩,
    ⟨256, true, ((mkRat (101953) 1000000))⟩,
    ⟨236, true, ((mkRat (4353) 40000))⟩,
    ⟨368, true, ((mkRat (32261) 100000))⟩,
    ⟨39, true, ((mkRat (156307) 500000))⟩,
    ⟨123, true, ((mkRat (34831) 250000))⟩,
    ⟨238, true, ((mkRat (24551) 250000))⟩,
    ⟨135, true, ((mkRat (8811) 62500))⟩,
    ⟨56, true, ((mkRat (104003) 500000))⟩,
    ⟨258, true, ((mkRat (5459) 31250))⟩,
    ⟨36, true, ((mkRat (53537) 125000))⟩,
    ⟨45, true, ((mkRat (197003) 500000))⟩,
    ⟨356, true, ((mkRat (25729) 200000))⟩,
    ⟨358, true, ((mkRat (10711) 50000))⟩,
    ⟨345, true, ((mkRat (111457) 500000))⟩,
    ⟨359, true, ((mkRat (12923) 100000))⟩,
    ⟨15, true, ((mkRat (5691) 20000))⟩,
    ⟨25, true, ((mkRat (102067) 1000000))⟩,
    ⟨45, false, ((mkRat (675437) 1000000))⟩,
    ⟨145, false, ((mkRat (231879) 500000))⟩,
    ⟨358, false, ((mkRat (278469) 500000))⟩,
    ⟨26, false, ((mkRat (777729) 1000000))⟩,
    ⟨346, true, ((mkRat (146083) 1000000))⟩,
    ⟨369, true, ((mkRat (64113) 500000))⟩,
    ⟨256, true, ((mkRat (20417) 200000))⟩,
    ⟨236, true, ((mkRat (27307) 250000))⟩,
    ⟨368, true, ((mkRat (323423) 1000000))⟩,
    ⟨39, true, ((mkRat (31523) 100000))⟩,
    ⟨123, true, ((mkRat (28149) 200000))⟩,
    ⟨238, true, ((mkRat (24593) 250000))⟩,
    ⟨135, true, ((mkRat (71021) 500000))⟩,
    ⟨56, true, ((mkRat (52201) 250000))⟩,
    ⟨258, true, ((mkRat (6997) 40000))⟩,
    ⟨36, true, ((mkRat (430449) 1000000))⟩,
    ⟨45, true, ((mkRat (98701) 250000))⟩,
    ⟨356, true, ((mkRat (129) 1000))⟩,
    ⟨358, true, ((mkRat (214559) 1000000))⟩,
    ⟨345, true, ((mkRat (2791) 12500))⟩,
    ⟨359, true, ((mkRat (16237) 125000))⟩,
    ⟨15, true, ((mkRat (71277) 250000))⟩,
    ⟨25, true, ((mkRat (51071) 500000))⟩,
    ⟨45, false, ((mkRat (675071) 1000000))⟩,
    ⟨145, false, ((mkRat (92741) 200000))⟩,
    ⟨358, false, ((mkRat (556163) 1000000))⟩,
    ⟨26, false, ((mkRat (97201) 125000))⟩,
    ⟨346, true, ((mkRat (146213) 1000000))⟩,
    ⟨369, true, ((mkRat (64349) 500000))⟩,
    ⟨256, true, ((mkRat (102111) 1000000))⟩,
    ⟨236, true, ((mkRat (54757) 500000))⟩,
    ⟨368, true, ((mkRat (323639) 1000000))⟩,
    ⟨39, true, ((mkRat (39487) 125000))⟩,
    ⟨123, true, ((mkRat (35293) 250000))⟩,
    ⟨238, true, ((mkRat (49211) 500000))⟩,
    ⟨135, true, ((mkRat (142323) 1000000))⟩,
    ⟨56, true, ((mkRat (208987) 1000000))⟩,
    ⟨258, true, ((mkRat (174977) 1000000))⟩,
    ⟨36, true, ((mkRat (430987) 1000000))⟩,
    ⟨45, true, ((mkRat (394987) 1000000))⟩,
    ⟨356, true, ((mkRat (129141) 1000000))⟩,
    ⟨358, true, ((mkRat (53661) 250000))⟩,
    ⟨345, true, ((mkRat (111669) 500000))⟩,
    ⟨359, true, ((mkRat (130061) 1000000))⟩,
    ⟨15, true, ((mkRat (71309) 250000))⟩,
    ⟨25, true, ((mkRat (102159) 1000000))⟩,
    ⟨45, false, ((mkRat (675013) 1000000))⟩,
    ⟨145, false, ((mkRat (28981) 62500))⟩,
    ⟨358, false, ((mkRat (277993) 500000))⟩,
    ⟨26, false, ((mkRat (777589) 1000000))⟩,
    ⟨346, true, ((mkRat (146233) 1000000))⟩,
    ⟨369, true, ((mkRat (25763) 200000))⟩,
    ⟨256, true, ((mkRat (102117) 1000000))⟩,
    ⟨236, true, ((mkRat (137) 1250))⟩,
    ⟨368, true, ((mkRat (80923) 250000))⟩,
    ⟨39, true, ((mkRat (316061) 1000000))⟩,
    ⟨123, true, ((mkRat (883) 6250))⟩,
    ⟨238, true, ((mkRat (19687) 200000))⟩,
    ⟨135, true, ((mkRat (17799) 125000))⟩,
    ⟨56, true, ((mkRat (20903) 100000))⟩,
    ⟨258, true, ((mkRat (174989) 1000000))⟩,
    ⟨36, true, ((mkRat (431171) 1000000))⟩,
    ⟨45, true, ((mkRat (39503) 100000))⟩,
    ⟨356, true, ((mkRat (4037) 31250))⟩,
    ⟨358, true, ((mkRat (26833) 125000))⟩,
    ⟨345, true, ((mkRat (55837) 250000))⟩,
    ⟨359, true, ((mkRat (130101) 1000000))⟩,
    ⟨15, true, ((mkRat (285267) 1000000))⟩,
    ⟨25, true, ((mkRat (102163) 1000000))⟩,
    ⟨45, false, ((mkRat (675003) 1000000))⟩,
    ⟨145, false, ((mkRat (92739) 200000))⟩,
    ⟨358, false, ((mkRat (69493) 125000))⟩,
    ⟨26, false, ((mkRat (388793) 500000))⟩,
    ⟨346, true, ((mkRat (146237) 1000000))⟩,
    ⟨369, true, ((mkRat (32211) 250000))⟩,
    ⟨256, true, ((mkRat (51059) 500000))⟩,
    ⟨236, true, ((mkRat (54811) 500000))⟩,
    ⟨368, true, ((mkRat (40463) 125000))⟩,
    ⟨39, true, ((mkRat (316101) 1000000))⟩,
    ⟨123, true, ((mkRat (70653) 500000))⟩,
    ⟨238, true, ((mkRat (49219) 500000))⟩,
    ⟨135, true, ((mkRat (17801) 125000))⟩,
    ⟨56, true, ((mkRat (2613) 12500))⟩,
    ⟨258, true, ((mkRat (174991) 1000000))⟩,
    ⟨36, true, ((mkRat (53903) 125000))⟩,
    ⟨45, true, ((mkRat (2469) 6250))⟩,
    ⟨356, true, ((mkRat (32299) 250000))⟩,
    ⟨345, true, ((mkRat (4467) 20000))⟩,
    ⟨359, true, ((mkRat (130111) 1000000))⟩,
    ⟨15, true, ((mkRat (142637) 500000))⟩,
    ⟨25, true, ((mkRat (25541) 250000))⟩,
    ⟨45, false, ((mkRat (675001) 1000000))⟩,
    ⟨358, false, ((mkRat (277967) 500000))⟩,
    ⟨26, false, ((mkRat (155517) 200000))⟩,
    ⟨346, true, ((mkRat (73119) 500000))⟩,
    ⟨369, true, ((mkRat (128851) 1000000))⟩,
    ⟨256, true, ((mkRat (102119) 1000000))⟩,
    ⟨236, true, ((mkRat (109627) 1000000))⟩,
    ⟨39, true, ((mkRat (316111) 1000000))⟩,
    ⟨123, true, ((mkRat (2208) 15625))⟩,
    ⟨135, true, ((mkRat (35603) 250000))⟩,
    ⟨56, true, ((mkRat (104521) 500000))⟩,
    ⟨26, true, ((mkRat (16533) 40000))⟩,
    ⟨36, true, ((mkRat (215619) 500000))⟩,
    ⟨45, true, ((mkRat (197521) 500000))⟩,
    ⟨356, true, ((mkRat (129199) 1000000))⟩,
    ⟨345, true, ((mkRat (223351) 1000000))⟩,
    ⟨359, true, ((mkRat (130113) 1000000))⟩,
    ⟨15, true, ((mkRat (11411) 40000))⟩,
    ⟨45, false, ((mkRat (27) 40))⟩,
    ⟨145, false, ((mkRat (231847) 500000))⟩,
    ⟨369, true, ((mkRat (128853) 1000000))⟩,
    ⟨236, true, ((mkRat (109629) 1000000))⟩,
    ⟨36, true, ((mkRat (431241) 1000000))⟩,
    ⟨39, true, ((mkRat (316113) 1000000))⟩,
    ⟨356, true, ((mkRat (323) 2500))⟩,
    ⟨359, true, ((mkRat (65057) 500000))⟩,
    ⟨36, true, ((mkRat (215621) 500000))⟩,
    ⟨39, true, ((mkRat (158057) 500000))⟩]
theorem bittt_node_rpmmpmmppmmmpmpStage0Records_eq : bittt_node_rpmmpmmppmmmpmpStage0Records = bittt_node_rpmmpmmppmmmpmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmmpmpStage0Area0_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Area1_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Area2_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Area3_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Area4_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Area5_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Area6_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Area7_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Area8_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Area9_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Area10_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Area11_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Area12_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Area13_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Area14_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Area15_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Area16_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records (192,3) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Area_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.area.check .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmmpmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 3)] bittt_node_rpmmpmmppmmmpmpStage0Records_eq (by decide +kernel) bittt_node_rpmmpmmppmmmpmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmpStage0Area0_checked, bittt_node_rpmmpmmppmmmpmpStage0Area1_checked, bittt_node_rpmmpmmppmmmpmpStage0Area2_checked, bittt_node_rpmmpmmppmmmpmpStage0Area3_checked, bittt_node_rpmmpmmppmmmpmpStage0Area4_checked, bittt_node_rpmmpmmppmmmpmpStage0Area5_checked, bittt_node_rpmmpmmppmmmpmpStage0Area6_checked, bittt_node_rpmmpmmppmmmpmpStage0Area7_checked, bittt_node_rpmmpmmppmmmpmpStage0Area8_checked, bittt_node_rpmmpmmppmmmpmpStage0Area9_checked, bittt_node_rpmmpmmppmmmpmpStage0Area10_checked, bittt_node_rpmmpmmppmmmpmpStage0Area11_checked, bittt_node_rpmmpmmppmmmpmpStage0Area12_checked, bittt_node_rpmmpmmppmmmpmpStage0Area13_checked, bittt_node_rpmmpmmppmmmpmpStage0Area14_checked, bittt_node_rpmmpmmppmmmpmpStage0Area15_checked, bittt_node_rpmmpmmppmmmpmpStage0Area16_checked]

theorem bittt_node_rpmmpmmppmmmpmpStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Factors2_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Factors3_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Factors_checked : bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmpStage0Factors0_checked, bittt_node_rpmmpmmppmmmpmpStage0Factors1_checked, bittt_node_rpmmpmmppmmmpmpStage0Factors2_checked, bittt_node_rpmmpmmppmmmpmpStage0Factors3_checked]

def bittt_node_rpmmpmmppmmmpmpStage0CutData1 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmppmmmpmpStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (31771) 125000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (123587) 200000)), ((mkRat (187033) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (103233) 250000), (mkRat (11027) 12500)), ((mkRat (64559) 100000), (mkRat (441077) 500000)), ((mkRat (34313) 40000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0CutData1 = some bittt_node_rpmmpmmppmmmpmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0CutData2 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmppmmmpmpStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (185081) 200000)), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (31771) 125000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (764709) 1000000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (144363) 1000000), (mkRat (123587) 200000)), ((mkRat (16533) 40000), (mkRat (443767) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (103233) 250000), (mkRat (11027) 12500)), ((mkRat (64559) 100000), (mkRat (441077) 500000)), ((mkRat (34313) 40000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0CutBox1 bittt_node_rpmmpmmppmmmpmpStage0CutData2 = some bittt_node_rpmmpmmppmmmpmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0CutData3 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmppmmmpmpStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (185081) 200000)), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (31771) 125000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (203321) 500000), (mkRat (764709) 1000000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (144363) 1000000), (mkRat (597023) 1000000)), ((mkRat (428189) 1000000), (mkRat (443767) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (103233) 250000), (mkRat (11027) 12500)), ((mkRat (64559) 100000), (mkRat (441077) 500000)), ((mkRat (34313) 40000), 1), ((mkRat (36503) 100000), (mkRat (216131) 250000)), ((mkRat (346531) 1000000), (mkRat (440553) 500000))]
theorem bittt_node_rpmmpmmppmmmpmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0CutBox2 bittt_node_rpmmpmmppmmmpmpStage0CutData3 = some bittt_node_rpmmpmmppmmmpmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0CutData4 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmppmmmpmpStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (185081) 200000)), ((mkRat (347) 500), (mkRat (185081) 200000)), ((mkRat (93) 1000), (mkRat (31771) 125000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (203321) 500000), (mkRat (764709) 1000000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (144363) 1000000), (mkRat (597023) 1000000)), ((mkRat (444667) 1000000), (mkRat (435233) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (26327) 62500), (mkRat (11027) 12500)), ((mkRat (64559) 100000), (mkRat (441077) 500000)), ((mkRat (34313) 40000), 1), ((mkRat (36503) 100000), (mkRat (216131) 250000)), ((mkRat (350061) 1000000), (mkRat (440553) 500000))]
theorem bittt_node_rpmmpmmppmmmpmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0CutBox3 bittt_node_rpmmpmmppmmmpmpStage0CutData4 = some bittt_node_rpmmpmmppmmmpmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0CutData5 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmmppmmmpmpStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (185081) 200000)), ((mkRat (347) 500), (mkRat (185081) 200000)), ((mkRat (6281) 62500), (mkRat (31771) 125000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (203321) 500000), (mkRat (764709) 1000000)), ((mkRat (6237) 50000), (mkRat (382389) 1000000)), ((mkRat (144363) 1000000), (mkRat (597023) 1000000)), ((mkRat (444667) 1000000), (mkRat (435233) 500000)), ((mkRat (190859) 250000), 1), ((mkRat (26327) 62500), (mkRat (11027) 12500)), ((mkRat (64559) 100000), (mkRat (441077) 500000)), ((mkRat (34313) 40000), 1), ((mkRat (369397) 1000000), (mkRat (216131) 250000)), ((mkRat (350061) 1000000), (mkRat (440553) 500000))]
theorem bittt_node_rpmmpmmppmmmpmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0CutBox4 bittt_node_rpmmpmmppmmmpmpStage0CutData5 = some bittt_node_rpmmpmmppmmmpmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0CutData6 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmmppmmmpmpStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (185081) 200000)), ((mkRat (347) 500), (mkRat (185081) 200000)), ((mkRat (6281) 62500), (mkRat (63401) 250000)), ((mkRat (6281) 62500), (mkRat (91249) 226750)), ((mkRat (203321) 500000), (mkRat (764709) 1000000)), ((mkRat (6237) 50000), (mkRat (382389) 1000000)), ((mkRat (144363) 1000000), (mkRat (597023) 1000000)), ((mkRat (444667) 1000000), (mkRat (435233) 500000)), ((mkRat (190859) 250000), 1), ((mkRat (26327) 62500), (mkRat (11027) 12500)), ((mkRat (40859) 62500), (mkRat (13766) 15625)), ((mkRat (216277) 250000), 1), ((mkRat (369397) 1000000), (mkRat (216131) 250000)), ((mkRat (350061) 1000000), (mkRat (440553) 500000))]
theorem bittt_node_rpmmpmmppmmmpmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0CutBox5 bittt_node_rpmmpmmppmmmpmpStage0CutData6 = some bittt_node_rpmmpmmppmmmpmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0CutData7 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmmppmmmpmpStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (183821) 200000)), ((mkRat (347) 500), (mkRat (185081) 200000)), ((mkRat (6281) 62500), (mkRat (63401) 250000)), ((mkRat (114571) 1000000), (mkRat (91249) 226750)), ((mkRat (203321) 500000), (mkRat (5589) 8000)), ((mkRat (6237) 50000), (mkRat (382389) 1000000)), ((mkRat (144363) 1000000), (mkRat (597023) 1000000)), ((mkRat (223321) 500000), (mkRat (435233) 500000)), ((mkRat (190859) 250000), 1), ((mkRat (26327) 62500), (mkRat (17617) 20000)), ((mkRat (40859) 62500), (mkRat (13766) 15625)), ((mkRat (216277) 250000), 1), ((mkRat (369397) 1000000), (mkRat (216131) 250000)), ((mkRat (350061) 1000000), (mkRat (440553) 500000))]
theorem bittt_node_rpmmpmmppmmmpmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0CutBox6 bittt_node_rpmmpmmppmmmpmpStage0CutData7 = some bittt_node_rpmmpmmppmmmpmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0CutData8 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmmppmmmpmpStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (183821) 200000)), ((mkRat (347) 500), (mkRat (185081) 200000)), ((mkRat (6281) 62500), (mkRat (63401) 250000)), ((mkRat (114571) 1000000), (mkRat (91249) 226750)), ((mkRat (203321) 500000), (mkRat (5589) 8000)), ((mkRat (6237) 50000), (mkRat (382389) 1000000)), ((mkRat (145353) 1000000), (mkRat (51723) 100000)), ((mkRat (223321) 500000), (mkRat (435233) 500000)), ((mkRat (190859) 250000), 1), ((mkRat (26327) 62500), (mkRat (17617) 20000)), ((mkRat (40859) 62500), (mkRat (13766) 15625)), ((mkRat (216277) 250000), 1), ((mkRat (369397) 1000000), (mkRat (863601) 1000000)), ((mkRat (350061) 1000000), (mkRat (876357) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmpStage0Cut8_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0CutBox7 bittt_node_rpmmpmmppmmmpmpStage0CutData8 = some bittt_node_rpmmpmmppmmmpmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0CutData9 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmmppmmmpmpStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (183821) 200000)), ((mkRat (347) 500), (mkRat (185081) 200000)), ((mkRat (6281) 62500), (mkRat (63401) 250000)), ((mkRat (114571) 1000000), (mkRat (91249) 226750)), ((mkRat (410379) 1000000), (mkRat (5589) 8000)), ((mkRat (26773) 200000), (mkRat (382389) 1000000)), ((mkRat (145353) 1000000), (mkRat (51723) 100000)), ((mkRat (480021) 1000000), (mkRat (430519) 500000)), ((mkRat (190859) 250000), 1), ((mkRat (26327) 62500), (mkRat (17617) 20000)), ((mkRat (40859) 62500), (mkRat (13766) 15625)), ((mkRat (216277) 250000), 1), ((mkRat (369397) 1000000), (mkRat (863601) 1000000)), ((mkRat (88309) 250000), (mkRat (876357) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmpStage0Cut9_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0CutBox8 bittt_node_rpmmpmmppmmmpmpStage0CutData9 = some bittt_node_rpmmpmmppmmmpmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0CutData10 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmmppmmmpmpStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (183821) 200000)), ((mkRat (347) 500), (mkRat (183821) 200000)), ((mkRat (6281) 62500), (mkRat (63401) 250000)), ((mkRat (114571) 1000000), (mkRat (198721) 500000)), ((mkRat (410379) 1000000), (mkRat (5589) 8000)), ((mkRat (26773) 200000), (mkRat (365131) 1000000)), ((mkRat (145353) 1000000), (mkRat (51723) 100000)), ((mkRat (480021) 1000000), (mkRat (430519) 500000)), ((mkRat (190859) 250000), 1), ((mkRat (217963) 500000), (mkRat (17617) 20000)), ((mkRat (40859) 62500), (mkRat (13766) 15625)), ((mkRat (216277) 250000), 1), ((mkRat (395427) 1000000), (mkRat (863601) 1000000)), ((mkRat (88309) 250000), (mkRat (876357) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmpStage0Cut10_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0CutBox9 bittt_node_rpmmpmmppmmmpmpStage0CutData10 = some bittt_node_rpmmpmmppmmmpmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0CutData11 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmmppmmmpmpStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (183821) 200000)), ((mkRat (347) 500), (mkRat (183821) 200000)), ((mkRat (20237) 200000), (mkRat (63401) 250000)), ((mkRat (114571) 1000000), (mkRat (198721) 500000)), ((mkRat (410379) 1000000), (mkRat (5589) 8000)), ((mkRat (26773) 200000), (mkRat (365131) 1000000)), ((mkRat (145353) 1000000), (mkRat (51723) 100000)), ((mkRat (480021) 1000000), (mkRat (430519) 500000)), ((mkRat (19323) 25000), 1), ((mkRat (217963) 500000), (mkRat (878631) 1000000)), ((mkRat (40859) 62500), (mkRat (440189) 500000)), ((mkRat (216277) 250000), 1), ((mkRat (395427) 1000000), (mkRat (863601) 1000000)), ((mkRat (88309) 250000), (mkRat (876357) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmpStage0Cut11_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0CutBox10 bittt_node_rpmmpmmppmmmpmpStage0CutData11 = some bittt_node_rpmmpmmppmmmpmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0CutData12 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmmppmmmpmpStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (458813) 500000)), ((mkRat (347) 500), (mkRat (183821) 200000)), ((mkRat (20237) 200000), (mkRat (253281) 1000000)), ((mkRat (114571) 1000000), (mkRat (198721) 500000)), ((mkRat (410379) 1000000), (mkRat (5589) 8000)), ((mkRat (26773) 200000), (mkRat (365131) 1000000)), ((mkRat (145353) 1000000), (mkRat (51723) 100000)), ((mkRat (480021) 1000000), (mkRat (430519) 500000)), ((mkRat (19323) 25000), 1), ((mkRat (217963) 500000), (mkRat (5491) 6250)), ((mkRat (81813) 125000), (mkRat (440189) 500000)), ((mkRat (433049) 500000), 1), ((mkRat (395427) 1000000), (mkRat (863601) 1000000)), ((mkRat (88309) 250000), (mkRat (876357) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmpStage0Cut12_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0CutBox11 bittt_node_rpmmpmmppmmmpmpStage0CutData12 = some bittt_node_rpmmpmmppmmmpmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0CutData13 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmmppmmmpmpStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (458813) 500000)), ((mkRat (347) 500), (mkRat (183821) 200000)), ((mkRat (20237) 200000), (mkRat (253281) 1000000)), ((mkRat (31151) 250000), (mkRat (198721) 500000)), ((mkRat (410379) 1000000), (mkRat (170919) 250000)), ((mkRat (26773) 200000), (mkRat (365131) 1000000)), ((mkRat (145587) 1000000), (mkRat (51723) 100000)), ((mkRat (480021) 1000000), (mkRat (430519) 500000)), ((mkRat (19323) 25000), 1), ((mkRat (217963) 500000), (mkRat (5491) 6250)), ((mkRat (81813) 125000), (mkRat (440189) 500000)), ((mkRat (433049) 500000), 1), ((mkRat (395427) 1000000), (mkRat (431493) 500000)), ((mkRat (88309) 250000), (mkRat (856193) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmpStage0Cut13_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0CutBox12 bittt_node_rpmmpmmppmmmpmpStage0CutData13 = some bittt_node_rpmmpmmppmmmpmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0CutData14 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmmpmmppmmmpmpStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (458813) 500000)), ((mkRat (347) 500), (mkRat (183821) 200000)), ((mkRat (20237) 200000), (mkRat (253281) 1000000)), ((mkRat (31151) 250000), (mkRat (198721) 500000)), ((mkRat (102951) 250000), (mkRat (170919) 250000)), ((mkRat (33631) 250000), (mkRat (365131) 1000000)), ((mkRat (38203) 250000), (mkRat (485391) 1000000)), ((mkRat (124813) 250000), (mkRat (430519) 500000)), ((mkRat (19323) 25000), 1), ((mkRat (217963) 500000), (mkRat (5491) 6250)), ((mkRat (81813) 125000), (mkRat (440189) 500000)), ((mkRat (433049) 500000), 1), ((mkRat (395427) 1000000), (mkRat (431493) 500000)), ((mkRat (88309) 250000), (mkRat (856193) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmpStage0Cut14_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0CutBox13 bittt_node_rpmmpmmppmmmpmpStage0CutData14 = some bittt_node_rpmmpmmppmmmpmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0CutData15 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmmpmmppmmmpmpStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (458813) 500000)), ((mkRat (347) 500), (mkRat (458813) 500000)), ((mkRat (20237) 200000), (mkRat (253281) 1000000)), ((mkRat (31151) 250000), (mkRat (19849) 50000)), ((mkRat (102951) 250000), (mkRat (170919) 250000)), ((mkRat (33631) 250000), (mkRat (365131) 1000000)), ((mkRat (38203) 250000), (mkRat (485391) 1000000)), ((mkRat (124813) 250000), (mkRat (428703) 500000)), ((mkRat (19323) 25000), 1), ((mkRat (437267) 1000000), (mkRat (5491) 6250)), ((mkRat (81813) 125000), (mkRat (440189) 500000)), ((mkRat (433049) 500000), 1), ((mkRat (395427) 1000000), (mkRat (431493) 500000)), ((mkRat (2849) 8000), (mkRat (856193) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmpStage0Cut15_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0CutBox14 bittt_node_rpmmpmmppmmmpmpStage0CutData15 = some bittt_node_rpmmpmmppmmmpmpStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage0CutData16 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmmpmmppmmmpmpStage0CutBox16 : Box := [((mkRat (347) 500), (mkRat (458813) 500000)), ((mkRat (347) 500), (mkRat (458813) 500000)), ((mkRat (20237) 200000), (mkRat (253281) 1000000)), ((mkRat (31151) 250000), (mkRat (19849) 50000)), ((mkRat (102951) 250000), (mkRat (170919) 250000)), ((mkRat (33631) 250000), (mkRat (359183) 1000000)), ((mkRat (38203) 250000), (mkRat (485391) 1000000)), ((mkRat (124813) 250000), (mkRat (428703) 500000)), ((mkRat (774137) 1000000), 1), ((mkRat (437267) 1000000), (mkRat (438473) 500000)), ((mkRat (81813) 125000), (mkRat (880367) 1000000)), ((mkRat (433049) 500000), 1), ((mkRat (414017) 1000000), (mkRat (431493) 500000)), ((mkRat (2849) 8000), (mkRat (856193) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmpStage0Cut16_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0CutBox15 bittt_node_rpmmpmmppmmmpmpStage0CutData16 = some bittt_node_rpmmpmmppmmmpmpStage0CutBox16 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates = some bittt_node_rpmmpmmppmmmpmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmmppmmmpmpStage0CutData1 ++ (bittt_node_rpmmpmmppmmmpmpStage0CutData2 ++ (bittt_node_rpmmpmmppmmmpmpStage0CutData3 ++ (bittt_node_rpmmpmmppmmmpmpStage0CutData4 ++ (bittt_node_rpmmpmmppmmmpmpStage0CutData5 ++ (bittt_node_rpmmpmmppmmmpmpStage0CutData6 ++ (bittt_node_rpmmpmmppmmmpmpStage0CutData7 ++ (bittt_node_rpmmpmmppmmmpmpStage0CutData8 ++ (bittt_node_rpmmpmmppmmmpmpStage0CutData9 ++ (bittt_node_rpmmpmmppmmmpmpStage0CutData10 ++ (bittt_node_rpmmpmmppmmmpmpStage0CutData11 ++ (bittt_node_rpmmpmmppmmmpmpStage0CutData12 ++ (bittt_node_rpmmpmmppmmmpmpStage0CutData13 ++ (bittt_node_rpmmpmmppmmmpmpStage0CutData14 ++ (bittt_node_rpmmpmmppmmmpmpStage0CutData15 ++ (bittt_node_rpmmpmmppmmmpmpStage0CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmmppmmmpmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmppmmmpmpStage0CutBox16 = bittt_node_rpmmpmmppmmmpmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0Input updates = some bittt_node_rpmmpmmppmmmpmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage0Cut15_checked (bittt_node_rpmmpmmppmmmpmpStage0Cut16_checked)))))))))))))))))

theorem bittt_node_rpmmpmmppmmmpmpStage0Coordinate_checked :
    bittt_node_rpmmpmmppmmmpmpStage0.coordinate.check .bittt bittt_node_rpmmpmmppmmmpmpStage0Input bittt_node_rpmmpmmppmmmpmpStage0Facts5 bittt_node_rpmmpmmppmmmpmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmmmpmpStage0Factors_checked bittt_node_rpmmpmmppmmmpmpStage0Cuts_checked

theorem bittt_node_rpmmpmmppmmmpmpStage0_checked : bittt_node_rpmmpmmppmmmpmpStage0.check .bittt bittt_node_rpmmpmmppmmmpmpStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmmmpmpStage0Signs_checked bittt_node_rpmmpmmppmmmpmpStage0Area_checked (bittt_node_rpmmpmmppmmmpmpStage0Records_eq ▸ bittt_node_rpmmpmmppmmmpmpStage0Coordinate_checked)

def bittt_node_rpmmpmmppmmmpmpStage1Input : Box := [((mkRat (347) 500), (mkRat (458813) 500000)), ((mkRat (347) 500), (mkRat (458813) 500000)), ((mkRat (20237) 200000), (mkRat (253281) 1000000)), ((mkRat (31151) 250000), (mkRat (19849) 50000)), ((mkRat (102951) 250000), (mkRat (170919) 250000)), ((mkRat (33631) 250000), (mkRat (359183) 1000000)), ((mkRat (38203) 250000), (mkRat (485391) 1000000)), ((mkRat (124813) 250000), (mkRat (428703) 500000)), ((mkRat (774137) 1000000), 1), ((mkRat (437267) 1000000), (mkRat (438473) 500000)), ((mkRat (81813) 125000), (mkRat (880367) 1000000)), ((mkRat (433049) 500000), 1), ((mkRat (414017) 1000000), (mkRat (431493) 500000)), ((mkRat (2849) 8000), (mkRat (856193) 1000000))]

def bittt_node_rpmmpmmppmmmpmpStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmmpmmppmmmpmpStage1SignData1 : List SignStep := (bittt_node_rpmmpmmppmmmpmpStage1.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmpmpStage1Facts1 : List SFact := bittt_node_rpmmpmmppmmmpmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmpStage1Facts0
theorem bittt_node_rpmmpmmppmmmpmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts0 bittt_node_rpmmpmmppmmmpmpStage1SignData1 = some bittt_node_rpmmpmmppmmmpmpStage1Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage1SignData2 : List SignStep := (bittt_node_rpmmpmmppmmmpmpStage1.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmpmpStage1Facts2 : List SFact := bittt_node_rpmmpmmppmmmpmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmpStage1Facts1
theorem bittt_node_rpmmpmmppmmmpmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts1 bittt_node_rpmmpmmppmmmpmpStage1SignData2 = some bittt_node_rpmmpmmppmmmpmpStage1Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage1SignData3 : List SignStep := (bittt_node_rpmmpmmppmmmpmpStage1.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmpmpStage1Facts3 : List SFact := bittt_node_rpmmpmmppmmmpmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmpStage1Facts2
theorem bittt_node_rpmmpmmppmmmpmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts2 bittt_node_rpmmpmmppmmmpmpStage1SignData3 = some bittt_node_rpmmpmmppmmmpmpStage1Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage1SignData4 : List SignStep := (bittt_node_rpmmpmmppmmmpmpStage1.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmpmpStage1Facts4 : List SFact := bittt_node_rpmmpmmppmmmpmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmpStage1Facts3
theorem bittt_node_rpmmpmmppmmmpmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts3 bittt_node_rpmmpmmppmmmpmpStage1SignData4 = some bittt_node_rpmmpmmppmmmpmpStage1Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage1SignData5 : List SignStep := (bittt_node_rpmmpmmppmmmpmpStage1.signs.drop 32).take 6
def bittt_node_rpmmpmmppmmmpmpStage1Facts5 : List SFact := bittt_node_rpmmpmmppmmmpmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmpStage1Facts4
theorem bittt_node_rpmmpmmppmmmpmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts4 bittt_node_rpmmpmmppmmmpmpStage1SignData5 = some bittt_node_rpmmpmmppmmmpmpStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts0 bittt_node_rpmmpmmppmmmpmpStage1.signs = some bittt_node_rpmmpmmppmmmpmpStage1Facts5 := by
  let chunks := bittt_node_rpmmpmmppmmmpmpStage1SignData1 ++ (bittt_node_rpmmpmmppmmmpmpStage1SignData2 ++ (bittt_node_rpmmpmmppmmmpmpStage1SignData3 ++ (bittt_node_rpmmpmmppmmmpmpStage1SignData4 ++ (bittt_node_rpmmpmmppmmmpmpStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmpmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts0 steps = some bittt_node_rpmmpmmppmmmpmpStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmpmpStage1Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmpStage1Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmpStage1Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmpStage1Signs4_checked (bittt_node_rpmmpmmppmmmpmpStage1Signs5_checked)))))

theorem bittt_node_rpmmpmmppmmmpmpStage1Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Seeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Seeds5_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Seeds6_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Seeds7_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage1.area.seeds (56,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Seeds_checked : bittt_node_rpmmpmmppmmmpmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmpStage1Seeds0_checked, bittt_node_rpmmpmmppmmmpmpStage1Seeds1_checked, bittt_node_rpmmpmmppmmmpmpStage1Seeds2_checked, bittt_node_rpmmpmmppmmmpmpStage1Seeds3_checked, bittt_node_rpmmpmmppmmmpmpStage1Seeds4_checked, bittt_node_rpmmpmmppmmmpmpStage1Seeds5_checked, bittt_node_rpmmpmmppmmmpmpStage1Seeds6_checked, bittt_node_rpmmpmmppmmmpmpStage1Seeds7_checked]

def bittt_node_rpmmpmmppmmmpmpStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (35723997) 125000000))⟩,
    ⟨18, true, ((mkRat (28389111) 62500000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (11669957) 125000000))⟩,
    ⟨34, true, ((mkRat (44972625431) 50000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (15001754281) 100000000000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (210509368969) 250000000000))⟩,
    ⟨13, false, ((mkRat (458813) 500000))⟩,
    ⟨23, false, ((mkRat (116208615453) 500000000000))⟩,
    ⟨24, false, ((mkRat (458813) 500000))⟩,
    ⟨25, false, ((mkRat (164797829779) 500000000000))⟩,
    ⟨34, false, ((mkRat (49369597213) 50000000000))⟩,
    ⟨37, false, ((mkRat (159722989531) 200000000000))⟩,
    ⟨45, false, ((mkRat (41682110719) 62500000000))⟩,
    ⟨134, false, ((mkRat (5413356987) 10000000000))⟩,
    ⟨137, false, ((mkRat (775761) 1000000))⟩,
    ⟨138, false, ((mkRat (165578952621) 200000000000))⟩,
    ⟨145, false, ((mkRat (5391320481) 12500000000))⟩,
    ⟨147, false, ((mkRat (20395893317) 50000000000))⟩,
    ⟨358, false, ((mkRat (524690943153) 1000000000000))⟩,
    ⟨457, false, ((mkRat (45143319981) 62500000000))⟩,
    ⟨135, true, ((mkRat (63783) 500000))⟩,
    ⟨345, true, ((mkRat (30663) 200000))⟩,
    ⟨139, true, ((mkRat (144201) 1000000))⟩,
    ⟨234, true, ((mkRat (8577) 62500))⟩,
    ⟨238, true, ((mkRat (50591) 500000))⟩,
    ⟨346, true, ((mkRat (73403) 500000))⟩,
    ⟨245, true, ((mkRat (14771) 100000))⟩,
    ⟨135, true, ((mkRat (29239) 200000))⟩,
    ⟨56, true, ((mkRat (96137) 500000))⟩,
    ⟨69, true, ((mkRat (26151) 250000))⟩,
    ⟨135, true, ((mkRat (81087) 500000))⟩,
    ⟨258, true, ((mkRat (93489) 500000))⟩,
    ⟨45, true, ((mkRat (189137) 500000))⟩,
    ⟨49, true, ((mkRat (72651) 250000))⟩,
    ⟨134, true, ((mkRat (166403) 500000))⟩,
    ⟨137, true, ((mkRat (168041) 500000))⟩,
    ⟨345, true, ((mkRat (2431) 10000))⟩,
    ⟨358, true, ((mkRat (3631) 15625))⟩,
    ⟨459, true, ((mkRat (63961) 500000))⟩,
    ⟨359, true, ((mkRat (6147) 50000))⟩,
    ⟨25, true, ((mkRat (50497) 500000))⟩,
    ⟨45, false, ((mkRat (162823) 250000))⟩,
    ⟨26, false, ((mkRat (702629) 1000000))⟩,
    ⟨246, true, ((mkRat (12019) 100000))⟩,
    ⟨346, true, ((mkRat (40787) 250000))⟩,
    ⟨368, true, ((mkRat (312061) 1000000))⟩,
    ⟨369, true, ((mkRat (61917) 500000))⟩,
    ⟨256, true, ((mkRat (25889) 250000))⟩,
    ⟨368, true, ((mkRat (341971) 1000000))⟩,
    ⟨239, true, ((mkRat (19739) 200000))⟩,
    ⟨36, false, ((mkRat (182811) 250000))⟩,
    ⟨39, true, ((mkRat (15447) 50000))⟩,
    ⟨123, true, ((mkRat (154283) 1000000))⟩,
    ⟨238, true, ((mkRat (50847) 500000))⟩,
    ⟨245, true, ((mkRat (15449) 100000))⟩,
    ⟨135, true, ((mkRat (164183) 1000000))⟩,
    ⟨56, true, ((mkRat (212419) 1000000))⟩,
    ⟨258, true, ((mkRat (12047) 62500))⟩,
    ⟨45, true, ((mkRat (398419) 1000000))⟩,
    ⟨358, true, ((mkRat (238153) 1000000))⟩,
    ⟨345, true, ((mkRat (50659) 200000))⟩,
    ⟨359, true, ((mkRat (26659) 200000))⟩,
    ⟨15, true, ((mkRat (36099) 125000))⟩,
    ⟨45, false, ((mkRat (641097) 1000000))⟩,
    ⟨345, false, ((mkRat (495973) 1000000))⟩,
    ⟨26, false, ((mkRat (69921) 100000))⟩,
    ⟨246, true, ((mkRat (24617) 200000))⟩,
    ⟨346, true, ((mkRat (167221) 1000000))⟩,
    ⟨369, true, ((mkRat (13017) 100000))⟩,
    ⟨256, true, ((mkRat (20841) 200000))⟩,
    ⟨368, true, ((mkRat (86313) 250000))⟩,
    ⟨36, false, ((mkRat (727171) 1000000))⟩,
    ⟨39, true, ((mkRat (63859) 200000))⟩,
    ⟨123, true, ((mkRat (154831) 1000000))⟩,
    ⟨238, true, ((mkRat (101759) 1000000))⟩,
    ⟨25, true, ((mkRat (25919) 250000))⟩,
    ⟨245, true, ((mkRat (156529) 1000000))⟩,
    ⟨135, true, ((mkRat (2622) 15625))⟩,
    ⟨56, true, ((mkRat (216503) 1000000))⟩,
    ⟨258, true, ((mkRat (194781) 1000000))⟩,
    ⟨356, true, ((mkRat (17993) 125000))⟩,
    ⟨36, true, ((mkRat (453447) 1000000))⟩,
    ⟨45, true, ((mkRat (402503) 1000000))⟩,
    ⟨358, true, ((mkRat (240089) 1000000))⟩,
    ⟨345, true, ((mkRat (127637) 500000))⟩,
    ⟨359, true, ((mkRat (68119) 500000))⟩,
    ⟨15, true, ((mkRat (291663) 1000000))⟩,
    ⟨45, false, ((mkRat (319559) 500000))⟩,
    ⟨345, false, ((mkRat (491889) 1000000))⟩,
    ⟨26, false, ((mkRat (697683) 1000000))⟩,
    ⟨246, true, ((mkRat (123763) 1000000))⟩,
    ⟨346, true, ((mkRat (168027) 1000000))⟩,
    ⟨369, true, ((mkRat (6611) 50000))⟩,
    ⟨256, true, ((mkRat (104433) 1000000))⟩,
    ⟨368, true, ((mkRat (346353) 1000000))⟩,
    ⟨36, false, ((mkRat (145273) 200000))⟩,
    ⟨39, true, ((mkRat (161119) 500000))⟩,
    ⟨123, true, ((mkRat (77777) 500000))⟩,
    ⟨238, true, ((mkRat (50923) 500000))⟩,
    ⟨25, true, ((mkRat (52847) 500000))⟩,
    ⟨245, true, ((mkRat (157071) 1000000))⟩,
    ⟨135, true, ((mkRat (33763) 200000))⟩,
    ⟨56, true, ((mkRat (108689) 500000))⟩,
    ⟨258, true, ((mkRat (196307) 1000000))⟩,
    ⟨356, true, ((mkRat (144299) 1000000))⟩,
    ⟨36, true, ((mkRat (454677) 1000000))⟩,
    ⟨45, true, ((mkRat (201689) 500000))⟩,
    ⟨358, true, ((mkRat (9663) 40000))⟩,
    ⟨345, true, ((mkRat (25599) 100000))⟩,
    ⟨359, true, ((mkRat (68617) 500000))⟩,
    ⟨15, true, ((mkRat (146139) 500000))⟩,
    ⟨45, false, ((mkRat (319201) 500000))⟩,
    ⟨345, false, ((mkRat (245507) 500000))⟩,
    ⟨26, false, ((mkRat (348467) 500000))⟩,
    ⟨246, true, ((mkRat (6199) 50000))⟩,
    ⟨346, true, ((mkRat (526) 3125))⟩,
    ⟨369, true, ((mkRat (66419) 500000))⟩,
    ⟨256, true, ((mkRat (26151) 250000))⟩,
    ⟨368, true, ((mkRat (173599) 500000))⟩,
    ⟨36, false, ((mkRat (90759) 125000))⟩,
    ⟨39, true, ((mkRat (161617) 500000))⟩,
    ⟨123, true, ((mkRat (155777) 1000000))⟩,
    ⟨238, true, ((mkRat (101873) 1000000))⟩,
    ⟨25, true, ((mkRat (106151) 1000000))⟩,
    ⟨245, true, ((mkRat (78687) 500000))⟩,
    ⟨135, true, ((mkRat (169061) 1000000))⟩,
    ⟨56, true, ((mkRat (21757) 100000))⟩,
    ⟨258, true, ((mkRat (49163) 250000))⟩,
    ⟨356, true, ((mkRat (28899) 200000))⟩,
    ⟨36, true, ((mkRat (91013) 200000))⟩,
    ⟨45, true, ((mkRat (40357) 100000))⟩,
    ⟨358, true, ((mkRat (241917) 1000000))⟩,
    ⟨345, true, ((mkRat (25637) 100000))⟩,
    ⟨359, true, ((mkRat (34399) 250000))⟩,
    ⟨15, true, ((mkRat (292413) 1000000))⟩,
    ⟨45, false, ((mkRat (319011) 500000))⟩,
    ⟨345, false, ((mkRat (245411) 500000))⟩,
    ⟨26, false, ((mkRat (696661) 1000000))⟩,
    ⟨246, true, ((mkRat (62049) 500000))⟩,
    ⟨346, true, ((mkRat (42119) 250000))⟩,
    ⟨369, true, ((mkRat (6653) 50000))⟩,
    ⟨256, true, ((mkRat (104643) 1000000))⟩,
    ⟨368, true, ((mkRat (347393) 1000000))⟩,
    ⟨36, false, ((mkRat (181479) 250000))⟩,
    ⟨39, true, ((mkRat (80899) 250000))⟩,
    ⟨123, true, ((mkRat (77917) 500000))⟩,
    ⟨238, true, ((mkRat (2547) 25000))⟩,
    ⟨25, true, ((mkRat (53143) 500000))⟩,
    ⟨245, true, ((mkRat (4921) 31250))⟩,
    ⟨135, true, ((mkRat (169119) 1000000))⟩,
    ⟨56, true, ((mkRat (217613) 1000000))⟩,
    ⟨258, true, ((mkRat (98377) 500000))⟩,
    ⟨356, true, ((mkRat (7227) 50000))⟩,
    ⟨36, true, ((mkRat (455153) 1000000))⟩,
    ⟨45, true, ((mkRat (403613) 1000000))⟩,
    ⟨358, true, ((mkRat (242017) 1000000))⟩,
    ⟨345, true, ((mkRat (256489) 1000000))⟩,
    ⟨359, true, ((mkRat (137719) 1000000))⟩,
    ⟨45, false, ((mkRat (637903) 1000000))⟩,
    ⟨345, false, ((mkRat (490779) 1000000))⟩,
    ⟨26, false, ((mkRat (174129) 250000))⟩,
    ⟨246, true, ((mkRat (15517) 125000))⟩,
    ⟨346, true, ((mkRat (42131) 250000))⟩,
    ⟨369, true, ((mkRat (66569) 500000))⟩,
    ⟨256, true, ((mkRat (20931) 200000))⟩,
    ⟨368, true, ((mkRat (347449) 1000000))⟩,
    ⟨36, false, ((mkRat (181467) 250000))⟩,
    ⟨39, true, ((mkRat (323719) 1000000))⟩,
    ⟨123, true, ((mkRat (155847) 1000000))⟩,
    ⟨238, true, ((mkRat (101881) 1000000))⟩,
    ⟨25, true, ((mkRat (53161) 500000))⟩,
    ⟨245, true, ((mkRat (78751) 500000))⟩,
    ⟨135, true, ((mkRat (42283) 250000))⟩,
    ⟨56, true, ((mkRat (217623) 1000000))⟩,
    ⟨258, true, ((mkRat (98391) 500000))⟩,
    ⟨356, true, ((mkRat (144553) 1000000))⟩,
    ⟨36, true, ((mkRat (56897) 125000))⟩,
    ⟨45, true, ((mkRat (403623) 1000000))⟩,
    ⟨345, true, ((mkRat (32067) 125000))⟩,
    ⟨359, true, ((mkRat (137763) 1000000))⟩,
    ⟨45, false, ((mkRat (19933) 31250))⟩,
    ⟨345, false, ((mkRat (490769) 1000000))⟩,
    ⟨26, false, ((mkRat (87059) 125000))⟩,
    ⟨246, true, ((mkRat (124149) 1000000))⟩,
    ⟨346, true, ((mkRat (5267) 31250))⟩,
    ⟨369, true, ((mkRat (26633) 200000))⟩,
    ⟨256, true, ((mkRat (52329) 500000))⟩,
    ⟨36, false, ((mkRat (90731) 125000))⟩,
    ⟨39, true, ((mkRat (323763) 1000000))⟩,
    ⟨123, true, ((mkRat (3117) 20000))⟩,
    ⟨25, true, ((mkRat (26583) 250000))⟩,
    ⟨245, true, ((mkRat (157511) 1000000))⟩,
    ⟨135, true, ((mkRat (33827) 200000))⟩,
    ⟨56, true, ((mkRat (1741) 8000))⟩,
    ⟨356, true, ((mkRat (36139) 250000))⟩,
    ⟨36, true, ((mkRat (455181) 1000000))⟩,
    ⟨45, true, ((mkRat (3229) 8000))⟩,
    ⟨345, true, ((mkRat (5131) 20000))⟩,
    ⟨359, true, ((mkRat (68889) 500000))⟩,
    ⟨45, false, ((mkRat (318921) 500000))⟩,
    ⟨345, false, ((mkRat (490767) 1000000))⟩,
    ⟨26, false, ((mkRat (696453) 1000000))⟩,
    ⟨346, true, ((mkRat (168549) 1000000))⟩,
    ⟨369, true, ((mkRat (5327) 40000))⟩,
    ⟨39, true, ((mkRat (161889) 500000))⟩,
    ⟨25, true, ((mkRat (53167) 500000))⟩,
    ⟨345, true, ((mkRat (128277) 500000))⟩,
    ⟨359, true, ((mkRat (137783) 1000000))⟩,
    ⟨45, false, ((mkRat (318919) 500000))⟩,
    ⟨346, true, ((mkRat (168551) 1000000))⟩,
    ⟨36, false, ((mkRat (725841) 1000000))⟩,
    ⟨39, true, ((mkRat (323783) 1000000))⟩]
theorem bittt_node_rpmmpmmppmmmpmpStage1Records_eq : bittt_node_rpmmpmmppmmmpmpStage1Records = bittt_node_rpmmpmmppmmmpmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmmpmpStage1Area0_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Area1_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Area2_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Area3_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Area4_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Area5_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Area6_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Area7_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Area8_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Area9_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Area10_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Area11_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Area12_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Area13_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Area14_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Area15_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Area_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.area.check .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmmpmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12)] bittt_node_rpmmpmmppmmmpmpStage1Records_eq (by decide +kernel) bittt_node_rpmmpmmppmmmpmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmpStage1Area0_checked, bittt_node_rpmmpmmppmmmpmpStage1Area1_checked, bittt_node_rpmmpmmppmmmpmpStage1Area2_checked, bittt_node_rpmmpmmppmmmpmpStage1Area3_checked, bittt_node_rpmmpmmppmmmpmpStage1Area4_checked, bittt_node_rpmmpmmppmmmpmpStage1Area5_checked, bittt_node_rpmmpmmppmmmpmpStage1Area6_checked, bittt_node_rpmmpmmppmmmpmpStage1Area7_checked, bittt_node_rpmmpmmppmmmpmpStage1Area8_checked, bittt_node_rpmmpmmppmmmpmpStage1Area9_checked, bittt_node_rpmmpmmppmmmpmpStage1Area10_checked, bittt_node_rpmmpmmppmmmpmpStage1Area11_checked, bittt_node_rpmmpmmppmmmpmpStage1Area12_checked, bittt_node_rpmmpmmppmmmpmpStage1Area13_checked, bittt_node_rpmmpmmppmmmpmpStage1Area14_checked, bittt_node_rpmmpmmppmmmpmpStage1Area15_checked]

theorem bittt_node_rpmmpmmppmmmpmpStage1Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Factors1_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Factors2_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Factors_checked : bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmpStage1Factors0_checked, bittt_node_rpmmpmmppmmmpmpStage1Factors1_checked, bittt_node_rpmmpmmppmmmpmpStage1Factors2_checked]

def bittt_node_rpmmpmmppmmmpmpStage1CutData1 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmppmmmpmpStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (458813) 500000)), ((mkRat (347) 500), (mkRat (458813) 500000)), ((mkRat (25337) 250000), (mkRat (126569) 500000)), ((mkRat (31151) 250000), (mkRat (19849) 50000)), ((mkRat (102951) 250000), (mkRat (170919) 250000)), ((mkRat (33631) 250000), (mkRat (359183) 1000000)), ((mkRat (38203) 250000), (mkRat (485391) 1000000)), ((mkRat (124813) 250000), (mkRat (428703) 500000)), ((mkRat (774137) 1000000), 1), ((mkRat (43743) 100000), (mkRat (438473) 500000)), ((mkRat (163671) 250000), (mkRat (880093) 1000000)), ((mkRat (433049) 500000), 1), ((mkRat (414017) 1000000), (mkRat (431493) 500000)), ((mkRat (2849) 8000), (mkRat (856193) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmpStage1Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1CutData1 = some bittt_node_rpmmpmmppmmmpmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage1CutData2 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmppmmmpmpStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (917271) 1000000)), ((mkRat (347) 500), (mkRat (458813) 500000)), ((mkRat (25337) 250000), (mkRat (126569) 500000)), ((mkRat (125851) 1000000), (mkRat (19849) 50000)), ((mkRat (102951) 250000), (mkRat (681663) 1000000)), ((mkRat (33631) 250000), (mkRat (359183) 1000000)), ((mkRat (38203) 250000), (mkRat (485391) 1000000)), ((mkRat (124813) 250000), (mkRat (428703) 500000)), ((mkRat (774137) 1000000), 1), ((mkRat (43743) 100000), (mkRat (876901) 1000000)), ((mkRat (163671) 250000), (mkRat (880093) 1000000)), ((mkRat (866411) 1000000), 1), ((mkRat (414017) 1000000), (mkRat (431493) 500000)), ((mkRat (2849) 8000), (mkRat (856193) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmpStage1Cut2_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage1CutBox1 bittt_node_rpmmpmmppmmmpmpStage1CutData2 = some bittt_node_rpmmpmmppmmmpmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage1CutData3 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmppmmmpmpStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (917271) 1000000)), ((mkRat (347) 500), (mkRat (458813) 500000)), ((mkRat (25337) 250000), (mkRat (126569) 500000)), ((mkRat (125851) 1000000), (mkRat (19849) 50000)), ((mkRat (420581) 1000000), (mkRat (681663) 1000000)), ((mkRat (26947) 200000), (mkRat (359183) 1000000)), ((mkRat (38203) 250000), (mkRat (474311) 1000000)), ((mkRat (124813) 250000), (mkRat (428703) 500000)), ((mkRat (774137) 1000000), 1), ((mkRat (43743) 100000), (mkRat (876901) 1000000)), ((mkRat (163671) 250000), (mkRat (880093) 1000000)), ((mkRat (866411) 1000000), 1), ((mkRat (414017) 1000000), (mkRat (862517) 1000000)), ((mkRat (2849) 8000), (mkRat (853031) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmpStage1Cut3_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage1CutBox2 bittt_node_rpmmpmmppmmmpmpStage1CutData3 = some bittt_node_rpmmpmmppmmmpmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage1CutData4 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmppmmmpmpStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (917271) 1000000)), ((mkRat (347) 500), (mkRat (917271) 1000000)), ((mkRat (25337) 250000), (mkRat (126569) 500000)), ((mkRat (125851) 1000000), (mkRat (19849) 50000)), ((mkRat (420581) 1000000), (mkRat (681663) 1000000)), ((mkRat (26947) 200000), (mkRat (359183) 1000000)), ((mkRat (155831) 1000000), (mkRat (474311) 1000000)), ((mkRat (252949) 500000), (mkRat (211477) 250000)), ((mkRat (774137) 1000000), 1), ((mkRat (43743) 100000), (mkRat (876901) 1000000)), ((mkRat (163671) 250000), (mkRat (880093) 1000000)), ((mkRat (866411) 1000000), 1), ((mkRat (414017) 1000000), (mkRat (862517) 1000000)), ((mkRat (182871) 500000), (mkRat (853031) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmpStage1Cut4_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage1CutBox3 bittt_node_rpmmpmmppmmmpmpStage1CutData4 = some bittt_node_rpmmpmmppmmmpmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage1CutData5 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmmppmmmpmpStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (917271) 1000000)), ((mkRat (347) 500), (mkRat (917271) 1000000)), ((mkRat (25337) 250000), (mkRat (126569) 500000)), ((mkRat (125851) 1000000), (mkRat (39687) 100000)), ((mkRat (420581) 1000000), (mkRat (681663) 1000000)), ((mkRat (26947) 200000), (mkRat (357659) 1000000)), ((mkRat (155831) 1000000), (mkRat (474311) 1000000)), ((mkRat (252949) 500000), (mkRat (211477) 250000)), ((mkRat (387299) 500000), 1), ((mkRat (27349) 62500), (mkRat (876901) 1000000)), ((mkRat (163671) 250000), (mkRat (880093) 1000000)), ((mkRat (866411) 1000000), 1), ((mkRat (10419) 25000), (mkRat (862517) 1000000)), ((mkRat (182871) 500000), (mkRat (853031) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmpStage1Cut5_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage1CutBox4 bittt_node_rpmmpmmppmmmpmpStage1CutData5 = some bittt_node_rpmmpmmppmmmpmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage1CutData6 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmmppmmmpmpStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (917271) 1000000)), ((mkRat (347) 500), (mkRat (917271) 1000000)), ((mkRat (101387) 1000000), (mkRat (63279) 250000)), ((mkRat (125851) 1000000), (mkRat (39687) 100000)), ((mkRat (420581) 1000000), (mkRat (681663) 1000000)), ((mkRat (26947) 200000), (mkRat (357659) 1000000)), ((mkRat (155831) 1000000), (mkRat (474311) 1000000)), ((mkRat (252949) 500000), (mkRat (211477) 250000)), ((mkRat (387299) 500000), 1), ((mkRat (27349) 62500), (mkRat (438349) 500000)), ((mkRat (654727) 1000000), (mkRat (880049) 1000000)), ((mkRat (866411) 1000000), 1), ((mkRat (10419) 25000), (mkRat (862517) 1000000)), ((mkRat (182871) 500000), (mkRat (853031) 1000000))]
theorem bittt_node_rpmmpmmppmmmpmpStage1Cut6_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage1CutBox5 bittt_node_rpmmpmmppmmmpmpStage1CutData6 = some bittt_node_rpmmpmmppmmmpmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage1CutData7 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmmppmmmpmpStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (347) 500), (mkRat (917271) 1000000)), ((mkRat (101387) 1000000), (mkRat (63279) 250000)), ((mkRat (12619) 100000), (mkRat (39687) 100000)), ((mkRat (420581) 1000000), (mkRat (681131) 1000000)), ((mkRat (26947) 200000), (mkRat (357659) 1000000)), ((mkRat (155831) 1000000), (mkRat (474311) 1000000)), ((mkRat (252949) 500000), (mkRat (211477) 250000)), ((mkRat (387299) 500000), 1), ((mkRat (27349) 62500), (mkRat (438349) 500000)), ((mkRat (654727) 1000000), (mkRat (880049) 1000000)), ((mkRat (866471) 1000000), 1), ((mkRat (10419) 25000), (mkRat (862517) 1000000)), ((mkRat (182871) 500000), (mkRat (106571) 125000))]
theorem bittt_node_rpmmpmmppmmmpmpStage1Cut7_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage1CutBox6 bittt_node_rpmmpmmppmmmpmpStage1CutData7 = some bittt_node_rpmmpmmppmmmpmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage1CutData8 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmmppmmmpmpStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (347) 500), (mkRat (917271) 1000000)), ((mkRat (101387) 1000000), (mkRat (63279) 250000)), ((mkRat (12619) 100000), (mkRat (39687) 100000)), ((mkRat (420741) 1000000), (mkRat (681131) 1000000)), ((mkRat (135641) 1000000), (mkRat (357659) 1000000)), ((mkRat (156839) 1000000), (mkRat (470747) 1000000)), ((mkRat (252949) 500000), (mkRat (211477) 250000)), ((mkRat (387299) 500000), 1), ((mkRat (27349) 62500), (mkRat (438349) 500000)), ((mkRat (654727) 1000000), (mkRat (880049) 1000000)), ((mkRat (866471) 1000000), 1), ((mkRat (10419) 25000), (mkRat (43061) 50000)), ((mkRat (182871) 500000), (mkRat (106571) 125000))]
theorem bittt_node_rpmmpmmppmmmpmpStage1Cut8_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage1CutBox7 bittt_node_rpmmpmmppmmmpmpStage1CutData8 = some bittt_node_rpmmpmmppmmmpmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage1CutData9 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmmppmmmpmpStage1CutBox9 : Box := [((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (101387) 1000000), (mkRat (63279) 250000)), ((mkRat (12619) 100000), (mkRat (99211) 250000)), ((mkRat (420741) 1000000), (mkRat (681131) 1000000)), ((mkRat (135641) 1000000), (mkRat (357659) 1000000)), ((mkRat (156839) 1000000), (mkRat (470747) 1000000)), ((mkRat (508029) 1000000), (mkRat (168999) 200000)), ((mkRat (387299) 500000), 1), ((mkRat (27349) 62500), (mkRat (438349) 500000)), ((mkRat (654727) 1000000), (mkRat (880049) 1000000)), ((mkRat (866471) 1000000), 1), ((mkRat (10419) 25000), (mkRat (43061) 50000)), ((mkRat (366037) 1000000), (mkRat (106571) 125000))]
theorem bittt_node_rpmmpmmppmmmpmpStage1Cut9_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage1CutBox8 bittt_node_rpmmpmmppmmmpmpStage1CutData9 = some bittt_node_rpmmpmmppmmmpmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage1CutData10 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmmppmmmpmpStage1CutBox10 : Box := [((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (101387) 1000000), (mkRat (63279) 250000)), ((mkRat (12619) 100000), (mkRat (99211) 250000)), ((mkRat (420741) 1000000), (mkRat (681131) 1000000)), ((mkRat (135641) 1000000), (mkRat (357387) 1000000)), ((mkRat (156839) 1000000), (mkRat (470747) 1000000)), ((mkRat (508029) 1000000), (mkRat (168999) 200000)), ((mkRat (387339) 500000), 1), ((mkRat (21883) 50000), (mkRat (175327) 200000)), ((mkRat (654727) 1000000), (mkRat (880049) 1000000)), ((mkRat (866471) 1000000), 1), ((mkRat (83531) 200000), (mkRat (43061) 50000)), ((mkRat (366037) 1000000), (mkRat (106571) 125000))]
theorem bittt_node_rpmmpmmppmmmpmpStage1Cut10_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage1CutBox9 bittt_node_rpmmpmmppmmmpmpStage1CutData10 = some bittt_node_rpmmpmmppmmmpmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage1CutData11 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmmppmmmpmpStage1CutBox11 : Box := [((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (101387) 1000000), (mkRat (63279) 250000)), ((mkRat (31731) 250000), (mkRat (99211) 250000)), ((mkRat (420741) 1000000), (mkRat (340083) 500000)), ((mkRat (135641) 1000000), (mkRat (357387) 1000000)), ((mkRat (156839) 1000000), (mkRat (470747) 1000000)), ((mkRat (508029) 1000000), (mkRat (168999) 200000)), ((mkRat (387339) 500000), 1), ((mkRat (21883) 50000), (mkRat (175327) 200000)), ((mkRat (654727) 1000000), (mkRat (880039) 1000000)), ((mkRat (866471) 1000000), 1), ((mkRat (83531) 200000), (mkRat (430589) 500000)), ((mkRat (366037) 1000000), (mkRat (2131) 2500))]
theorem bittt_node_rpmmpmmppmmmpmpStage1Cut11_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage1CutBox10 bittt_node_rpmmpmmppmmmpmpStage1CutData11 = some bittt_node_rpmmpmmppmmmpmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage1CutData12 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmmppmmmpmpStage1CutBox12 : Box := [((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (101387) 1000000), (mkRat (63279) 250000)), ((mkRat (31731) 250000), (mkRat (99211) 250000)), ((mkRat (420843) 1000000), (mkRat (340083) 500000)), ((mkRat (135657) 1000000), (mkRat (357387) 1000000)), ((mkRat (157481) 1000000), (mkRat (117257) 250000)), ((mkRat (509047) 1000000), (mkRat (168999) 200000)), ((mkRat (387339) 500000), 1), ((mkRat (21883) 50000), (mkRat (175327) 200000)), ((mkRat (654727) 1000000), (mkRat (880039) 1000000)), ((mkRat (866471) 1000000), 1), ((mkRat (83531) 200000), (mkRat (430589) 500000)), ((mkRat (366037) 1000000), (mkRat (2131) 2500))]
theorem bittt_node_rpmmpmmppmmmpmpStage1Cut12_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage1CutBox11 bittt_node_rpmmpmmppmmmpmpStage1CutData12 = some bittt_node_rpmmpmmppmmmpmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage1CutData13 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmmppmmmpmpStage1CutBox13 : Box := [((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (101387) 1000000), (mkRat (63279) 250000)), ((mkRat (31731) 250000), (mkRat (99211) 250000)), ((mkRat (420843) 1000000), (mkRat (340083) 500000)), ((mkRat (135657) 1000000), (mkRat (178521) 500000)), ((mkRat (157481) 1000000), (mkRat (117257) 250000)), ((mkRat (509047) 1000000), (mkRat (10557) 12500)), ((mkRat (24209) 31250), 1), ((mkRat (21883) 50000), (mkRat (175327) 200000)), ((mkRat (654727) 1000000), (mkRat (880039) 1000000)), ((mkRat (866471) 1000000), 1), ((mkRat (209041) 500000), (mkRat (430589) 500000)), ((mkRat (366127) 1000000), (mkRat (2131) 2500))]
theorem bittt_node_rpmmpmmppmmmpmpStage1Cut13_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage1CutBox12 bittt_node_rpmmpmmppmmmpmpStage1CutData13 = some bittt_node_rpmmpmmppmmmpmpStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpStage1CutData14 : List Cut := (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.updates.drop 65).take 1
def bittt_node_rpmmpmmppmmmpmpStage1CutBox14 : Box := [((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (101387) 1000000), (mkRat (63279) 250000)), ((mkRat (31731) 250000), (mkRat (99211) 250000)), ((mkRat (420843) 1000000), (mkRat (340083) 500000)), ((mkRat (135657) 1000000), (mkRat (178521) 500000)), ((mkRat (157481) 1000000), (mkRat (117257) 250000)), ((mkRat (509047) 1000000), (mkRat (10557) 12500)), ((mkRat (24209) 31250), 1), ((mkRat (21883) 50000), (mkRat (876513) 1000000)), ((mkRat (654727) 1000000), (mkRat (880039) 1000000)), ((mkRat (866471) 1000000), 1), ((mkRat (209041) 500000), (mkRat (430589) 500000)), ((mkRat (366127) 1000000), (mkRat (2131) 2500))]
theorem bittt_node_rpmmpmmppmmmpmpStage1Cut14_checked : fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage1CutBox13 bittt_node_rpmmpmmppmmmpmpStage1CutData14 = some bittt_node_rpmmpmmppmmmpmpStage1CutBox14 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1.coordinate.updates = some bittt_node_rpmmpmmppmmmpmpStage1.coordinate.final := by
  let chunks := bittt_node_rpmmpmmppmmmpmpStage1CutData1 ++ (bittt_node_rpmmpmmppmmmpmpStage1CutData2 ++ (bittt_node_rpmmpmmppmmmpmpStage1CutData3 ++ (bittt_node_rpmmpmmppmmmpmpStage1CutData4 ++ (bittt_node_rpmmpmmppmmmpmpStage1CutData5 ++ (bittt_node_rpmmpmmppmmmpmpStage1CutData6 ++ (bittt_node_rpmmpmmppmmmpmpStage1CutData7 ++ (bittt_node_rpmmpmmppmmmpmpStage1CutData8 ++ (bittt_node_rpmmpmmppmmmpmpStage1CutData9 ++ (bittt_node_rpmmpmmppmmmpmpStage1CutData10 ++ (bittt_node_rpmmpmmppmmmpmpStage1CutData11 ++ (bittt_node_rpmmpmmppmmmpmpStage1CutData12 ++ (bittt_node_rpmmpmmppmmmpmpStage1CutData13 ++ (bittt_node_rpmmpmmppmmmpmpStage1CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmmppmmmpmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmppmmmpmpStage1CutBox14 = bittt_node_rpmmpmmppmmmpmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage1Input updates = some bittt_node_rpmmpmmppmmmpmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmppmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmpmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmpmpStage1Cut13_checked (bittt_node_rpmmpmmppmmmpmpStage1Cut14_checked)))))))))))))))

theorem bittt_node_rpmmpmmppmmmpmpStage1Coordinate_checked :
    bittt_node_rpmmpmmppmmmpmpStage1.coordinate.check .bittt bittt_node_rpmmpmmppmmmpmpStage1Input bittt_node_rpmmpmmppmmmpmpStage1Facts5 bittt_node_rpmmpmmppmmmpmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmmmpmpStage1Factors_checked bittt_node_rpmmpmmppmmmpmpStage1Cuts_checked

theorem bittt_node_rpmmpmmppmmmpmpStage1_checked : bittt_node_rpmmpmmppmmmpmpStage1.check .bittt bittt_node_rpmmpmmppmmmpmpStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmmmpmpStage1Signs_checked bittt_node_rpmmpmmppmmmpmpStage1Area_checked (bittt_node_rpmmpmmppmmmpmpStage1Records_eq ▸ bittt_node_rpmmpmmppmmmpmpStage1Coordinate_checked)

def bittt_node_rpmmpmmppmmmpmpEndInput : Box := [((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (347) 500), (mkRat (458601) 500000)), ((mkRat (101387) 1000000), (mkRat (63279) 250000)), ((mkRat (31731) 250000), (mkRat (99211) 250000)), ((mkRat (420843) 1000000), (mkRat (340083) 500000)), ((mkRat (135657) 1000000), (mkRat (178521) 500000)), ((mkRat (157481) 1000000), (mkRat (117257) 250000)), ((mkRat (509047) 1000000), (mkRat (10557) 12500)), ((mkRat (24209) 31250), 1), ((mkRat (21883) 50000), (mkRat (876513) 1000000)), ((mkRat (654727) 1000000), (mkRat (880039) 1000000)), ((mkRat (866471) 1000000), 1), ((mkRat (209041) 500000), (mkRat (430589) 500000)), ((mkRat (366127) 1000000), (mkRat (2131) 2500))]

def bittt_node_rpmmpmmppmmmpmpEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmmpmmppmmmpmpEndSignData1 : List SignStep := (bittt_node_rpmmpmmppmmmpmpEnd.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmpmpEndFacts1 : List SFact := bittt_node_rpmmpmmppmmmpmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmpEndFacts0
theorem bittt_node_rpmmpmmppmmmpmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts0 bittt_node_rpmmpmmppmmmpmpEndSignData1 = some bittt_node_rpmmpmmppmmmpmpEndFacts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpEndSignData2 : List SignStep := (bittt_node_rpmmpmmppmmmpmpEnd.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmpmpEndFacts2 : List SFact := bittt_node_rpmmpmmppmmmpmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmpEndFacts1
theorem bittt_node_rpmmpmmppmmmpmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts1 bittt_node_rpmmpmmppmmmpmpEndSignData2 = some bittt_node_rpmmpmmppmmmpmpEndFacts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpEndSignData3 : List SignStep := (bittt_node_rpmmpmmppmmmpmpEnd.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmpmpEndFacts3 : List SFact := bittt_node_rpmmpmmppmmmpmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmpEndFacts2
theorem bittt_node_rpmmpmmppmmmpmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts2 bittt_node_rpmmpmmppmmmpmpEndSignData3 = some bittt_node_rpmmpmmppmmmpmpEndFacts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpEndSignData4 : List SignStep := (bittt_node_rpmmpmmppmmmpmpEnd.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmpmpEndFacts4 : List SFact := bittt_node_rpmmpmmppmmmpmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmpEndFacts3
theorem bittt_node_rpmmpmmppmmmpmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts3 bittt_node_rpmmpmmppmmmpmpEndSignData4 = some bittt_node_rpmmpmmppmmmpmpEndFacts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmpmpEndSignData5 : List SignStep := (bittt_node_rpmmpmmppmmmpmpEnd.signs.drop 32).take 6
def bittt_node_rpmmpmmppmmmpmpEndFacts5 : List SFact := bittt_node_rpmmpmmppmmmpmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmpmpEndFacts4
theorem bittt_node_rpmmpmmppmmmpmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts4 bittt_node_rpmmpmmppmmmpmpEndSignData5 = some bittt_node_rpmmpmmppmmmpmpEndFacts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndSigns_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts0 bittt_node_rpmmpmmppmmmpmpEnd.signs = some bittt_node_rpmmpmmppmmmpmpEndFacts5 := by
  let chunks := bittt_node_rpmmpmmppmmmpmpEndSignData1 ++ (bittt_node_rpmmpmmppmmmpmpEndSignData2 ++ (bittt_node_rpmmpmmppmmmpmpEndSignData3 ++ (bittt_node_rpmmpmmppmmmpmpEndSignData4 ++ (bittt_node_rpmmpmmppmmmpmpEndSignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmpmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts0 steps = some bittt_node_rpmmpmmppmmmpmpEndFacts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmpmpEndSigns1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmpEndSigns2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmpEndSigns3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmpmpEndSigns4_checked (bittt_node_rpmmpmmppmmmpmpEndSigns5_checked)))))

theorem bittt_node_rpmmpmmppmmmpmpEndSeeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndSeeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndSeeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndSeeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndSeeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndSeeds5_checked :
    (listSlice bittt_node_rpmmpmmppmmmpmpEnd.area.seeds (40,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndSeeds_checked : bittt_node_rpmmpmmppmmmpmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmpEndSeeds0_checked, bittt_node_rpmmpmmppmmmpmpEndSeeds1_checked, bittt_node_rpmmpmmppmmmpmpEndSeeds2_checked, bittt_node_rpmmpmmppmmmpmpEndSeeds3_checked, bittt_node_rpmmpmmppmmmpmpEndSeeds4_checked, bittt_node_rpmmpmmppmmmpmpEndSeeds5_checked]

def bittt_node_rpmmpmmppmmmpmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (146032521) 500000000))⟩,
    ⟨18, true, ((mkRat (227190269) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (47072979) 500000000))⟩,
    ⟨34, true, ((mkRat (56222027131) 62500000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (34894128069) 125000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (75227085587) 500000000000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (210314877201) 250000000000))⟩,
    ⟨13, false, ((mkRat (458601) 500000))⟩,
    ⟨23, false, ((mkRat (29019812679) 125000000000))⟩,
    ⟨24, false, ((mkRat (458601) 500000))⟩,
    ⟨25, false, ((mkRat (81869909121) 250000000000))⟩,
    ⟨34, false, ((mkRat (246782889103) 250000000000))⟩,
    ⟨37, false, ((mkRat (24936553367) 31250000000))⟩,
    ⟨45, false, ((mkRat (165736967733) 250000000000))⟩,
    ⟨134, false, ((mkRat (135293728343) 250000000000))⟩,
    ⟨137, false, ((mkRat (387563) 500000))⟩,
    ⟨138, false, ((mkRat (827522551907) 1000000000000))⟩,
    ⟨145, false, ((mkRat (107426466373) 250000000000))⟩,
    ⟨358, false, ((mkRat (516326945771) 1000000000000))⟩,
    ⟨135, true, ((mkRat (64477) 500000))⟩,
    ⟨345, true, ((mkRat (154761) 1000000))⟩,
    ⟨234, true, ((mkRat (27471) 200000))⟩,
    ⟨238, true, ((mkRat (50659) 500000))⟩,
    ⟨346, true, ((mkRat (147901) 1000000))⟩,
    ⟨245, true, ((mkRat (147789) 1000000))⟩,
    ⟨135, true, ((mkRat (146431) 1000000))⟩,
    ⟨56, true, ((mkRat (96199) 500000))⟩,
    ⟨135, true, ((mkRat (163237) 1000000))⟩,
    ⟨258, true, ((mkRat (7507) 40000))⟩,
    ⟨45, true, ((mkRat (189199) 500000))⟩,
    ⟨134, true, ((mkRat (333901) 1000000))⟩,
    ⟨345, true, ((mkRat (24361) 100000))⟩,
    ⟨358, true, ((mkRat (46633) 200000))⟩,
    ⟨25, true, ((mkRat (101033) 1000000))⟩,
    ⟨45, false, ((mkRat (325261) 500000))⟩,
    ⟨26, false, ((mkRat (701769) 1000000))⟩,
    ⟨246, true, ((mkRat (120343) 1000000))⟩,
    ⟨346, true, ((mkRat (40857) 250000))⟩,
    ⟨368, true, ((mkRat (312603) 1000000))⟩,
    ⟨256, true, ((mkRat (103639) 1000000))⟩,
    ⟨368, true, ((mkRat (171411) 500000))⟩,
    ⟨36, false, ((mkRat (45669) 62500))⟩,
    ⟨123, true, ((mkRat (157033) 1000000))⟩,
    ⟨238, true, ((mkRat (102107) 1000000))⟩,
    ⟨245, true, ((mkRat (7737) 50000))⟩,
    ⟨135, true, ((mkRat (6617) 40000))⟩,
    ⟨56, true, ((mkRat (212717) 1000000))⟩,
    ⟨258, true, ((mkRat (96443) 500000))⟩,
    ⟨45, true, ((mkRat (398717) 1000000))⟩,
    ⟨358, true, ((mkRat (7457) 31250))⟩,
    ⟨345, true, ((mkRat (253671) 1000000))⟩,
    ⟨45, false, ((mkRat (640461) 1000000))⟩,
    ⟨345, false, ((mkRat (99083) 200000))⟩,
    ⟨26, false, ((mkRat (139677) 200000))⟩,
    ⟨246, true, ((mkRat (123243) 1000000))⟩,
    ⟨346, true, ((mkRat (167457) 1000000))⟩,
    ⟨256, true, ((mkRat (4169) 40000))⟩,
    ⟨368, true, ((mkRat (172959) 500000))⟩,
    ⟨36, false, ((mkRat (29067) 40000))⟩,
    ⟨123, true, ((mkRat (39429) 250000))⟩,
    ⟨238, true, ((mkRat (102189) 1000000))⟩,
    ⟨25, true, ((mkRat (20779) 200000))⟩,
    ⟨245, true, ((mkRat (31339) 200000))⟩,
    ⟨135, true, ((mkRat (423) 2500))⟩,
    ⟨56, true, ((mkRat (108429) 500000))⟩,
    ⟨258, true, ((mkRat (48763) 250000))⟩,
    ⟨356, true, ((mkRat (36031) 250000))⟩,
    ⟨36, true, ((mkRat (226991) 500000))⟩,
    ⟨45, true, ((mkRat (201429) 500000))⟩,
    ⟨358, true, ((mkRat (240701) 1000000))⟩,
    ⟨345, true, ((mkRat (255581) 1000000))⟩,
    ⟨45, false, ((mkRat (638551) 1000000))⟩,
    ⟨345, false, ((mkRat (245637) 500000))⟩,
    ⟨26, false, ((mkRat (697069) 1000000))⟩,
    ⟨246, true, ((mkRat (123897) 1000000))⟩,
    ⟨346, true, ((mkRat (42059) 250000))⟩,
    ⟨256, true, ((mkRat (26117) 250000))⟩,
    ⟨368, true, ((mkRat (43387) 125000))⟩,
    ⟨36, false, ((mkRat (90737) 125000))⟩,
    ⟨123, true, ((mkRat (158489) 1000000))⟩,
    ⟨238, true, ((mkRat (51141) 500000))⟩,
    ⟨25, true, ((mkRat (4237) 40000))⟩,
    ⟨245, true, ((mkRat (2457) 15625))⟩,
    ⟨135, true, ((mkRat (42563) 250000))⟩,
    ⟨56, true, ((mkRat (871) 4000))⟩,
    ⟨258, true, ((mkRat (49147) 250000))⟩,
    ⟨356, true, ((mkRat (9031) 62500))⟩,
    ⟨36, true, ((mkRat (227623) 500000))⟩,
    ⟨45, true, ((mkRat (323) 800))⟩,
    ⟨358, true, ((mkRat (1211) 5000))⟩,
    ⟨345, true, ((mkRat (64069) 250000))⟩,
    ⟨15, true, ((mkRat (292617) 1000000))⟩,
    ⟨45, false, ((mkRat (19933) 31250))⟩,
    ⟨345, false, ((mkRat (245191) 500000))⟩,
    ⟨26, false, ((mkRat (139269) 200000))⟩,
    ⟨246, true, ((mkRat (7757) 62500))⟩,
    ⟨346, true, ((mkRat (4213) 25000))⟩,
    ⟨256, true, ((mkRat (104641) 1000000))⟩,
    ⟨368, true, ((mkRat (173973) 500000))⟩,
    ⟨36, false, ((mkRat (181403) 250000))⟩,
    ⟨123, true, ((mkRat (19841) 125000))⟩,
    ⟨238, true, ((mkRat (10231) 100000))⟩,
    ⟨25, true, ((mkRat (13299) 125000))⟩,
    ⟨245, true, ((mkRat (157551) 1000000))⟩,
    ⟨135, true, ((mkRat (170511) 1000000))⟩,
    ⟨56, true, ((mkRat (54487) 250000))⟩,
    ⟨258, true, ((mkRat (196941) 1000000))⟩,
    ⟨356, true, ((mkRat (28939) 200000))⟩,
    ⟨36, true, ((mkRat (455643) 1000000))⟩,
    ⟨45, true, ((mkRat (100987) 250000))⟩,
    ⟨358, true, ((mkRat (4851) 20000))⟩,
    ⟨345, true, ((mkRat (256653) 1000000))⟩,
    ⟨45, false, ((mkRat (637479) 1000000))⟩,
    ⟨345, false, ((mkRat (61273) 125000))⟩,
    ⟨26, false, ((mkRat (696081) 1000000))⟩,
    ⟨246, true, ((mkRat (12423) 100000))⟩,
    ⟨346, true, ((mkRat (6747) 40000))⟩,
    ⟨256, true, ((mkRat (104681) 1000000))⟩,
    ⟨368, true, ((mkRat (21759) 62500))⟩,
    ⟨36, false, ((mkRat (725457) 1000000))⟩,
    ⟨123, true, ((mkRat (39697) 250000))⟩,
    ⟨238, true, ((mkRat (102317) 1000000))⟩,
    ⟨25, true, ((mkRat (10653) 100000))⟩,
    ⟨245, true, ((mkRat (3153) 20000))⟩,
    ⟨135, true, ((mkRat (42643) 250000))⟩,
    ⟨56, true, ((mkRat (217993) 1000000))⟩,
    ⟨258, true, ((mkRat (98523) 500000))⟩,
    ⟨356, true, ((mkRat (144741) 1000000))⟩,
    ⟨36, true, ((mkRat (227867) 500000))⟩,
    ⟨45, true, ((mkRat (403993) 1000000))⟩,
    ⟨345, true, ((mkRat (64193) 250000))⟩,
    ⟨15, true, ((mkRat (292787) 1000000))⟩,
    ⟨45, false, ((mkRat (7967) 12500))⟩,
    ⟨345, false, ((mkRat (490139) 1000000))⟩,
    ⟨26, false, ((mkRat (695937) 1000000))⟩,
    ⟨246, true, ((mkRat (124267) 1000000))⟩,
    ⟨346, true, ((mkRat (42181) 250000))⟩,
    ⟨256, true, ((mkRat (104693) 1000000))⟩,
    ⟨36, false, ((mkRat (22669) 31250))⟩,
    ⟨123, true, ((mkRat (158803) 1000000))⟩,
    ⟨238, true, ((mkRat (102319) 1000000))⟩,
    ⟨25, true, ((mkRat (106567) 1000000))⟩,
    ⟨245, true, ((mkRat (1971) 12500))⟩,
    ⟨135, true, ((mkRat (85293) 500000))⟩,
    ⟨56, true, ((mkRat (218003) 1000000))⟩,
    ⟨45, true, ((mkRat (404003) 1000000))⟩,
    ⟨358, true, ((mkRat (242679) 1000000))⟩,
    ⟨345, true, ((mkRat (256819) 1000000))⟩,
    ⟨345, false, ((mkRat (490129) 1000000))⟩,
    ⟨368, true, ((mkRat (348217) 1000000))⟩,
    ⟨123, true, ((mkRat (79403) 500000))⟩,
    ⟨25, true, ((mkRat (106577) 1000000))⟩,
    ⟨135, true, ((mkRat (170589) 1000000))⟩,
    ⟨56, true, ((mkRat (43601) 200000))⟩,
    ⟨258, true, ((mkRat (197081) 1000000))⟩,
    ⟨45, true, ((mkRat (80801) 200000))⟩,
    ⟨256, true, ((mkRat (104697) 1000000))⟩]
theorem bittt_node_rpmmpmmppmmmpmpEndRecords_eq : bittt_node_rpmmpmmppmmmpmpEndRecords = bittt_node_rpmmpmmppmmmpmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmmpmpEndArea0_checked :
    bittt_node_rpmmpmmppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 bittt_node_rpmmpmmppmmmpmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndArea1_checked :
    bittt_node_rpmmpmmppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 bittt_node_rpmmpmmppmmmpmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndArea2_checked :
    bittt_node_rpmmpmmppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 bittt_node_rpmmpmmppmmmpmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndArea3_checked :
    bittt_node_rpmmpmmppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 bittt_node_rpmmpmmppmmmpmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndArea4_checked :
    bittt_node_rpmmpmmppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 bittt_node_rpmmpmmppmmmpmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndArea5_checked :
    bittt_node_rpmmpmmppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 bittt_node_rpmmpmmppmmmpmpEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndArea6_checked :
    bittt_node_rpmmpmmppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 bittt_node_rpmmpmmppmmmpmpEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndArea7_checked :
    bittt_node_rpmmpmmppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 bittt_node_rpmmpmmppmmmpmpEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndArea8_checked :
    bittt_node_rpmmpmmppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 bittt_node_rpmmpmmppmmmpmpEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndArea9_checked :
    bittt_node_rpmmpmmppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 bittt_node_rpmmpmmppmmmpmpEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndArea10_checked :
    bittt_node_rpmmpmmppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 bittt_node_rpmmpmmppmmmpmpEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndArea11_checked :
    bittt_node_rpmmpmmppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 bittt_node_rpmmpmmppmmmpmpEndRecords (132,6) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmpmpEndArea_checked :
    bittt_node_rpmmpmmppmmmpmpEnd.area.check .bittt bittt_node_rpmmpmmppmmmpmpEndInput bittt_node_rpmmpmmppmmmpmpEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmmpmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 6)] bittt_node_rpmmpmmppmmmpmpEndRecords_eq (by decide +kernel) bittt_node_rpmmpmmppmmmpmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmpmpEndArea0_checked, bittt_node_rpmmpmmppmmmpmpEndArea1_checked, bittt_node_rpmmpmmppmmmpmpEndArea2_checked, bittt_node_rpmmpmmppmmmpmpEndArea3_checked, bittt_node_rpmmpmmppmmmpmpEndArea4_checked, bittt_node_rpmmpmmppmmmpmpEndArea5_checked, bittt_node_rpmmpmmppmmmpmpEndArea6_checked, bittt_node_rpmmpmmppmmmpmpEndArea7_checked, bittt_node_rpmmpmmppmmmpmpEndArea8_checked, bittt_node_rpmmpmmppmmmpmpEndArea9_checked, bittt_node_rpmmpmmppmmmpmpEndArea10_checked, bittt_node_rpmmpmmppmmmpmpEndArea11_checked]

theorem bittt_node_rpmmpmmppmmmpmpEnd_checked : bittt_node_rpmmpmmppmmmpmpEnd.check .bittt bittt_node_rpmmpmmppmmmpmpEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rpmmpmmppmmmpmpEndSigns_checked bittt_node_rpmmpmmppmmmpmpEndArea_checked
  rw [← bittt_node_rpmmpmmppmmmpmpEndRecords_eq]
  decide +kernel

def bittt_node_rpmmpmmppmmmpmp : Branch :=
  .refine bittt_node_rpmmpmmppmmmpmpStage0 (.refine bittt_node_rpmmpmmppmmmpmpStage1 (.weighted bittt_node_rpmmpmmppmmmpmpEnd))

theorem bittt_node_rpmmpmmppmmmpmp_checked : bittt_node_rpmmpmmppmmmpmp.check .bittt [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (96423) 250000)), ((mkRat (31947) 250000), (mkRat (123587) 200000)), ((mkRat (187033) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (346531) 1000000), (mkRat (881877) 1000000))] (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  change bittt_node_rpmmpmmppmmmpmpStage0.check .bittt bittt_node_rpmmpmmppmmmpmpStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) && (bittt_node_rpmmpmmppmmmpmpStage1.check .bittt bittt_node_rpmmpmmppmmmpmpStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) && (bittt_node_rpmmpmmppmmmpmpEnd.check .bittt bittt_node_rpmmpmmppmmmpmpEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))))) = true
  rw [bittt_node_rpmmpmmppmmmpmpStage0_checked, bittt_node_rpmmpmmppmmmpmpStage1_checked, bittt_node_rpmmpmmppmmmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
