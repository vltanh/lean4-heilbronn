module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmpppp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmppppStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (1555023483) 28343750000)),
    .box (0, 3, 9) true ((mkRat (-18018097549) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-735786673) 11337500000)),
    .box (0, 4, 9) false ((mkRat (2996057097) 226750000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (401236407) 2000000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (39443452327) 113375000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 6) false .box, ((mkRat (907) 1000))),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (813882097) 1000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (53147943) 62500000))),
    (.cap (0, 4, 7) false .box, ((mkRat (239956279) 250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (8167843) 10000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 4, 8) 5), [51, 8, 13], ⟨areaIndex (4, 5, 8), false, ((mkRat (126157) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [51, 40, 18], ⟨areaIndex (0, 4, 9), false, ((mkRat (126157) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [9, 14, 8, 17, 55], ⟨areaIndex (0, 5, 7), true, ((mkRat (116031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [10, 14, 8, 18, 55], ⟨areaIndex (0, 5, 8), true, ((mkRat (116031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 11, 39, 10, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (23569) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 10, 38, 7, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (1083) 8000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [26, 15, 30, 9, 27, 56, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (3111) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [59, 29, 41, 5, 18, 28, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (16273) 100000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [8, 33, 57, 27, 10, 30, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (66569) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [38, 62, 59, 27, 10, 32, 50], ⟨areaIndex (3, 6, 8), true, ((mkRat (4663) 50000))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [58, 6, 18, 28, 11, 35, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (95737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [32, 62, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (159569) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [34, 62, 16], ⟨areaIndex (0, 3, 9), true, ((mkRat (159569) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [60, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (7761) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [58, 51, 18], ⟨areaIndex (0, 4, 9), false, ((mkRat (629509) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 30, 60], ⟨areaIndex (3, 4, 5), true, ((mkRat (7761) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [29, 64, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (281737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [44, 24, 12, 1, 11, 23, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (112071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [47, 27, 67, 62, 42, 43], ⟨areaIndex (0, 1, 6), false, ((mkRat (165187) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [49, 34, 16, 62, 59, 35, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (48817) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 58, 18, 11, 65, 70, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (140591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 58, 18, 11, 15, 36, 73], ⟨areaIndex (6, 7, 9), true, ((mkRat (115761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [68, 71, 14, 8, 5, 66], ⟨areaIndex (0, 3, 5), true, ((mkRat (170957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [68, 71, 14, 8, 9, 61], ⟨areaIndex (0, 5, 7), true, ((mkRat (15821) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [68, 71, 14, 8, 10, 18], ⟨areaIndex (0, 5, 8), true, ((mkRat (58133) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [68, 71, 14, 8, 47, 29], ⟨areaIndex (3, 4, 5), false, ((mkRat (684699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [79, 60, 30, 27, 5, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (2741) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [52, 39, 74, 29, 47, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (419743) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [32, 80, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (6461) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [51, 8, 78], ⟨areaIndex (4, 5, 8), false, ((mkRat (607519) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [71, 8, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (298071) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 74, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (326591) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 37, 75], ⟨areaIndex (4, 6, 7), true, ((mkRat (301761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 59, 82, 10, 50], ⟨areaIndex (0, 3, 8), true, ((mkRat (351781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 84, 39, 10, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (24031) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 10, 38, 87, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (135879) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [69, 15, 30, 9, 27, 77, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (129237) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [89, 29, 41, 5, 18, 85, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (168979) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [8, 63, 78, 27, 10, 30, 83], ⟨areaIndex (0, 3, 6), true, ((mkRat (138313) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [38, 92, 89, 27, 10, 32, 50], ⟨areaIndex (3, 6, 8), true, ((mkRat (9381) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 41, 85, 18, 82, 88, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (72599) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [32, 92, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (324313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [90, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (315237) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [88, 51, 18], ⟨areaIndex (0, 4, 9), false, ((mkRat (627661) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 30, 90], ⟨areaIndex (3, 4, 5), true, ((mkRat (315237) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 94, 88], ⟨areaIndex (3, 4, 8), true, ((mkRat (167161) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [72, 24, 12, 1, 84, 23, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (11609) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [47, 27, 96, 92, 42, 43], ⟨areaIndex (0, 1, 6), false, ((mkRat (164563) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [81, 34, 16, 92, 89, 35, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (391) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 88, 18, 84, 95, 85, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (146819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 88, 18, 84, 15, 86, 102], ⟨areaIndex (6, 7, 9), true, ((mkRat (118503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [97, 100, 14, 8, 9, 91], ⟨areaIndex (0, 5, 7), true, ((mkRat (63933) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [97, 100, 14, 8, 10, 18], ⟨areaIndex (0, 5, 8), true, ((mkRat (116609) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [51, 8, 106], ⟨areaIndex (4, 5, 8), false, ((mkRat (75897) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [100, 8, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (30209) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 103, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (332819) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 37, 104], ⟨areaIndex (4, 6, 7), true, ((mkRat (304503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 89, 95, 10, 50], ⟨areaIndex (0, 3, 8), true, ((mkRat (176567) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 108, 39, 10, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (96513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 10, 38, 111, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (27211) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [98, 15, 30, 9, 27, 105, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (129933) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [113, 29, 41, 5, 18, 109, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (169811) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [8, 93, 106, 27, 10, 30, 107], ⟨areaIndex (0, 3, 6), true, ((mkRat (4329) 31250))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [38, 116, 113, 27, 10, 32, 50], ⟨areaIndex (3, 6, 8), true, ((mkRat (11731) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 41, 109, 18, 95, 112, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (146059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [99, 5, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (177797) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [32, 116, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (20283) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [114, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (315933) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [112, 51, 18], ⟨areaIndex (0, 4, 9), false, ((mkRat (78409) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 30, 114], ⟨areaIndex (3, 4, 5), true, ((mkRat (315933) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 118, 112], ⟨areaIndex (3, 4, 8), true, ((mkRat (83893) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [101, 24, 12, 1, 108, 23, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (14579) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [47, 27, 121, 116, 42, 43], ⟨areaIndex (0, 1, 6), false, ((mkRat (411343) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [81, 34, 16, 116, 113, 35, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (97769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, true⟩, [50, 39, 115, 108, 47, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (839441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 112, 18, 108, 120, 109, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (147663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 112, 18, 108, 15, 110, 127], ⟨areaIndex (6, 7, 9), true, ((mkRat (23769) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [122, 125, 14, 8, 9, 115], ⟨areaIndex (0, 5, 7), true, ((mkRat (128069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [122, 125, 14, 8, 10, 18], ⟨areaIndex (0, 5, 8), true, ((mkRat (116681) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [51, 8, 132], ⟨areaIndex (4, 5, 8), false, ((mkRat (9486) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [125, 8, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (37829) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 129, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (333663) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 37, 130], ⟨areaIndex (4, 6, 7), true, ((mkRat (60969) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 134, 39, 10, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (48283) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 10, 38, 119, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (1091) 8000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [123, 15, 30, 9, 27, 131, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (32509) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [138, 29, 41, 5, 18, 135, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (84981) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [8, 117, 132, 27, 10, 30, 133], ⟨areaIndex (0, 3, 6), true, ((mkRat (138561) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [38, 141, 138, 27, 10, 32, 50], ⟨areaIndex (3, 6, 8), true, ((mkRat (46941) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 41, 135, 18, 120, 137, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (146181) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [124, 5, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (89211) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [32, 141, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (324561) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [139, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (79009) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [137, 51, 18], ⟨areaIndex (0, 4, 9), false, ((mkRat (627219) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 30, 139], ⟨areaIndex (3, 4, 5), true, ((mkRat (79009) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 143, 137], ⟨areaIndex (3, 4, 8), true, ((mkRat (335747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [126, 24, 12, 1, 134, 23, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (116697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [47, 27, 146, 141, 42, 43], ⟨areaIndex (0, 1, 6), false, ((mkRat (411333) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [128, 34, 16, 141, 138, 35, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (19561) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, true⟩, [50, 39, 140, 134, 47, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (839341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 137, 18, 134, 145, 135, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (73889) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 137, 18, 134, 15, 136, 152], ⟨areaIndex (6, 7, 9), true, ((mkRat (118901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [147, 150, 14, 8, 9, 140], ⟨areaIndex (0, 5, 7), true, ((mkRat (64051) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [147, 150, 14, 8, 10, 18], ⟨areaIndex (0, 5, 8), true, ((mkRat (116691) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [51, 8, 157], ⟨areaIndex (4, 5, 8), false, ((mkRat (303547) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [150, 8, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (302697) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 154, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (166889) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 37, 155], ⟨areaIndex (4, 6, 7), true, ((mkRat (304901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 5, 160, 2, 48], ⟨areaIndex (2, 3, 4), true, ((mkRat (66951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 159, 39, 10, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (24143) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 10, 38, 144, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (136537) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [148, 15, 30, 9, 27, 156, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (130051) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [19, 157, 21, 4, 20, 10, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (13327) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [2, 21, 162, 1, 5, 20, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (99041) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [164, 29, 41, 5, 18, 160, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (84999) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [8, 142, 157, 27, 10, 30, 158], ⟨areaIndex (0, 3, 6), true, ((mkRat (13857) 100000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [38, 169, 164, 27, 10, 32, 50], ⟨areaIndex (3, 6, 8), true, ((mkRat (93899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [166, 3, 8], ⟨areaIndex (0, 2, 4), true, ((mkRat (36577) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [149, 5, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (357019) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [32, 169, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (32457) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [34, 169, 16], ⟨areaIndex (0, 3, 9), true, ((mkRat (32457) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [165, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (316051) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [163, 51, 18], ⟨areaIndex (0, 4, 9), false, ((mkRat (627213) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 30, 165], ⟨areaIndex (3, 4, 5), true, ((mkRat (316051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [151, 24, 12, 1, 159, 23, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (23341) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [47, 27, 175, 169, 42, 43], ⟨areaIndex (0, 1, 6), false, ((mkRat (41133) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [153, 34, 16, 169, 164, 35, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (97823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, true⟩, [50, 39, 168, 159, 47, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (839329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 163, 18, 159, 173, 160, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (73897) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 163, 18, 159, 15, 161, 180], ⟨areaIndex (6, 7, 9), true, ((mkRat (59457) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [176, 178, 14, 8, 5, 174], ⟨areaIndex (0, 3, 5), true, ((mkRat (43097) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [176, 178, 14, 8, 9, 168], ⟨areaIndex (0, 5, 7), true, ((mkRat (128109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [176, 178, 14, 8, 10, 18], ⟨areaIndex (0, 5, 8), true, ((mkRat (29173) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [51, 8, 186], ⟨areaIndex (4, 5, 8), false, ((mkRat (607093) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [178, 8, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (60541) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 182, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (166897) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 37, 183], ⟨areaIndex (4, 6, 7), true, ((mkRat (152457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 188, 39, 10, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (96573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 10, 38, 172, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (1707) 12500))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [177, 15, 30, 9, 27, 185, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (65027) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [8, 170, 186, 27, 10, 30, 187], ⟨areaIndex (0, 3, 6), true, ((mkRat (138573) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 41, 189, 18, 173, 191, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (731) 5000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [32, 194, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (324573) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [34, 194, 16], ⟨areaIndex (0, 3, 9), true, ((mkRat (324573) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [193, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (158027) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [191, 51, 18], ⟨areaIndex (0, 4, 9), false, ((mkRat (156803) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 30, 193], ⟨areaIndex (3, 4, 5), true, ((mkRat (158027) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 195, 191], ⟨areaIndex (3, 4, 8), true, ((mkRat (335773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [179, 24, 12, 1, 188, 23, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (58353) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [47, 200, 8, 184, 10, 201], ⟨areaIndex (4, 5, 8), true, ((mkRat (126377) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [48, 32, 15, 194, 18, 195, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (99079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [181, 34, 16, 194, 192, 35, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (48913) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 191, 18, 188, 196, 189, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (147797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 191, 18, 188, 15, 190, 205], ⟨areaIndex (6, 7, 9), true, ((mkRat (118917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [199, 202, 14, 8, 5, 197], ⟨areaIndex (0, 3, 5), true, ((mkRat (172389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [199, 202, 14, 8, 199], ⟨areaIndex (0, 4, 5), false, ((mkRat (208753) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [199, 202, 14, 8, 15, 190, 207], ⟨areaIndex (5, 6, 7), true, ((mkRat (16033) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [167, 208, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (36443) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [202, 8, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (151353) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 206, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (333797) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [30, 32, 210], ⟨areaIndex (3, 5, 7), true, ((mkRat (39283) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 37, 207], ⟨areaIndex (4, 6, 7), true, ((mkRat (304917) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [191, 37, 204], ⟨areaIndex (4, 6, 8), true, ((mkRat (72163) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 41, 213, 18, 196, 191, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (146201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [201, 5, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (71409) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 217, 191], ⟨areaIndex (3, 4, 8), true, ((mkRat (167887) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [219, 1, 10, 167, 218, 21, 47], ⟨areaIndex (1, 5, 8), true, ((mkRat (16791) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [220, 1, 186], ⟨areaIndex (0, 1, 8), true, ((mkRat (17201) 50000))⟩⟩]⟩,
   ⟨[⟨.endpoint 171 (0, 2, 4) true, [((mkRat (-36577) 125000), []), (1, [1])]⟩,
    ⟨.endpoint 211 (0, 1, 3) false, [((mkRat (-36443) 100000), []), (1, [0])]⟩,
    ⟨.endpoint 10 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 221 (0, 1, 8) false, [((mkRat (-17201) 50000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 35 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 22 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 20 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 214 (3, 5, 7) false, [((mkRat (-39283) 125000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 203 (4, 5, 8) true, [((mkRat (-126377) 500000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 32 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 216 (4, 6, 8) true, [((mkRat (-72163) 250000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 206 (3, 7, 9) true, [((mkRat (-147797) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 191 (4, 8, 9) false, [((mkRat (-96573) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 39 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 217 (3, 8, 9) true, [((mkRat (-146201) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 30 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 209 (0, 4, 5) false, [((mkRat (208753) 500000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 186 (0, 5, 8) false, [((mkRat (-29173) 250000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 198 (0, 4, 6) false, [((mkRat (-158027) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 212 (0, 4, 9) false, [((mkRat (-151353) 500000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 215 (4, 6, 7) true, [((mkRat (-304917) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 31 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 25 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 38 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 8 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩],
    [⟨0, 1, true, ((mkRat (36577) 125000))⟩,
    ⟨1, 0, true, ((mkRat (36443) 100000))⟩,
    ⟨2, 3, false, ((mkRat (267683) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (759369) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (389977) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (841127) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (479483) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (978077) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (776487) 1000000))⟩,
    ⟨7, 4, false, ((mkRat (24071) 40000))⟩,
    ⟨8, 5, false, ((mkRat (169929) 250000))⟩,
    ⟨9, 6, false, ((mkRat (441077) 500000))⟩,
    ⟨10, 7, false, ((mkRat (634227) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (812717) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (7021) 8000))⟩,
    ⟨13, 13, false, ((mkRat (432571) 500000))⟩,
    ⟨14, 12, false, ((mkRat (397943) 500000))⟩,
    ⟨15, 7, true, ((mkRat (52747) 250000))⟩,
    ⟨16, 4, false, ((mkRat (119891) 200000))⟩,
    ⟨17, 5, true, ((mkRat (44149) 200000))⟩,
    ⟨18, 6, true, ((mkRat (13427) 40000))⟩,
    ⟨19, 12, true, ((mkRat (342077) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (63229) 100000))⟩,
    ⟨21, 13, true, ((mkRat (17447) 40000))⟩,
    ⟨22, 1, false, ((mkRat (978077) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (175443) 200000))⟩,
    ⟨24, 2, true, ((mkRat (23771) 250000))⟩,
    ⟨25, 3, true, ((mkRat (23771) 250000))⟩,
    ⟨26, 1, false, ((mkRat (909141) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (481567) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (440921) 500000))⟩,
    ⟨27, 9, false, ((mkRat (440897) 500000))⟩,
    ⟨5, 0, false, ((mkRat (489033) 500000))⟩,
    ⟨8, 5, false, ((mkRat (33937) 50000))⟩,
    ⟨9, 6, false, ((mkRat (881787) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (172993) 200000))⟩,
    ⟨14, 12, false, ((mkRat (7939) 10000))⟩,
    ⟨15, 7, true, ((mkRat (27051) 125000))⟩,
    ⟨28, 4, true, ((mkRat (113989) 1000000))⟩,
    ⟨16, 4, false, ((mkRat (299597) 500000))⟩,
    ⟨17, 5, true, ((mkRat (111593) 500000))⟩,
    ⟨18, 6, true, ((mkRat (33663) 100000))⟩,
    ⟨19, 12, true, ((mkRat (344179) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (157873) 250000))⟩,
    ⟨21, 13, true, ((mkRat (439777) 1000000))⟩,
    ⟨29, 2, false, ((mkRat (80209) 200000))⟩,
    ⟨23, 8, true, ((mkRat (438791) 500000))⟩,
    ⟨23, 10, false, ((mkRat (881787) 1000000))⟩,
    ⟨30, 11, true, ((mkRat (703703) 1000000))⟩,
    ⟨24, 2, true, ((mkRat (51147) 500000))⟩,
    ⟨2, 3, false, ((mkRat (33357) 125000))⟩,
    ⟨2, 10, true, ((mkRat (76091) 100000))⟩,
    ⟨3, 0, true, ((mkRat (390139) 1000000))⟩,
    ⟨26, 1, false, ((mkRat (36347) 40000))⟩,
    ⟨4, 9, true, ((mkRat (122817) 250000))⟩,
    ⟨4, 10, false, ((mkRat (880693) 1000000))⟩,
    ⟨27, 9, false, ((mkRat (881621) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (195461) 200000))⟩,
    ⟨7, 4, false, ((mkRat (2387) 4000))⟩,
    ⟨8, 5, false, ((mkRat (67827) 100000))⟩,
    ⟨9, 6, false, ((mkRat (880667) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (864643) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (24759) 31250))⟩,
    ⟨15, 7, true, ((mkRat (223541) 1000000))⟩,
    ⟨28, 4, true, ((mkRat (114221) 1000000))⟩,
    ⟨17, 5, true, ((mkRat (111883) 500000))⟩,
    ⟨18, 6, true, ((mkRat (337309) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (344521) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (631357) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (89151) 200000))⟩,
    ⟨23, 8, true, ((mkRat (880243) 1000000))⟩,
    ⟨23, 10, false, ((mkRat (880667) 1000000))⟩,
    ⟨30, 11, true, ((mkRat (708029) 1000000))⟩],
    [((mkRat (390139) 1000000), (mkRat (195461) 200000)), ((mkRat (36577) 125000), (mkRat (36347) 40000)), ((mkRat (51147) 500000), (mkRat (80209) 200000)), ((mkRat (23771) 250000), (mkRat (33357) 125000)), ((mkRat (114221) 1000000), (mkRat (2387) 4000)), ((mkRat (111883) 500000), (mkRat (67827) 100000)), ((mkRat (337309) 1000000), (mkRat (880667) 1000000)), ((mkRat (223541) 1000000), (mkRat (631357) 1000000)), ((mkRat (880243) 1000000), 1), ((mkRat (122817) 250000), (mkRat (881621) 1000000)), ((mkRat (76091) 100000), (mkRat (880667) 1000000)), ((mkRat (708029) 1000000), 1), ((mkRat (344521) 1000000), (mkRat (24759) 31250)), ((mkRat (89151) 200000), (mkRat (864643) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmppppStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (12446083) 800000000)),
    .box (0, 3, 9) true ((mkRat (-800074119) 6250000000)),
    .box (0, 4, 6) false ((mkRat (-21103449551) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-14223228449) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-230038291) 4000000000)),
    .box (3, 6, 8) false ((mkRat (10841899583) 200000000000)),
    .box (4, 5, 7) true ((mkRat (1302171221) 500000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (690311490733) 1000000000000)),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (22324468387) 25000000000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (70968380597) 200000000000))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (4978349437) 50000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (78489616393) 500000000000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (195461) 200000))),
    (.cap (0, 2, 4) true .box, ((mkRat (36347) 40000))),
    (.cap (0, 3, 4) true .box, ((mkRat (123784184663) 125000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (395788711279) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (414700284413) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (59580517093) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (203336192641) 250000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (353056327503) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (352611286299) 500000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (690311490733) 1000000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [47, 38, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (125469) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [4, 13, 7, 8, 51], ⟨areaIndex (0, 3, 5), true, ((mkRat (86869) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [9, 13, 8, 16, 51], ⟨areaIndex (0, 5, 7), true, ((mkRat (116667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [10, 13, 8, 17, 51], ⟨areaIndex (0, 5, 8), true, ((mkRat (116667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [26, 52, 29, 4, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (70247) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [36, 11, 37, 10, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (94923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [33, 10, 36, 6, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (69157) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [25, 14, 29, 9, 26, 53, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (128021) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [2, 20, 23, 1, 4, 19, 42], ⟨areaIndex (1, 3, 5), true, ((mkRat (58489) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [57, 28, 40, 4, 17, 27, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (21599) 125000))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [56, 5, 17, 27, 11, 33, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (24091) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 40, 27, 17, 5, 56, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (35529) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [28, 4, 51], ⟨areaIndex (0, 3, 9), true, ((mkRat (358633) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [31, 55, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (163247) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [56, 47, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (312711) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 29, 58], ⟨areaIndex (3, 4, 5), true, ((mkRat (314021) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 61, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (70591) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 62, 56], ⟨areaIndex (3, 4, 8), true, ((mkRat (330039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 59, 52, 1, 11, 22, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (115263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [43, 66, 8, 52, 10, 68], ⟨areaIndex (4, 5, 8), true, ((mkRat (125533) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [44, 31, 14, 55, 13, 30, 39], ⟨areaIndex (5, 6, 9), true, ((mkRat (28713) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [45, 32, 15, 55, 57, 33, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (98081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [47, 70, 54, 8, 46, 36], ⟨areaIndex (4, 5, 7), false, ((mkRat (696913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [47, 56, 17, 11, 64, 67, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (70951) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [47, 56, 17, 11, 14, 34, 72], ⟨areaIndex (6, 7, 9), true, ((mkRat (11601) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [65, 69, 13, 8, 4, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (93057) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [65, 69, 13, 8, 9, 60], ⟨areaIndex (0, 5, 7), true, ((mkRat (128891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [65, 69, 13, 8, 10, 17], ⟨areaIndex (0, 5, 8), true, ((mkRat (58513) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [65, 69, 13, 8, 43, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (340969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [65, 69, 13, 8, 14, 34, 75], ⟨areaIndex (5, 6, 7), true, ((mkRat (124079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [79, 58, 29, 26, 4, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (73581) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [50, 80, 31, 29, 4, 8, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (158879) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [73, 39, 37, 69, 82, 12, 14], ⟨areaIndex (0, 6, 9), true, ((mkRat (7687) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [31, 81, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (166581) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [32, 81, 83], ⟨areaIndex (0, 3, 9), true, ((mkRat (181577) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [69, 8, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (301263) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 74, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (163951) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [29, 32, 71], ⟨areaIndex (3, 5, 9), true, ((mkRat (75213) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [37, 35, 75], ⟨areaIndex (4, 6, 7), true, ((mkRat (30201) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [4, 13, 85, 8, 65], ⟨areaIndex (0, 3, 5), true, ((mkRat (93393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 57, 84, 10, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (372107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [26, 90, 29, 4, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (73627) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [36, 86, 37, 10, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (48547) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [33, 10, 36, 91, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (140591) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [66, 14, 29, 9, 26, 77, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (33393) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [94, 28, 40, 4, 17, 87, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (179541) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 40, 87, 17, 84, 93, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (76519) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [68, 4, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (51209) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [31, 92, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (166627) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [32, 92, 83], ⟨areaIndex (0, 3, 9), true, ((mkRat (181623) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [93, 47, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (623251) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 29, 95], ⟨areaIndex (3, 4, 5), true, ((mkRat (79893) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 97, 93], ⟨areaIndex (3, 4, 8), true, ((mkRat (85783) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 59, 90, 1, 86, 22, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (117927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [43, 102, 8, 90, 10, 103], ⟨areaIndex (4, 5, 8), true, ((mkRat (128093) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [44, 31, 14, 92, 13, 88, 39], ⟨areaIndex (5, 6, 9), true, ((mkRat (117419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [45, 32, 83, 92, 94, 33, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (3073) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [47, 105, 78, 8, 46, 36], ⟨areaIndex (4, 5, 7), false, ((mkRat (174123) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [47, 93, 17, 86, 99, 87, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (148539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [47, 93, 17, 86, 14, 89, 107], ⟨areaIndex (6, 7, 9), true, ((mkRat (951) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [101, 104, 13, 8, 4, 100], ⟨areaIndex (0, 3, 5), true, ((mkRat (3749) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [101, 104, 13, 8, 9, 96], ⟨areaIndex (0, 5, 7), true, ((mkRat (130347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [101, 104, 13, 8, 10, 17], ⟨areaIndex (0, 5, 8), true, ((mkRat (58717) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [101, 104, 13, 8, 43, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (21277) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [101, 104, 13, 8, 14, 89, 110], ⟨areaIndex (5, 6, 7), true, ((mkRat (8003) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [114, 95, 29, 26, 4, 111], ⟨areaIndex (0, 3, 6), true, ((mkRat (147577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [50, 115, 31, 29, 4, 8, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (161179) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [108, 39, 37, 104, 117, 12, 14], ⟨areaIndex (0, 6, 9), true, ((mkRat (989) 8000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [31, 116, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (333577) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [32, 116, 118], ⟨areaIndex (0, 3, 9), true, ((mkRat (182101) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [104, 8, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (303927) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 109, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (334539) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [29, 32, 106], ⟨areaIndex (3, 5, 9), true, ((mkRat (303419) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [37, 35, 110], ⟨areaIndex (4, 6, 7), true, ((mkRat (2439) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [4, 13, 120, 8, 101], ⟨areaIndex (0, 3, 5), true, ((mkRat (187593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [26, 125, 29, 4, 114], ⟨areaIndex (0, 3, 6), true, ((mkRat (36899) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [36, 121, 37, 10, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (48677) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [33, 10, 36, 98, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (18193) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [102, 14, 29, 9, 26, 112, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (26879) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [128, 28, 40, 4, 17, 122, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (18107) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 40, 122, 17, 119, 127, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (153819) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [103, 4, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (84553) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [31, 126, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (83399) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [32, 126, 118], ⟨areaIndex (0, 3, 9), true, ((mkRat (364221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [127, 47, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (622991) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 29, 129], ⟨areaIndex (3, 4, 5), true, ((mkRat (64079) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 131, 127], ⟨areaIndex (3, 4, 8), true, ((mkRat (344173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 59, 125, 1, 121, 22, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (59123) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [43, 136, 8, 125, 10, 137], ⟨areaIndex (4, 5, 8), true, ((mkRat (12843) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [44, 31, 14, 126, 13, 123, 39], ⟨areaIndex (5, 6, 9), true, ((mkRat (117721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [45, 32, 118, 126, 128, 33, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (98891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [47, 139, 113, 8, 46, 36], ⟨areaIndex (4, 5, 7), false, ((mkRat (348007) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [47, 127, 17, 121, 133, 122, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (18677) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [47, 127, 17, 121, 14, 124, 141], ⟨areaIndex (6, 7, 9), true, ((mkRat (119427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [135, 138, 13, 8, 4, 134], ⟨areaIndex (0, 3, 5), true, ((mkRat (93837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [135, 138, 13, 8, 9, 130], ⟨areaIndex (0, 5, 7), true, ((mkRat (13063) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [135, 138, 13, 8, 10, 17], ⟨areaIndex (0, 5, 8), true, ((mkRat (117483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [135, 138, 13, 8, 43, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (136147) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [135, 138, 13, 8, 14, 124, 144], ⟨areaIndex (5, 6, 7), true, ((mkRat (128573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [148, 129, 29, 26, 4, 145], ⟨areaIndex (0, 3, 6), true, ((mkRat (29527) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [50, 149, 31, 29, 4, 8, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (161483) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [142, 39, 37, 138, 151, 12, 14], ⟨areaIndex (0, 6, 9), true, ((mkRat (123727) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [31, 150, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (66727) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [32, 150, 152], ⟨areaIndex (0, 3, 9), true, ((mkRat (182181) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [138, 8, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (152123) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 143, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (41927) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [29, 32, 140], ⟨areaIndex (3, 5, 9), true, ((mkRat (303721) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [37, 35, 144], ⟨areaIndex (4, 6, 7), true, ((mkRat (305427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [4, 13, 154, 8, 135], ⟨areaIndex (0, 3, 5), true, ((mkRat (37539) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [26, 159, 29, 4, 148], ⟨areaIndex (0, 3, 6), true, ((mkRat (73819) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [36, 155, 37, 10, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (19477) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [33, 10, 36, 132, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (147271) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [136, 14, 29, 9, 26, 146, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (5381) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [162, 28, 40, 4, 17, 156, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (181413) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 40, 156, 17, 153, 161, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (153921) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [137, 4, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (211903) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [31, 160, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (166819) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [32, 160, 152], ⟨areaIndex (0, 3, 9), true, ((mkRat (72873) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [161, 47, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (7787) 12500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 29, 163], ⟨areaIndex (3, 4, 5), true, ((mkRat (12821) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 165, 161], ⟨areaIndex (3, 4, 8), true, ((mkRat (172153) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 59, 159, 1, 155, 22, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (29571) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [43, 170, 8, 159, 10, 171], ⟨areaIndex (4, 5, 8), true, ((mkRat (64241) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [44, 31, 14, 160, 13, 157, 39], ⟨areaIndex (5, 6, 9), true, ((mkRat (29439) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [45, 32, 152, 160, 162, 33, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (19817) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [47, 173, 147, 8, 46, 36], ⟨areaIndex (4, 5, 7), false, ((mkRat (173989) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [47, 161, 17, 155, 167, 156, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (149531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [47, 161, 17, 155, 14, 158, 175], ⟨areaIndex (6, 7, 9), true, ((mkRat (23913) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [169, 172, 13, 8, 4, 168], ⟨areaIndex (0, 3, 5), true, ((mkRat (37541) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [169, 172, 13, 8, 9, 164], ⟨areaIndex (0, 5, 7), true, ((mkRat (2042) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [169, 172, 13, 8, 10, 17], ⟨areaIndex (0, 5, 8), true, ((mkRat (117489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [169, 172, 13, 8, 43, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (8509) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [169, 172, 13, 8, 14, 158, 178], ⟨areaIndex (5, 6, 7), true, ((mkRat (64339) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [182, 163, 29, 26, 4, 179], ⟨areaIndex (0, 3, 6), true, ((mkRat (147643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [50, 183, 31, 29, 4, 8, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (20193) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [176, 39, 37, 172, 185, 12, 14], ⟨areaIndex (0, 6, 9), true, ((mkRat (61873) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [31, 184, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (333643) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [32, 184, 186], ⟨areaIndex (0, 3, 9), true, ((mkRat (364389) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [172, 8, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (76071) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 177, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (335531) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [29, 32, 174], ⟨areaIndex (3, 5, 9), true, ((mkRat (75939) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [37, 35, 178], ⟨areaIndex (4, 6, 7), true, ((mkRat (61113) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [4, 13, 188, 8, 169], ⟨areaIndex (0, 3, 5), true, ((mkRat (187709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [36, 189, 37, 10, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (97389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [33, 10, 36, 166, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (9213) 62500))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [18, 193, 20, 2, 19, 4, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (112949) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [170, 14, 29, 9, 26, 180, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (134547) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [195, 28, 40, 4, 17, 190, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (90723) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 40, 190, 17, 187, 194, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (30787) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [196, 3, 8], ⟨areaIndex (0, 2, 4), true, ((mkRat (298949) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [171, 4, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (423939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [194, 47, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (155739) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 29, 197], ⟨areaIndex (3, 4, 5), true, ((mkRat (320547) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 199, 194], ⟨areaIndex (3, 4, 8), true, ((mkRat (86081) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 59, 193, 1, 189, 22, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (118289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [43, 203, 8, 193, 10, 204], ⟨areaIndex (4, 5, 8), true, ((mkRat (256981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [44, 31, 14, 184, 13, 191, 39], ⟨areaIndex (5, 6, 9), true, ((mkRat (117761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [44, 31, 14, 184, 17, 199, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (100159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [45, 32, 186, 184, 195, 33, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (991) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [47, 206, 181, 8, 46, 36], ⟨areaIndex (4, 5, 7), false, ((mkRat (695949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [47, 194, 17, 189, 187, 190, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (29909) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [47, 194, 17, 189, 14, 192, 209], ⟨areaIndex (6, 7, 9), true, ((mkRat (119587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [202, 205, 13, 8, 4, 188], ⟨areaIndex (0, 3, 5), true, ((mkRat (18771) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [202, 205, 13, 8, 9, 198], ⟨areaIndex (0, 5, 7), true, ((mkRat (130693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [202, 205, 13, 8, 43, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (340359) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [202, 205, 13, 8, 14, 192, 212], ⟨areaIndex (5, 6, 7), true, ((mkRat (64351) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [215, 197, 29, 26, 4, 213], ⟨areaIndex (0, 3, 6), true, ((mkRat (36911) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [50, 216, 31, 29, 4, 8, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (80779) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [210, 39, 37, 205, 218, 12, 14], ⟨areaIndex (0, 6, 9), true, ((mkRat (99) 800))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [31, 217, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (83411) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [32, 217, 219], ⟨areaIndex (0, 3, 9), true, ((mkRat (182197) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [205, 8, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (304289) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 211, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (67109) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [29, 32, 207], ⟨areaIndex (3, 5, 9), true, ((mkRat (303761) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [37, 35, 212], ⟨areaIndex (4, 6, 7), true, ((mkRat (305587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [36, 222, 37, 10, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (9739) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [33, 10, 36, 201, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (73713) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [203, 14, 29, 9, 26, 214, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (2691) 20000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [227, 28, 40, 4, 17, 223, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (3629) 20000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 40, 223, 17, 220, 226, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (9621) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [204, 4, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (423957) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [226, 47, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (124591) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 29, 228], ⟨areaIndex (3, 4, 5), true, ((mkRat (6411) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 230, 226], ⟨areaIndex (3, 4, 8), true, ((mkRat (172163) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [226, 35, 208], ⟨areaIndex (4, 6, 8), true, ((mkRat (290549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 59, 213, 1, 222, 22, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (11829) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [45, 32, 219, 217, 227, 33, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (49551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [47, 226, 17, 222, 220, 223, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (149547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [47, 226, 17, 222, 14, 225, 237], ⟨areaIndex (6, 7, 9), true, ((mkRat (11959) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [232, 236, 13, 8, 4, 221], ⟨areaIndex (0, 3, 5), true, ((mkRat (187711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [232, 236, 13, 8, 232], ⟨areaIndex (0, 4, 5), false, ((mkRat (82333) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [232, 236, 13, 8, 9, 229], ⟨areaIndex (0, 5, 7), true, ((mkRat (65347) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [232, 236, 13, 8, 10, 17], ⟨areaIndex (0, 5, 8), true, ((mkRat (11749) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [232, 236, 13, 8, 14, 225, 239], ⟨areaIndex (5, 6, 7), true, ((mkRat (64353) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [50, 244, 31, 29, 4, 8, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (4039) 12500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [210, 39, 37, 236, 245, 12, 14], ⟨areaIndex (0, 6, 9), true, ((mkRat (123751) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [59, 240, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (397689) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [236, 8, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (30429) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [28, 238, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (335547) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [29, 31, 244], ⟨areaIndex (3, 5, 7), true, ((mkRat (157353) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [37, 35, 239], ⟨areaIndex (4, 6, 7), true, ((mkRat (30559) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [233, 14, 29, 9, 26, 242, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (134551) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [234, 1, 10, 59, 231, 20, 43], ⟨areaIndex (1, 5, 8), true, ((mkRat (38533) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 40, 249, 17, 220, 226, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (153937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [253, 1, 243], ⟨areaIndex (0, 1, 8), true, ((mkRat (182311) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 29, 252], ⟨areaIndex (3, 4, 5), true, ((mkRat (320551) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 254, 226], ⟨areaIndex (3, 4, 8), true, ((mkRat (344327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [43, 256, 8, 240, 10, 257], ⟨areaIndex (4, 5, 8), true, ((mkRat (32123) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [257, 4, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (10599) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [33, 10, 36, 259, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (147429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [45, 32, 246, 217, 260, 33, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (99103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [47, 226, 17, 248, 14, 251, 261], ⟨areaIndex (6, 7, 9), true, ((mkRat (119591) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [37, 35, 262], ⟨areaIndex (4, 6, 7), true, ((mkRat (305591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [232, 236, 13, 8, 14, 263, 262], ⟨areaIndex (5, 6, 7), true, ((mkRat (128707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [50, 264, 31, 29, 4, 8, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (161561) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 200 (0, 2, 4) true, [((mkRat (-298949) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 247 (0, 1, 3) false, [((mkRat (-397689) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 10 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 255 (0, 1, 8) false, [((mkRat (-182311) 500000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 24 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 33 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 36 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 21 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 250 (3, 5, 7) false, [((mkRat (-157353) 500000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 258 (4, 5, 8) true, [((mkRat (-32123) 125000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 31 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 235 (4, 6, 8) true, [((mkRat (-290549) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 37 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 254 (3, 8, 9) true, [((mkRat (-153937) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 29 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 8 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 241 (0, 4, 5) false, [((mkRat (82333) 200000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 243 (0, 5, 8) false, [((mkRat (-11749) 100000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 265 (0, 4, 6) false, [((mkRat (-161561) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 248 (0, 4, 9) false, [((mkRat (-30429) 100000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 263 (4, 6, 7) true, [((mkRat (-305591) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 224 (3, 5, 9) false, [((mkRat (-303761) 1000000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩],
    [⟨0, 2, true, ((mkRat (51173) 500000))⟩,
    ⟨1, 1, true, ((mkRat (298949) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (397689) 1000000))⟩,
    ⟨3, 3, false, ((mkRat (65911) 250000))⟩,
    ⟨3, 10, true, ((mkRat (380661) 500000))⟩,
    ⟨4, 0, true, ((mkRat (414029) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (95159) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (906421) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (61499) 125000))⟩,
    ⟨8, 9, false, ((mkRat (440803) 500000))⟩,
    ⟨9, 0, false, ((mkRat (974031) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (149037) 250000))⟩,
    ⟨11, 5, false, ((mkRat (168211) 250000))⟩,
    ⟨12, 6, false, ((mkRat (880657) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (315057) 500000))⟩,
    ⟨14, 13, false, ((mkRat (54037) 62500))⟩,
    ⟨15, 12, false, ((mkRat (39143) 50000))⟩,
    ⟨16, 7, true, ((mkRat (223697) 1000000))⟩,
    ⟨17, 4, true, ((mkRat (114293) 1000000))⟩,
    ⟨18, 4, false, ((mkRat (589057) 1000000))⟩,
    ⟨19, 5, true, ((mkRat (112649) 500000))⟩,
    ⟨20, 6, true, ((mkRat (43051) 125000))⟩,
    ⟨21, 12, true, ((mkRat (346707) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (629659) 1000000))⟩,
    ⟨23, 13, true, ((mkRat (475447) 1000000))⟩,
    ⟨24, 2, false, ((mkRat (100249) 250000))⟩,
    ⟨25, 8, true, ((mkRat (176133) 200000))⟩,
    ⟨25, 10, false, ((mkRat (880657) 1000000))⟩,
    ⟨26, 11, true, ((mkRat (8851) 12500))⟩,
    ⟨0, 2, true, ((mkRat (102601) 1000000))⟩,
    ⟨3, 3, false, ((mkRat (263611) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (38069) 50000))⟩,
    ⟨5, 3, true, ((mkRat (95479) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (906063) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (246171) 500000))⟩,
    ⟨7, 10, false, ((mkRat (880617) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (17631) 20000))⟩,
    ⟨9, 0, false, ((mkRat (973993) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (67269) 100000))⟩,
    ⟨12, 6, false, ((mkRat (880609) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (172857) 200000))⟩,
    ⟨15, 12, false, ((mkRat (778863) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (224141) 1000000))⟩,
    ⟨17, 4, true, ((mkRat (114511) 1000000))⟩,
    ⟨18, 4, false, ((mkRat (294497) 500000))⟩,
    ⟨19, 5, true, ((mkRat (56373) 250000))⟩,
    ⟨20, 6, true, ((mkRat (172261) 500000))⟩,
    ⟨21, 12, true, ((mkRat (69937) 200000))⟩,
    ⟨22, 7, false, ((mkRat (629539) 1000000))⟩,
    ⟨23, 13, true, ((mkRat (238167) 500000))⟩,
    ⟨24, 2, false, ((mkRat (25049) 62500))⟩,
    ⟨25, 8, true, ((mkRat (880771) 1000000))⟩,
    ⟨26, 11, true, ((mkRat (708321) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (102641) 1000000))⟩,
    ⟨3, 3, false, ((mkRat (32933) 125000))⟩,
    ⟨3, 10, true, ((mkRat (761629) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (103513) 250000))⟩,
    ⟨6, 1, false, ((mkRat (905953) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (492789) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (880603) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (486913) 500000))⟩,
    ⟨14, 13, false, ((mkRat (172779) 200000))⟩,
    ⟨15, 12, false, ((mkRat (155747) 200000))⟩,
    ⟨16, 7, true, ((mkRat (224231) 1000000))⟩,
    ⟨17, 4, true, ((mkRat (114529) 1000000))⟩,
    ⟨18, 4, false, ((mkRat (117779) 200000))⟩,
    ⟨19, 5, true, ((mkRat (112771) 500000))⟩,
    ⟨21, 12, true, ((mkRat (349769) 1000000))⟩,
    ⟨23, 13, true, ((mkRat (238201) 500000))⟩,
    ⟨25, 8, true, ((mkRat (440513) 500000))⟩,
    ⟨26, 11, true, ((mkRat (141669) 200000))⟩],
    [((mkRat (103513) 250000), (mkRat (486913) 500000)), ((mkRat (298949) 1000000), (mkRat (905953) 1000000)), ((mkRat (102641) 1000000), (mkRat (25049) 62500)), ((mkRat (95479) 1000000), (mkRat (32933) 125000)), ((mkRat (114529) 1000000), (mkRat (117779) 200000)), ((mkRat (112771) 500000), (mkRat (67269) 100000)), ((mkRat (172261) 500000), (mkRat (880609) 1000000)), ((mkRat (224231) 1000000), (mkRat (629539) 1000000)), ((mkRat (440513) 500000), 1), ((mkRat (492789) 1000000), (mkRat (17631) 20000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (141669) 200000), 1), ((mkRat (349769) 1000000), (mkRat (155747) 200000)), ((mkRat (238201) 500000), (mkRat (172779) 200000))]⟩⟩

def bittt_node_rmmppppmmmmppppStage0Input : Box := [((mkRat (66527) 200000), 1), ((mkRat (57083) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (4441) 40000), (mkRat (77267) 125000)), ((mkRat (6059) 31250), (mkRat (31839) 40000)), ((mkRat (82771) 250000), (mkRat (907) 1000)), ((mkRat (208169) 1000000), (mkRat (33073) 50000)), ((mkRat (734171) 1000000), 1), ((mkRat (107997) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (42723) 125000), (mkRat (854549) 1000000)), ((mkRat (423351) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmmmppppStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))

def bittt_node_rmmppppmmmmppppStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmppppStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmppppStage0Facts1 : List SFact := bittt_node_rmmppppmmmmppppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppStage0Facts0
theorem bittt_node_rmmppppmmmmppppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts0 bittt_node_rmmppppmmmmppppStage0SignData1 = some bittt_node_rmmppppmmmmppppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmppppStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmppppStage0Facts2 : List SFact := bittt_node_rmmppppmmmmppppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppStage0Facts1
theorem bittt_node_rmmppppmmmmppppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts1 bittt_node_rmmppppmmmmppppStage0SignData2 = some bittt_node_rmmppppmmmmppppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmppppStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmppppStage0Facts3 : List SFact := bittt_node_rmmppppmmmmppppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppStage0Facts2
theorem bittt_node_rmmppppmmmmppppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts2 bittt_node_rmmppppmmmmppppStage0SignData3 = some bittt_node_rmmppppmmmmppppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmppppStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmppppStage0Facts4 : List SFact := bittt_node_rmmppppmmmmppppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppStage0Facts3
theorem bittt_node_rmmppppmmmmppppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts3 bittt_node_rmmppppmmmmppppStage0SignData4 = some bittt_node_rmmppppmmmmppppStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmppppStage0.signs.drop 32).take 3
def bittt_node_rmmppppmmmmppppStage0Facts5 : List SFact := bittt_node_rmmppppmmmmppppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppStage0Facts4
theorem bittt_node_rmmppppmmmmppppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts4 bittt_node_rmmppppmmmmppppStage0SignData5 = some bittt_node_rmmppppmmmmppppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts0 bittt_node_rmmppppmmmmppppStage0.signs = some bittt_node_rmmppppmmmmppppStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmppppStage0SignData1 ++ (bittt_node_rmmppppmmmmppppStage0SignData2 ++ (bittt_node_rmmppppmmmmppppStage0SignData3 ++ (bittt_node_rmmppppmmmmppppStage0SignData4 ++ (bittt_node_rmmppppmmmmppppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts0 steps = some bittt_node_rmmppppmmmmppppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmppppStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmppppStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmppppStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmppppStage0Signs4_checked (bittt_node_rmmppppmmmmppppStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmppppStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage0.area.seeds (48,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Seeds_checked : bittt_node_rmmppppmmmmppppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppppStage0Seeds0_checked, bittt_node_rmmppppmmmmppppStage0Seeds1_checked, bittt_node_rmmppppmmmmppppStage0Seeds2_checked, bittt_node_rmmppppmmmmppppStage0Seeds3_checked, bittt_node_rmmppppmmmmppppStage0Seeds4_checked, bittt_node_rmmppppmmmmppppStage0Seeds5_checked, bittt_node_rmmppppmmmmppppStage0Seeds6_checked]

def bittt_node_rmmppppmmmmppppStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (401236407) 2000000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (39443452327) 113375000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨16, false, ((mkRat (907) 1000))⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (813882097) 1000000000))⟩,
    ⟨39, false, ((mkRat (53147943) 62500000))⟩,
    ⟨47, false, ((mkRat (239956279) 250000000))⟩,
    ⟨48, false, ((mkRat (8167843) 10000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨458, false, ((mkRat (126157) 200000))⟩,
    ⟨49, false, ((mkRat (126157) 200000))⟩,
    ⟨57, true, ((mkRat (116031) 1000000))⟩,
    ⟨58, true, ((mkRat (116031) 1000000))⟩,
    ⟨489, true, ((mkRat (23569) 250000))⟩,
    ⟨78, true, ((mkRat (1083) 8000))⟩,
    ⟨456, true, ((mkRat (3111) 25000))⟩,
    ⟨79, true, ((mkRat (16273) 100000))⟩,
    ⟨36, true, ((mkRat (66569) 500000))⟩,
    ⟨368, true, ((mkRat (4663) 50000))⟩,
    ⟨379, true, ((mkRat (95737) 1000000))⟩,
    ⟨37, true, ((mkRat (159569) 500000))⟩,
    ⟨39, true, ((mkRat (159569) 500000))⟩,
    ⟨46, true, ((mkRat (7761) 25000))⟩,
    ⟨49, false, ((mkRat (629509) 1000000))⟩,
    ⟨345, true, ((mkRat (7761) 25000))⟩,
    ⟨347, true, ((mkRat (281737) 1000000))⟩,
    ⟨459, true, ((mkRat (112071) 1000000))⟩,
    ⟨16, false, ((mkRat (165187) 200000))⟩,
    ⟨678, true, ((mkRat (48817) 500000))⟩,
    ⟨379, true, ((mkRat (140591) 1000000))⟩,
    ⟨679, true, ((mkRat (115761) 1000000))⟩,
    ⟨35, true, ((mkRat (170957) 1000000))⟩,
    ⟨57, true, ((mkRat (15821) 125000))⟩,
    ⟨58, true, ((mkRat (58133) 500000))⟩,
    ⟨345, false, ((mkRat (684699) 1000000))⟩,
    ⟨36, true, ((mkRat (2741) 20000))⟩,
    ⟨39, false, ((mkRat (419743) 500000))⟩,
    ⟨37, true, ((mkRat (6461) 20000))⟩,
    ⟨458, false, ((mkRat (607519) 1000000))⟩,
    ⟨49, true, ((mkRat (298071) 1000000))⟩,
    ⟨347, true, ((mkRat (326591) 1000000))⟩,
    ⟨467, true, ((mkRat (301761) 1000000))⟩,
    ⟨38, true, ((mkRat (351781) 1000000))⟩,
    ⟨489, true, ((mkRat (24031) 250000))⟩,
    ⟨78, true, ((mkRat (135879) 1000000))⟩,
    ⟨456, true, ((mkRat (129237) 1000000))⟩,
    ⟨79, true, ((mkRat (168979) 1000000))⟩,
    ⟨36, true, ((mkRat (138313) 1000000))⟩,
    ⟨368, true, ((mkRat (9381) 100000))⟩,
    ⟨389, true, ((mkRat (72599) 500000))⟩,
    ⟨37, true, ((mkRat (324313) 1000000))⟩,
    ⟨46, true, ((mkRat (315237) 1000000))⟩,
    ⟨49, false, ((mkRat (627661) 1000000))⟩,
    ⟨345, true, ((mkRat (315237) 1000000))⟩,
    ⟨348, true, ((mkRat (167161) 500000))⟩,
    ⟨459, true, ((mkRat (11609) 100000))⟩,
    ⟨16, false, ((mkRat (164563) 200000))⟩,
    ⟨678, true, ((mkRat (391) 4000))⟩,
    ⟨379, true, ((mkRat (146819) 1000000))⟩,
    ⟨679, true, ((mkRat (118503) 1000000))⟩,
    ⟨57, true, ((mkRat (63933) 500000))⟩,
    ⟨58, true, ((mkRat (116609) 1000000))⟩,
    ⟨458, false, ((mkRat (75897) 125000))⟩,
    ⟨49, true, ((mkRat (30209) 100000))⟩,
    ⟨347, true, ((mkRat (332819) 1000000))⟩,
    ⟨467, true, ((mkRat (304503) 1000000))⟩,
    ⟨38, true, ((mkRat (176567) 500000))⟩,
    ⟨489, true, ((mkRat (96513) 1000000))⟩,
    ⟨78, true, ((mkRat (27211) 200000))⟩,
    ⟨456, true, ((mkRat (129933) 1000000))⟩,
    ⟨79, true, ((mkRat (169811) 1000000))⟩,
    ⟨36, true, ((mkRat (4329) 31250))⟩,
    ⟨368, true, ((mkRat (11731) 125000))⟩,
    ⟨389, true, ((mkRat (146059) 1000000))⟩,
    ⟨38, true, ((mkRat (177797) 500000))⟩,
    ⟨37, true, ((mkRat (20283) 62500))⟩,
    ⟨46, true, ((mkRat (315933) 1000000))⟩,
    ⟨49, false, ((mkRat (78409) 125000))⟩,
    ⟨345, true, ((mkRat (315933) 1000000))⟩,
    ⟨348, true, ((mkRat (83893) 250000))⟩,
    ⟨459, true, ((mkRat (14579) 125000))⟩,
    ⟨16, false, ((mkRat (411343) 500000))⟩,
    ⟨678, true, ((mkRat (97769) 1000000))⟩,
    ⟨39, false, ((mkRat (839441) 1000000))⟩,
    ⟨379, true, ((mkRat (147663) 1000000))⟩,
    ⟨679, true, ((mkRat (23769) 200000))⟩,
    ⟨57, true, ((mkRat (128069) 1000000))⟩,
    ⟨58, true, ((mkRat (116681) 1000000))⟩,
    ⟨458, false, ((mkRat (9486) 15625))⟩,
    ⟨49, true, ((mkRat (37829) 125000))⟩,
    ⟨347, true, ((mkRat (333663) 1000000))⟩,
    ⟨467, true, ((mkRat (60969) 200000))⟩,
    ⟨489, true, ((mkRat (48283) 500000))⟩,
    ⟨78, true, ((mkRat (1091) 8000))⟩,
    ⟨456, true, ((mkRat (32509) 250000))⟩,
    ⟨79, true, ((mkRat (84981) 500000))⟩,
    ⟨36, true, ((mkRat (138561) 1000000))⟩,
    ⟨368, true, ((mkRat (46941) 500000))⟩,
    ⟨389, true, ((mkRat (146181) 1000000))⟩,
    ⟨38, true, ((mkRat (89211) 250000))⟩,
    ⟨37, true, ((mkRat (324561) 1000000))⟩,
    ⟨46, true, ((mkRat (79009) 250000))⟩,
    ⟨49, false, ((mkRat (627219) 1000000))⟩,
    ⟨345, true, ((mkRat (79009) 250000))⟩,
    ⟨348, true, ((mkRat (335747) 1000000))⟩,
    ⟨459, true, ((mkRat (116697) 1000000))⟩,
    ⟨16, false, ((mkRat (411333) 500000))⟩,
    ⟨678, true, ((mkRat (19561) 200000))⟩,
    ⟨39, false, ((mkRat (839341) 1000000))⟩,
    ⟨379, true, ((mkRat (73889) 500000))⟩,
    ⟨679, true, ((mkRat (118901) 1000000))⟩,
    ⟨57, true, ((mkRat (64051) 500000))⟩,
    ⟨58, true, ((mkRat (116691) 1000000))⟩,
    ⟨458, false, ((mkRat (303547) 500000))⟩,
    ⟨49, true, ((mkRat (302697) 1000000))⟩,
    ⟨347, true, ((mkRat (166889) 500000))⟩,
    ⟨467, true, ((mkRat (304901) 1000000))⟩,
    ⟨234, true, ((mkRat (66951) 500000))⟩,
    ⟨489, true, ((mkRat (24143) 250000))⟩,
    ⟨78, true, ((mkRat (136537) 1000000))⟩,
    ⟨456, true, ((mkRat (130051) 1000000))⟩,
    ⟨245, true, ((mkRat (13327) 125000))⟩,
    ⟨135, true, ((mkRat (99041) 1000000))⟩,
    ⟨79, true, ((mkRat (84999) 500000))⟩,
    ⟨36, true, ((mkRat (13857) 100000))⟩,
    ⟨368, true, ((mkRat (93899) 1000000))⟩,
    ⟨24, true, ((mkRat (36577) 125000))⟩,
    ⟨38, true, ((mkRat (357019) 1000000))⟩,
    ⟨37, true, ((mkRat (32457) 100000))⟩,
    ⟨39, true, ((mkRat (32457) 100000))⟩,
    ⟨46, true, ((mkRat (316051) 1000000))⟩,
    ⟨49, false, ((mkRat (627213) 1000000))⟩,
    ⟨345, true, ((mkRat (316051) 1000000))⟩,
    ⟨459, true, ((mkRat (23341) 200000))⟩,
    ⟨16, false, ((mkRat (41133) 50000))⟩,
    ⟨678, true, ((mkRat (97823) 1000000))⟩,
    ⟨39, false, ((mkRat (839329) 1000000))⟩,
    ⟨379, true, ((mkRat (73897) 500000))⟩,
    ⟨679, true, ((mkRat (59457) 500000))⟩,
    ⟨35, true, ((mkRat (43097) 250000))⟩,
    ⟨57, true, ((mkRat (128109) 1000000))⟩,
    ⟨58, true, ((mkRat (29173) 250000))⟩,
    ⟨458, false, ((mkRat (607093) 1000000))⟩,
    ⟨49, true, ((mkRat (60541) 200000))⟩,
    ⟨347, true, ((mkRat (166897) 500000))⟩,
    ⟨467, true, ((mkRat (152457) 500000))⟩,
    ⟨489, true, ((mkRat (96573) 1000000))⟩,
    ⟨78, true, ((mkRat (1707) 12500))⟩,
    ⟨456, true, ((mkRat (65027) 500000))⟩,
    ⟨36, true, ((mkRat (138573) 1000000))⟩,
    ⟨389, true, ((mkRat (731) 5000))⟩,
    ⟨37, true, ((mkRat (324573) 1000000))⟩,
    ⟨39, true, ((mkRat (324573) 1000000))⟩,
    ⟨46, true, ((mkRat (158027) 500000))⟩,
    ⟨49, false, ((mkRat (156803) 250000))⟩,
    ⟨345, true, ((mkRat (158027) 500000))⟩,
    ⟨348, true, ((mkRat (335773) 1000000))⟩,
    ⟨459, true, ((mkRat (58353) 500000))⟩,
    ⟨458, true, ((mkRat (126377) 500000))⟩,
    ⟨689, true, ((mkRat (99079) 1000000))⟩,
    ⟨678, true, ((mkRat (48913) 500000))⟩,
    ⟨379, true, ((mkRat (147797) 1000000))⟩,
    ⟨679, true, ((mkRat (118917) 1000000))⟩,
    ⟨35, true, ((mkRat (172389) 1000000))⟩,
    ⟨45, false, ((mkRat (208753) 500000))⟩,
    ⟨567, true, ((mkRat (16033) 125000))⟩,
    ⟨13, true, ((mkRat (36443) 100000))⟩,
    ⟨49, true, ((mkRat (151353) 500000))⟩,
    ⟨347, true, ((mkRat (333797) 1000000))⟩,
    ⟨357, true, ((mkRat (39283) 125000))⟩,
    ⟨467, true, ((mkRat (304917) 1000000))⟩,
    ⟨468, true, ((mkRat (72163) 250000))⟩,
    ⟨389, true, ((mkRat (146201) 1000000))⟩,
    ⟨38, true, ((mkRat (71409) 200000))⟩,
    ⟨348, true, ((mkRat (167887) 500000))⟩,
    ⟨158, true, ((mkRat (16791) 125000))⟩,
    ⟨18, true, ((mkRat (17201) 50000))⟩]
theorem bittt_node_rmmppppmmmmppppStage0Records_eq : bittt_node_rmmppppmmmmppppStage0Records = bittt_node_rmmppppmmmmppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmppppStage0Area0_checked :
    bittt_node_rmmppppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Area1_checked :
    bittt_node_rmmppppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Area2_checked :
    bittt_node_rmmppppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Area3_checked :
    bittt_node_rmmppppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Area4_checked :
    bittt_node_rmmppppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Area5_checked :
    bittt_node_rmmppppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Area6_checked :
    bittt_node_rmmppppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Area7_checked :
    bittt_node_rmmppppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Area8_checked :
    bittt_node_rmmppppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Area9_checked :
    bittt_node_rmmppppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Area10_checked :
    bittt_node_rmmppppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Area11_checked :
    bittt_node_rmmppppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Area12_checked :
    bittt_node_rmmppppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Area13_checked :
    bittt_node_rmmppppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Area_checked :
    bittt_node_rmmppppmmmmppppStage0.area.check .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12)] bittt_node_rmmppppmmmmppppStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppppStage0Area0_checked, bittt_node_rmmppppmmmmppppStage0Area1_checked, bittt_node_rmmppppmmmmppppStage0Area2_checked, bittt_node_rmmppppmmmmppppStage0Area3_checked, bittt_node_rmmppppmmmmppppStage0Area4_checked, bittt_node_rmmppppmmmmppppStage0Area5_checked, bittt_node_rmmppppmmmmppppStage0Area6_checked, bittt_node_rmmppppmmmmppppStage0Area7_checked, bittt_node_rmmppppmmmmppppStage0Area8_checked, bittt_node_rmmppppmmmmppppStage0Area9_checked, bittt_node_rmmppppmmmmppppStage0Area10_checked, bittt_node_rmmppppmmmmppppStage0Area11_checked, bittt_node_rmmppppmmmmppppStage0Area12_checked, bittt_node_rmmppppmmmmppppStage0Area13_checked]

theorem bittt_node_rmmppppmmmmppppStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Factors3_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Factors_checked : bittt_node_rmmppppmmmmppppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppppStage0Factors0_checked, bittt_node_rmmppppmmmmppppStage0Factors1_checked, bittt_node_rmmppppmmmmppppStage0Factors2_checked, bittt_node_rmmppppmmmmppppStage0Factors3_checked]

def bittt_node_rmmppppmmmmppppStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmppppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmppppStage0CutBox1 : Box := [((mkRat (389977) 1000000), 1), ((mkRat (36577) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (267683) 1000000)), ((mkRat (4441) 40000), (mkRat (77267) 125000)), ((mkRat (6059) 31250), (mkRat (31839) 40000)), ((mkRat (82771) 250000), (mkRat (907) 1000)), ((mkRat (208169) 1000000), (mkRat (33073) 50000)), ((mkRat (734171) 1000000), 1), ((mkRat (107997) 250000), (mkRat (11027) 12500)), ((mkRat (759369) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (42723) 125000), (mkRat (854549) 1000000)), ((mkRat (423351) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmppppStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0CutData1 = some bittt_node_rmmppppmmmmppppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmppppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmppppStage0CutBox2 : Box := [((mkRat (389977) 1000000), (mkRat (978077) 1000000)), ((mkRat (36577) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (267683) 1000000)), ((mkRat (4441) 40000), (mkRat (24071) 40000)), ((mkRat (6059) 31250), (mkRat (776487) 1000000)), ((mkRat (82771) 250000), (mkRat (907) 1000)), ((mkRat (208169) 1000000), (mkRat (33073) 50000)), ((mkRat (841127) 1000000), 1), ((mkRat (479483) 1000000), (mkRat (11027) 12500)), ((mkRat (759369) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (42723) 125000), (mkRat (854549) 1000000)), ((mkRat (423351) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmppppStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0CutBox1 bittt_node_rmmppppmmmmppppStage0CutData2 = some bittt_node_rmmppppmmmmppppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmppppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmppppStage0CutBox3 : Box := [((mkRat (389977) 1000000), (mkRat (978077) 1000000)), ((mkRat (36577) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (267683) 1000000)), ((mkRat (4441) 40000), (mkRat (24071) 40000)), ((mkRat (6059) 31250), (mkRat (169929) 250000)), ((mkRat (82771) 250000), (mkRat (441077) 500000)), ((mkRat (208169) 1000000), (mkRat (634227) 1000000)), ((mkRat (841127) 1000000), 1), ((mkRat (479483) 1000000), (mkRat (11027) 12500)), ((mkRat (759369) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (42723) 125000), (mkRat (812717) 1000000)), ((mkRat (423351) 1000000), (mkRat (7021) 8000))]
theorem bittt_node_rmmppppmmmmppppStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0CutBox2 bittt_node_rmmppppmmmmppppStage0CutData3 = some bittt_node_rmmppppmmmmppppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmppppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmppppStage0CutBox4 : Box := [((mkRat (389977) 1000000), (mkRat (978077) 1000000)), ((mkRat (36577) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (267683) 1000000)), ((mkRat (4441) 40000), (mkRat (119891) 200000)), ((mkRat (44149) 200000), (mkRat (169929) 250000)), ((mkRat (82771) 250000), (mkRat (441077) 500000)), ((mkRat (52747) 250000), (mkRat (634227) 1000000)), ((mkRat (841127) 1000000), 1), ((mkRat (479483) 1000000), (mkRat (11027) 12500)), ((mkRat (759369) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (42723) 125000), (mkRat (397943) 500000)), ((mkRat (423351) 1000000), (mkRat (432571) 500000))]
theorem bittt_node_rmmppppmmmmppppStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0CutBox3 bittt_node_rmmppppmmmmppppStage0CutData4 = some bittt_node_rmmppppmmmmppppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmppppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmppppStage0CutBox5 : Box := [((mkRat (389977) 1000000), (mkRat (978077) 1000000)), ((mkRat (36577) 125000), (mkRat (978077) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (267683) 1000000)), ((mkRat (4441) 40000), (mkRat (119891) 200000)), ((mkRat (44149) 200000), (mkRat (169929) 250000)), ((mkRat (13427) 40000), (mkRat (441077) 500000)), ((mkRat (52747) 250000), (mkRat (63229) 100000)), ((mkRat (841127) 1000000), 1), ((mkRat (479483) 1000000), (mkRat (11027) 12500)), ((mkRat (759369) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (342077) 1000000), (mkRat (397943) 500000)), ((mkRat (17447) 40000), (mkRat (432571) 500000))]
theorem bittt_node_rmmppppmmmmppppStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0CutBox4 bittt_node_rmmppppmmmmppppStage0CutData5 = some bittt_node_rmmppppmmmmppppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmppppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmppppStage0CutBox6 : Box := [((mkRat (389977) 1000000), (mkRat (978077) 1000000)), ((mkRat (36577) 125000), (mkRat (909141) 1000000)), ((mkRat (23771) 250000), (mkRat (91249) 226750)), ((mkRat (23771) 250000), (mkRat (267683) 1000000)), ((mkRat (4441) 40000), (mkRat (119891) 200000)), ((mkRat (44149) 200000), (mkRat (169929) 250000)), ((mkRat (13427) 40000), (mkRat (441077) 500000)), ((mkRat (52747) 250000), (mkRat (63229) 100000)), ((mkRat (175443) 200000), 1), ((mkRat (481567) 1000000), (mkRat (11027) 12500)), ((mkRat (759369) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (342077) 1000000), (mkRat (397943) 500000)), ((mkRat (17447) 40000), (mkRat (432571) 500000))]
theorem bittt_node_rmmppppmmmmppppStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0CutBox5 bittt_node_rmmppppmmmmppppStage0CutData6 = some bittt_node_rmmppppmmmmppppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmppppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmppppStage0CutBox7 : Box := [((mkRat (389977) 1000000), (mkRat (489033) 500000)), ((mkRat (36577) 125000), (mkRat (909141) 1000000)), ((mkRat (23771) 250000), (mkRat (91249) 226750)), ((mkRat (23771) 250000), (mkRat (267683) 1000000)), ((mkRat (4441) 40000), (mkRat (119891) 200000)), ((mkRat (44149) 200000), (mkRat (33937) 50000)), ((mkRat (13427) 40000), (mkRat (881787) 1000000)), ((mkRat (52747) 250000), (mkRat (63229) 100000)), ((mkRat (175443) 200000), 1), ((mkRat (481567) 1000000), (mkRat (440897) 500000)), ((mkRat (759369) 1000000), (mkRat (440921) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (342077) 1000000), (mkRat (397943) 500000)), ((mkRat (17447) 40000), (mkRat (432571) 500000))]
theorem bittt_node_rmmppppmmmmppppStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0CutBox6 bittt_node_rmmppppmmmmppppStage0CutData7 = some bittt_node_rmmppppmmmmppppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0CutData8 : List Cut := (bittt_node_rmmppppmmmmppppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmppppStage0CutBox8 : Box := [((mkRat (389977) 1000000), (mkRat (489033) 500000)), ((mkRat (36577) 125000), (mkRat (909141) 1000000)), ((mkRat (23771) 250000), (mkRat (91249) 226750)), ((mkRat (23771) 250000), (mkRat (267683) 1000000)), ((mkRat (113989) 1000000), (mkRat (299597) 500000)), ((mkRat (44149) 200000), (mkRat (33937) 50000)), ((mkRat (13427) 40000), (mkRat (881787) 1000000)), ((mkRat (27051) 125000), (mkRat (63229) 100000)), ((mkRat (175443) 200000), 1), ((mkRat (481567) 1000000), (mkRat (440897) 500000)), ((mkRat (759369) 1000000), (mkRat (440921) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (342077) 1000000), (mkRat (7939) 10000)), ((mkRat (17447) 40000), (mkRat (172993) 200000))]
theorem bittt_node_rmmppppmmmmppppStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0CutBox7 bittt_node_rmmppppmmmmppppStage0CutData8 = some bittt_node_rmmppppmmmmppppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0CutData9 : List Cut := (bittt_node_rmmppppmmmmppppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmppppStage0CutBox9 : Box := [((mkRat (389977) 1000000), (mkRat (489033) 500000)), ((mkRat (36577) 125000), (mkRat (909141) 1000000)), ((mkRat (23771) 250000), (mkRat (91249) 226750)), ((mkRat (23771) 250000), (mkRat (267683) 1000000)), ((mkRat (113989) 1000000), (mkRat (299597) 500000)), ((mkRat (111593) 500000), (mkRat (33937) 50000)), ((mkRat (33663) 100000), (mkRat (881787) 1000000)), ((mkRat (27051) 125000), (mkRat (157873) 250000)), ((mkRat (175443) 200000), 1), ((mkRat (481567) 1000000), (mkRat (440897) 500000)), ((mkRat (759369) 1000000), (mkRat (440921) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (344179) 1000000), (mkRat (7939) 10000)), ((mkRat (439777) 1000000), (mkRat (172993) 200000))]
theorem bittt_node_rmmppppmmmmppppStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0CutBox8 bittt_node_rmmppppmmmmppppStage0CutData9 = some bittt_node_rmmppppmmmmppppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0CutData10 : List Cut := (bittt_node_rmmppppmmmmppppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmppppStage0CutBox10 : Box := [((mkRat (389977) 1000000), (mkRat (489033) 500000)), ((mkRat (36577) 125000), (mkRat (909141) 1000000)), ((mkRat (51147) 500000), (mkRat (80209) 200000)), ((mkRat (23771) 250000), (mkRat (267683) 1000000)), ((mkRat (113989) 1000000), (mkRat (299597) 500000)), ((mkRat (111593) 500000), (mkRat (33937) 50000)), ((mkRat (33663) 100000), (mkRat (881787) 1000000)), ((mkRat (27051) 125000), (mkRat (157873) 250000)), ((mkRat (438791) 500000), 1), ((mkRat (481567) 1000000), (mkRat (440897) 500000)), ((mkRat (759369) 1000000), (mkRat (881787) 1000000)), ((mkRat (703703) 1000000), 1), ((mkRat (344179) 1000000), (mkRat (7939) 10000)), ((mkRat (439777) 1000000), (mkRat (172993) 200000))]
theorem bittt_node_rmmppppmmmmppppStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0CutBox9 bittt_node_rmmppppmmmmppppStage0CutData10 = some bittt_node_rmmppppmmmmppppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0CutData11 : List Cut := (bittt_node_rmmppppmmmmppppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmppppStage0CutBox11 : Box := [((mkRat (390139) 1000000), (mkRat (489033) 500000)), ((mkRat (36577) 125000), (mkRat (36347) 40000)), ((mkRat (51147) 500000), (mkRat (80209) 200000)), ((mkRat (23771) 250000), (mkRat (33357) 125000)), ((mkRat (113989) 1000000), (mkRat (299597) 500000)), ((mkRat (111593) 500000), (mkRat (33937) 50000)), ((mkRat (33663) 100000), (mkRat (881787) 1000000)), ((mkRat (27051) 125000), (mkRat (157873) 250000)), ((mkRat (438791) 500000), 1), ((mkRat (122817) 250000), (mkRat (440897) 500000)), ((mkRat (76091) 100000), (mkRat (881787) 1000000)), ((mkRat (703703) 1000000), 1), ((mkRat (344179) 1000000), (mkRat (7939) 10000)), ((mkRat (439777) 1000000), (mkRat (172993) 200000))]
theorem bittt_node_rmmppppmmmmppppStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0CutBox10 bittt_node_rmmppppmmmmppppStage0CutData11 = some bittt_node_rmmppppmmmmppppStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0CutData12 : List Cut := (bittt_node_rmmppppmmmmppppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmmppppStage0CutBox12 : Box := [((mkRat (390139) 1000000), (mkRat (195461) 200000)), ((mkRat (36577) 125000), (mkRat (36347) 40000)), ((mkRat (51147) 500000), (mkRat (80209) 200000)), ((mkRat (23771) 250000), (mkRat (33357) 125000)), ((mkRat (113989) 1000000), (mkRat (2387) 4000)), ((mkRat (111593) 500000), (mkRat (67827) 100000)), ((mkRat (33663) 100000), (mkRat (881787) 1000000)), ((mkRat (27051) 125000), (mkRat (157873) 250000)), ((mkRat (438791) 500000), 1), ((mkRat (122817) 250000), (mkRat (881621) 1000000)), ((mkRat (76091) 100000), (mkRat (880693) 1000000)), ((mkRat (703703) 1000000), 1), ((mkRat (344179) 1000000), (mkRat (7939) 10000)), ((mkRat (439777) 1000000), (mkRat (172993) 200000))]
theorem bittt_node_rmmppppmmmmppppStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0CutBox11 bittt_node_rmmppppmmmmppppStage0CutData12 = some bittt_node_rmmppppmmmmppppStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0CutData13 : List Cut := (bittt_node_rmmppppmmmmppppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmmmppppStage0CutBox13 : Box := [((mkRat (390139) 1000000), (mkRat (195461) 200000)), ((mkRat (36577) 125000), (mkRat (36347) 40000)), ((mkRat (51147) 500000), (mkRat (80209) 200000)), ((mkRat (23771) 250000), (mkRat (33357) 125000)), ((mkRat (114221) 1000000), (mkRat (2387) 4000)), ((mkRat (111593) 500000), (mkRat (67827) 100000)), ((mkRat (33663) 100000), (mkRat (880667) 1000000)), ((mkRat (223541) 1000000), (mkRat (157873) 250000)), ((mkRat (438791) 500000), 1), ((mkRat (122817) 250000), (mkRat (881621) 1000000)), ((mkRat (76091) 100000), (mkRat (880693) 1000000)), ((mkRat (703703) 1000000), 1), ((mkRat (344179) 1000000), (mkRat (24759) 31250)), ((mkRat (439777) 1000000), (mkRat (864643) 1000000))]
theorem bittt_node_rmmppppmmmmppppStage0Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0CutBox12 bittt_node_rmmppppmmmmppppStage0CutData13 = some bittt_node_rmmppppmmmmppppStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0CutData14 : List Cut := (bittt_node_rmmppppmmmmppppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmmmmppppStage0CutBox14 : Box := [((mkRat (390139) 1000000), (mkRat (195461) 200000)), ((mkRat (36577) 125000), (mkRat (36347) 40000)), ((mkRat (51147) 500000), (mkRat (80209) 200000)), ((mkRat (23771) 250000), (mkRat (33357) 125000)), ((mkRat (114221) 1000000), (mkRat (2387) 4000)), ((mkRat (111883) 500000), (mkRat (67827) 100000)), ((mkRat (337309) 1000000), (mkRat (880667) 1000000)), ((mkRat (223541) 1000000), (mkRat (631357) 1000000)), ((mkRat (438791) 500000), 1), ((mkRat (122817) 250000), (mkRat (881621) 1000000)), ((mkRat (76091) 100000), (mkRat (880693) 1000000)), ((mkRat (703703) 1000000), 1), ((mkRat (344521) 1000000), (mkRat (24759) 31250)), ((mkRat (89151) 200000), (mkRat (864643) 1000000))]
theorem bittt_node_rmmppppmmmmppppStage0Cut14_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0CutBox13 bittt_node_rmmppppmmmmppppStage0CutData14 = some bittt_node_rmmppppmmmmppppStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage0CutData15 : List Cut := (bittt_node_rmmppppmmmmppppStage0.coordinate.updates.drop 70).take 3
def bittt_node_rmmppppmmmmppppStage0CutBox15 : Box := [((mkRat (390139) 1000000), (mkRat (195461) 200000)), ((mkRat (36577) 125000), (mkRat (36347) 40000)), ((mkRat (51147) 500000), (mkRat (80209) 200000)), ((mkRat (23771) 250000), (mkRat (33357) 125000)), ((mkRat (114221) 1000000), (mkRat (2387) 4000)), ((mkRat (111883) 500000), (mkRat (67827) 100000)), ((mkRat (337309) 1000000), (mkRat (880667) 1000000)), ((mkRat (223541) 1000000), (mkRat (631357) 1000000)), ((mkRat (880243) 1000000), 1), ((mkRat (122817) 250000), (mkRat (881621) 1000000)), ((mkRat (76091) 100000), (mkRat (880667) 1000000)), ((mkRat (708029) 1000000), 1), ((mkRat (344521) 1000000), (mkRat (24759) 31250)), ((mkRat (89151) 200000), (mkRat (864643) 1000000))]
theorem bittt_node_rmmppppmmmmppppStage0Cut15_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0CutBox14 bittt_node_rmmppppmmmmppppStage0CutData15 = some bittt_node_rmmppppmmmmppppStage0CutBox15 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0.coordinate.updates = some bittt_node_rmmppppmmmmppppStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmppppStage0CutData1 ++ (bittt_node_rmmppppmmmmppppStage0CutData2 ++ (bittt_node_rmmppppmmmmppppStage0CutData3 ++ (bittt_node_rmmppppmmmmppppStage0CutData4 ++ (bittt_node_rmmppppmmmmppppStage0CutData5 ++ (bittt_node_rmmppppmmmmppppStage0CutData6 ++ (bittt_node_rmmppppmmmmppppStage0CutData7 ++ (bittt_node_rmmppppmmmmppppStage0CutData8 ++ (bittt_node_rmmppppmmmmppppStage0CutData9 ++ (bittt_node_rmmppppmmmmppppStage0CutData10 ++ (bittt_node_rmmppppmmmmppppStage0CutData11 ++ (bittt_node_rmmppppmmmmppppStage0CutData12 ++ (bittt_node_rmmppppmmmmppppStage0CutData13 ++ (bittt_node_rmmppppmmmmppppStage0CutData14 ++ (bittt_node_rmmppppmmmmppppStage0CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmppppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmppppStage0CutBox15 = bittt_node_rmmppppmmmmppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0Input updates = some bittt_node_rmmppppmmmmppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage0Cut14_checked (bittt_node_rmmppppmmmmppppStage0Cut15_checked))))))))))))))))

theorem bittt_node_rmmppppmmmmppppStage0Coordinate_checked :
    bittt_node_rmmppppmmmmppppStage0.coordinate.check .bittt bittt_node_rmmppppmmmmppppStage0Input bittt_node_rmmppppmmmmppppStage0Facts5 bittt_node_rmmppppmmmmppppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmppppStage0Factors_checked bittt_node_rmmppppmmmmppppStage0Cuts_checked

theorem bittt_node_rmmppppmmmmppppStage0_checked : bittt_node_rmmppppmmmmppppStage0.check .bittt bittt_node_rmmppppmmmmppppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmppppStage0Signs_checked bittt_node_rmmppppmmmmppppStage0Area_checked (bittt_node_rmmppppmmmmppppStage0Records_eq ▸ bittt_node_rmmppppmmmmppppStage0Coordinate_checked)

def bittt_node_rmmppppmmmmppppStage1Input : Box := [((mkRat (390139) 1000000), (mkRat (195461) 200000)), ((mkRat (36577) 125000), (mkRat (36347) 40000)), ((mkRat (51147) 500000), (mkRat (80209) 200000)), ((mkRat (23771) 250000), (mkRat (33357) 125000)), ((mkRat (114221) 1000000), (mkRat (2387) 4000)), ((mkRat (111883) 500000), (mkRat (67827) 100000)), ((mkRat (337309) 1000000), (mkRat (880667) 1000000)), ((mkRat (223541) 1000000), (mkRat (631357) 1000000)), ((mkRat (880243) 1000000), 1), ((mkRat (122817) 250000), (mkRat (881621) 1000000)), ((mkRat (76091) 100000), (mkRat (880667) 1000000)), ((mkRat (708029) 1000000), 1), ((mkRat (344521) 1000000), (mkRat (24759) 31250)), ((mkRat (89151) 200000), (mkRat (864643) 1000000))]

def bittt_node_rmmppppmmmmppppStage1Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))

def bittt_node_rmmppppmmmmppppStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmppppStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmppppStage1Facts1 : List SFact := bittt_node_rmmppppmmmmppppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppStage1Facts0
theorem bittt_node_rmmppppmmmmppppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts0 bittt_node_rmmppppmmmmppppStage1SignData1 = some bittt_node_rmmppppmmmmppppStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmppppStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmppppStage1Facts2 : List SFact := bittt_node_rmmppppmmmmppppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppStage1Facts1
theorem bittt_node_rmmppppmmmmppppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts1 bittt_node_rmmppppmmmmppppStage1SignData2 = some bittt_node_rmmppppmmmmppppStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmppppStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmppppStage1Facts3 : List SFact := bittt_node_rmmppppmmmmppppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppStage1Facts2
theorem bittt_node_rmmppppmmmmppppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts2 bittt_node_rmmppppmmmmppppStage1SignData3 = some bittt_node_rmmppppmmmmppppStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmppppStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmppppStage1Facts4 : List SFact := bittt_node_rmmppppmmmmppppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppStage1Facts3
theorem bittt_node_rmmppppmmmmppppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts3 bittt_node_rmmppppmmmmppppStage1SignData4 = some bittt_node_rmmppppmmmmppppStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmppppStage1.signs.drop 32).take 4
def bittt_node_rmmppppmmmmppppStage1Facts5 : List SFact := bittt_node_rmmppppmmmmppppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppStage1Facts4
theorem bittt_node_rmmppppmmmmppppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts4 bittt_node_rmmppppmmmmppppStage1SignData5 = some bittt_node_rmmppppmmmmppppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts0 bittt_node_rmmppppmmmmppppStage1.signs = some bittt_node_rmmppppmmmmppppStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmppppStage1SignData1 ++ (bittt_node_rmmppppmmmmppppStage1SignData2 ++ (bittt_node_rmmppppmmmmppppStage1SignData3 ++ (bittt_node_rmmppppmmmmppppStage1SignData4 ++ (bittt_node_rmmppppmmmmppppStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmppppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts0 steps = some bittt_node_rmmppppmmmmppppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmppppStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmppppStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmppppStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmppppStage1Signs4_checked (bittt_node_rmmppppmmmmppppStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmppppStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage1.area.seeds (48,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Seeds_checked : bittt_node_rmmppppmmmmppppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppppStage1Seeds0_checked, bittt_node_rmmppppmmmmppppStage1Seeds1_checked, bittt_node_rmmppppmmmmppppStage1Seeds2_checked, bittt_node_rmmppppmmmmppppStage1Seeds3_checked, bittt_node_rmmppppmmmmppppStage1Seeds4_checked, bittt_node_rmmppppmmmmppppStage1Seeds5_checked, bittt_node_rmmppppmmmmppppStage1Seeds6_checked]

def bittt_node_rmmppppmmmmppppStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (22324468387) 25000000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (70968380597) 200000000000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (4978349437) 50000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (78489616393) 500000000000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (195461) 200000))⟩,
    ⟨24, false, ((mkRat (36347) 40000))⟩,
    ⟨34, false, ((mkRat (123784184663) 125000000000))⟩,
    ⟨37, false, ((mkRat (395788711279) 500000000000))⟩,
    ⟨39, false, ((mkRat (414700284413) 500000000000))⟩,
    ⟨47, false, ((mkRat (59580517093) 62500000000))⟩,
    ⟨48, false, ((mkRat (203336192641) 250000000000))⟩,
    ⟨345, false, ((mkRat (353056327503) 500000000000))⟩,
    ⟨348, false, ((mkRat (352611286299) 500000000000))⟩,
    ⟨357, false, ((mkRat (690311490733) 1000000000000))⟩,
    ⟨49, false, ((mkRat (125469) 200000))⟩,
    ⟨35, true, ((mkRat (86869) 500000))⟩,
    ⟨57, true, ((mkRat (116667) 1000000))⟩,
    ⟨58, true, ((mkRat (116667) 1000000))⟩,
    ⟨36, true, ((mkRat (70247) 500000))⟩,
    ⟨489, true, ((mkRat (94923) 1000000))⟩,
    ⟨78, true, ((mkRat (69157) 500000))⟩,
    ⟨456, true, ((mkRat (128021) 1000000))⟩,
    ⟨135, true, ((mkRat (58489) 500000))⟩,
    ⟨79, true, ((mkRat (21599) 125000))⟩,
    ⟨379, true, ((mkRat (24091) 250000))⟩,
    ⟨389, true, ((mkRat (35529) 250000))⟩,
    ⟨39, true, ((mkRat (358633) 1000000))⟩,
    ⟨37, true, ((mkRat (163247) 500000))⟩,
    ⟨49, false, ((mkRat (312711) 500000))⟩,
    ⟨345, true, ((mkRat (314021) 1000000))⟩,
    ⟨347, true, ((mkRat (70591) 250000))⟩,
    ⟨348, true, ((mkRat (330039) 1000000))⟩,
    ⟨459, true, ((mkRat (115263) 1000000))⟩,
    ⟨458, true, ((mkRat (125533) 500000))⟩,
    ⟨569, true, ((mkRat (28713) 250000))⟩,
    ⟨678, true, ((mkRat (98081) 1000000))⟩,
    ⟨457, false, ((mkRat (696913) 1000000))⟩,
    ⟨379, true, ((mkRat (70951) 500000))⟩,
    ⟨679, true, ((mkRat (11601) 100000))⟩,
    ⟨35, true, ((mkRat (93057) 500000))⟩,
    ⟨57, true, ((mkRat (128891) 1000000))⟩,
    ⟨58, true, ((mkRat (58513) 500000))⟩,
    ⟨345, false, ((mkRat (340969) 500000))⟩,
    ⟨567, true, ((mkRat (124079) 1000000))⟩,
    ⟨36, true, ((mkRat (73581) 500000))⟩,
    ⟨46, true, ((mkRat (158879) 500000))⟩,
    ⟨69, true, ((mkRat (7687) 62500))⟩,
    ⟨37, true, ((mkRat (166581) 500000))⟩,
    ⟨39, true, ((mkRat (181577) 500000))⟩,
    ⟨49, true, ((mkRat (301263) 1000000))⟩,
    ⟨347, true, ((mkRat (163951) 500000))⟩,
    ⟨359, true, ((mkRat (75213) 250000))⟩,
    ⟨467, true, ((mkRat (30201) 100000))⟩,
    ⟨35, true, ((mkRat (93393) 500000))⟩,
    ⟨38, true, ((mkRat (372107) 1000000))⟩,
    ⟨36, true, ((mkRat (73627) 500000))⟩,
    ⟨489, true, ((mkRat (48547) 500000))⟩,
    ⟨78, true, ((mkRat (140591) 1000000))⟩,
    ⟨456, true, ((mkRat (33393) 250000))⟩,
    ⟨79, true, ((mkRat (179541) 1000000))⟩,
    ⟨389, true, ((mkRat (76519) 500000))⟩,
    ⟨38, true, ((mkRat (51209) 125000))⟩,
    ⟨37, true, ((mkRat (166627) 500000))⟩,
    ⟨39, true, ((mkRat (181623) 500000))⟩,
    ⟨49, false, ((mkRat (623251) 1000000))⟩,
    ⟨345, true, ((mkRat (79893) 250000))⟩,
    ⟨348, true, ((mkRat (85783) 250000))⟩,
    ⟨459, true, ((mkRat (117927) 1000000))⟩,
    ⟨458, true, ((mkRat (128093) 500000))⟩,
    ⟨569, true, ((mkRat (117419) 1000000))⟩,
    ⟨678, true, ((mkRat (3073) 31250))⟩,
    ⟨457, false, ((mkRat (174123) 250000))⟩,
    ⟨379, true, ((mkRat (148539) 1000000))⟩,
    ⟨679, true, ((mkRat (951) 8000))⟩,
    ⟨35, true, ((mkRat (3749) 20000))⟩,
    ⟨57, true, ((mkRat (130347) 1000000))⟩,
    ⟨58, true, ((mkRat (58717) 500000))⟩,
    ⟨345, false, ((mkRat (21277) 31250))⟩,
    ⟨567, true, ((mkRat (8003) 62500))⟩,
    ⟨36, true, ((mkRat (147577) 1000000))⟩,
    ⟨46, true, ((mkRat (161179) 500000))⟩,
    ⟨69, true, ((mkRat (989) 8000))⟩,
    ⟨37, true, ((mkRat (333577) 1000000))⟩,
    ⟨39, true, ((mkRat (182101) 500000))⟩,
    ⟨49, true, ((mkRat (303927) 1000000))⟩,
    ⟨347, true, ((mkRat (334539) 1000000))⟩,
    ⟨359, true, ((mkRat (303419) 1000000))⟩,
    ⟨467, true, ((mkRat (2439) 8000))⟩,
    ⟨35, true, ((mkRat (187593) 1000000))⟩,
    ⟨36, true, ((mkRat (36899) 250000))⟩,
    ⟨489, true, ((mkRat (48677) 500000))⟩,
    ⟨78, true, ((mkRat (18193) 125000))⟩,
    ⟨456, true, ((mkRat (26879) 200000))⟩,
    ⟨79, true, ((mkRat (18107) 100000))⟩,
    ⟨389, true, ((mkRat (153819) 1000000))⟩,
    ⟨38, true, ((mkRat (84553) 200000))⟩,
    ⟨37, true, ((mkRat (83399) 250000))⟩,
    ⟨39, true, ((mkRat (364221) 1000000))⟩,
    ⟨49, false, ((mkRat (622991) 1000000))⟩,
    ⟨345, true, ((mkRat (64079) 200000))⟩,
    ⟨348, true, ((mkRat (344173) 1000000))⟩,
    ⟨459, true, ((mkRat (59123) 500000))⟩,
    ⟨458, true, ((mkRat (12843) 50000))⟩,
    ⟨569, true, ((mkRat (117721) 1000000))⟩,
    ⟨678, true, ((mkRat (98891) 1000000))⟩,
    ⟨457, false, ((mkRat (348007) 500000))⟩,
    ⟨379, true, ((mkRat (18677) 125000))⟩,
    ⟨679, true, ((mkRat (119427) 1000000))⟩,
    ⟨35, true, ((mkRat (93837) 500000))⟩,
    ⟨57, true, ((mkRat (13063) 100000))⟩,
    ⟨58, true, ((mkRat (117483) 1000000))⟩,
    ⟨345, false, ((mkRat (136147) 200000))⟩,
    ⟨567, true, ((mkRat (128573) 1000000))⟩,
    ⟨36, true, ((mkRat (29527) 200000))⟩,
    ⟨46, true, ((mkRat (161483) 500000))⟩,
    ⟨69, true, ((mkRat (123727) 1000000))⟩,
    ⟨37, true, ((mkRat (66727) 200000))⟩,
    ⟨39, true, ((mkRat (182181) 500000))⟩,
    ⟨49, true, ((mkRat (152123) 500000))⟩,
    ⟨347, true, ((mkRat (41927) 125000))⟩,
    ⟨359, true, ((mkRat (303721) 1000000))⟩,
    ⟨467, true, ((mkRat (305427) 1000000))⟩,
    ⟨35, true, ((mkRat (37539) 200000))⟩,
    ⟨36, true, ((mkRat (73819) 500000))⟩,
    ⟨489, true, ((mkRat (19477) 200000))⟩,
    ⟨78, true, ((mkRat (147271) 1000000))⟩,
    ⟨456, true, ((mkRat (5381) 40000))⟩,
    ⟨79, true, ((mkRat (181413) 1000000))⟩,
    ⟨389, true, ((mkRat (153921) 1000000))⟩,
    ⟨38, true, ((mkRat (211903) 500000))⟩,
    ⟨37, true, ((mkRat (166819) 500000))⟩,
    ⟨39, true, ((mkRat (72873) 200000))⟩,
    ⟨49, false, ((mkRat (7787) 12500))⟩,
    ⟨345, true, ((mkRat (12821) 40000))⟩,
    ⟨348, true, ((mkRat (172153) 500000))⟩,
    ⟨459, true, ((mkRat (29571) 250000))⟩,
    ⟨458, true, ((mkRat (64241) 250000))⟩,
    ⟨569, true, ((mkRat (29439) 250000))⟩,
    ⟨678, true, ((mkRat (19817) 200000))⟩,
    ⟨457, false, ((mkRat (173989) 250000))⟩,
    ⟨379, true, ((mkRat (149531) 1000000))⟩,
    ⟨679, true, ((mkRat (23913) 200000))⟩,
    ⟨35, true, ((mkRat (37541) 200000))⟩,
    ⟨57, true, ((mkRat (2042) 15625))⟩,
    ⟨58, true, ((mkRat (117489) 1000000))⟩,
    ⟨345, false, ((mkRat (8509) 12500))⟩,
    ⟨567, true, ((mkRat (64339) 500000))⟩,
    ⟨36, true, ((mkRat (147643) 1000000))⟩,
    ⟨46, true, ((mkRat (20193) 62500))⟩,
    ⟨69, true, ((mkRat (61873) 500000))⟩,
    ⟨37, true, ((mkRat (333643) 1000000))⟩,
    ⟨39, true, ((mkRat (364389) 1000000))⟩,
    ⟨49, true, ((mkRat (76071) 250000))⟩,
    ⟨347, true, ((mkRat (335531) 1000000))⟩,
    ⟨359, true, ((mkRat (75939) 250000))⟩,
    ⟨467, true, ((mkRat (61113) 200000))⟩,
    ⟨35, true, ((mkRat (187709) 1000000))⟩,
    ⟨489, true, ((mkRat (97389) 1000000))⟩,
    ⟨78, true, ((mkRat (9213) 62500))⟩,
    ⟨245, true, ((mkRat (112949) 1000000))⟩,
    ⟨456, true, ((mkRat (134547) 1000000))⟩,
    ⟨79, true, ((mkRat (90723) 500000))⟩,
    ⟨389, true, ((mkRat (30787) 200000))⟩,
    ⟨24, true, ((mkRat (298949) 1000000))⟩,
    ⟨38, true, ((mkRat (423939) 1000000))⟩,
    ⟨49, false, ((mkRat (155739) 250000))⟩,
    ⟨345, true, ((mkRat (320547) 1000000))⟩,
    ⟨348, true, ((mkRat (86081) 250000))⟩,
    ⟨459, true, ((mkRat (118289) 1000000))⟩,
    ⟨458, true, ((mkRat (256981) 1000000))⟩,
    ⟨569, true, ((mkRat (117761) 1000000))⟩,
    ⟨689, true, ((mkRat (100159) 1000000))⟩,
    ⟨678, true, ((mkRat (991) 10000))⟩,
    ⟨457, false, ((mkRat (695949) 1000000))⟩,
    ⟨379, true, ((mkRat (29909) 200000))⟩,
    ⟨679, true, ((mkRat (119587) 1000000))⟩,
    ⟨35, true, ((mkRat (18771) 100000))⟩,
    ⟨57, true, ((mkRat (130693) 1000000))⟩,
    ⟨345, false, ((mkRat (340359) 500000))⟩,
    ⟨567, true, ((mkRat (64351) 500000))⟩,
    ⟨36, true, ((mkRat (36911) 250000))⟩,
    ⟨46, true, ((mkRat (80779) 250000))⟩,
    ⟨69, true, ((mkRat (99) 800))⟩,
    ⟨37, true, ((mkRat (83411) 250000))⟩,
    ⟨39, true, ((mkRat (182197) 500000))⟩,
    ⟨49, true, ((mkRat (304289) 1000000))⟩,
    ⟨347, true, ((mkRat (67109) 200000))⟩,
    ⟨359, true, ((mkRat (303761) 1000000))⟩,
    ⟨467, true, ((mkRat (305587) 1000000))⟩,
    ⟨489, true, ((mkRat (9739) 100000))⟩,
    ⟨78, true, ((mkRat (73713) 500000))⟩,
    ⟨456, true, ((mkRat (2691) 20000))⟩,
    ⟨79, true, ((mkRat (3629) 20000))⟩,
    ⟨389, true, ((mkRat (9621) 62500))⟩,
    ⟨38, true, ((mkRat (423957) 1000000))⟩,
    ⟨49, false, ((mkRat (124591) 200000))⟩,
    ⟨345, true, ((mkRat (6411) 20000))⟩,
    ⟨348, true, ((mkRat (172163) 500000))⟩,
    ⟨468, true, ((mkRat (290549) 1000000))⟩,
    ⟨459, true, ((mkRat (11829) 100000))⟩,
    ⟨678, true, ((mkRat (49551) 500000))⟩,
    ⟨379, true, ((mkRat (149547) 1000000))⟩,
    ⟨679, true, ((mkRat (11959) 100000))⟩,
    ⟨35, true, ((mkRat (187711) 1000000))⟩,
    ⟨45, false, ((mkRat (82333) 200000))⟩,
    ⟨57, true, ((mkRat (65347) 500000))⟩,
    ⟨58, true, ((mkRat (11749) 100000))⟩,
    ⟨567, true, ((mkRat (64353) 500000))⟩,
    ⟨46, true, ((mkRat (4039) 12500))⟩,
    ⟨69, true, ((mkRat (123751) 1000000))⟩,
    ⟨13, true, ((mkRat (397689) 1000000))⟩,
    ⟨49, true, ((mkRat (30429) 100000))⟩,
    ⟨347, true, ((mkRat (335547) 1000000))⟩,
    ⟨357, true, ((mkRat (157353) 500000))⟩,
    ⟨467, true, ((mkRat (30559) 100000))⟩,
    ⟨456, true, ((mkRat (134551) 1000000))⟩,
    ⟨158, true, ((mkRat (38533) 250000))⟩,
    ⟨389, true, ((mkRat (153937) 1000000))⟩,
    ⟨18, true, ((mkRat (182311) 500000))⟩,
    ⟨345, true, ((mkRat (320551) 1000000))⟩,
    ⟨348, true, ((mkRat (344327) 1000000))⟩,
    ⟨458, true, ((mkRat (32123) 125000))⟩,
    ⟨38, true, ((mkRat (10599) 25000))⟩,
    ⟨78, true, ((mkRat (147429) 1000000))⟩,
    ⟨678, true, ((mkRat (99103) 1000000))⟩,
    ⟨679, true, ((mkRat (119591) 1000000))⟩,
    ⟨467, true, ((mkRat (305591) 1000000))⟩,
    ⟨567, true, ((mkRat (128707) 1000000))⟩,
    ⟨46, true, ((mkRat (161561) 500000))⟩]
theorem bittt_node_rmmppppmmmmppppStage1Records_eq : bittt_node_rmmppppmmmmppppStage1Records = bittt_node_rmmppppmmmmppppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmppppStage1Area0_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area1_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area2_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area3_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area4_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area5_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area6_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area7_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area8_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area9_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area10_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area11_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area12_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area13_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area14_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area15_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area16_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area17_checked :
    bittt_node_rmmppppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records (204,11) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Area_checked :
    bittt_node_rmmppppmmmmppppStage1.area.check .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmppppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 11)] bittt_node_rmmppppmmmmppppStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmppppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppppStage1Area0_checked, bittt_node_rmmppppmmmmppppStage1Area1_checked, bittt_node_rmmppppmmmmppppStage1Area2_checked, bittt_node_rmmppppmmmmppppStage1Area3_checked, bittt_node_rmmppppmmmmppppStage1Area4_checked, bittt_node_rmmppppmmmmppppStage1Area5_checked, bittt_node_rmmppppmmmmppppStage1Area6_checked, bittt_node_rmmppppmmmmppppStage1Area7_checked, bittt_node_rmmppppmmmmppppStage1Area8_checked, bittt_node_rmmppppmmmmppppStage1Area9_checked, bittt_node_rmmppppmmmmppppStage1Area10_checked, bittt_node_rmmppppmmmmppppStage1Area11_checked, bittt_node_rmmppppmmmmppppStage1Area12_checked, bittt_node_rmmppppmmmmppppStage1Area13_checked, bittt_node_rmmppppmmmmppppStage1Area14_checked, bittt_node_rmmppppmmmmppppStage1Area15_checked, bittt_node_rmmppppmmmmppppStage1Area16_checked, bittt_node_rmmppppmmmmppppStage1Area17_checked]

theorem bittt_node_rmmppppmmmmppppStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Factors3_checked :
    (listSlice bittt_node_rmmppppmmmmppppStage1.coordinate.factors (24,3)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Factors_checked : bittt_node_rmmppppmmmmppppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppppStage1Factors0_checked, bittt_node_rmmppppmmmmppppStage1Factors1_checked, bittt_node_rmmppppmmmmppppStage1Factors2_checked, bittt_node_rmmppppmmmmppppStage1Factors3_checked]

def bittt_node_rmmppppmmmmppppStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmppppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmppppStage1CutBox1 : Box := [((mkRat (397689) 1000000), (mkRat (195461) 200000)), ((mkRat (298949) 1000000), (mkRat (36347) 40000)), ((mkRat (51173) 500000), (mkRat (80209) 200000)), ((mkRat (23771) 250000), (mkRat (65911) 250000)), ((mkRat (114221) 1000000), (mkRat (2387) 4000)), ((mkRat (111883) 500000), (mkRat (67827) 100000)), ((mkRat (337309) 1000000), (mkRat (880667) 1000000)), ((mkRat (223541) 1000000), (mkRat (631357) 1000000)), ((mkRat (880243) 1000000), 1), ((mkRat (122817) 250000), (mkRat (881621) 1000000)), ((mkRat (380661) 500000), (mkRat (880667) 1000000)), ((mkRat (708029) 1000000), 1), ((mkRat (344521) 1000000), (mkRat (24759) 31250)), ((mkRat (89151) 200000), (mkRat (864643) 1000000))]
theorem bittt_node_rmmppppmmmmppppStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1CutData1 = some bittt_node_rmmppppmmmmppppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmppppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmppppStage1CutBox2 : Box := [((mkRat (414029) 1000000), (mkRat (195461) 200000)), ((mkRat (298949) 1000000), (mkRat (906421) 1000000)), ((mkRat (51173) 500000), (mkRat (80209) 200000)), ((mkRat (95159) 1000000), (mkRat (65911) 250000)), ((mkRat (114221) 1000000), (mkRat (2387) 4000)), ((mkRat (111883) 500000), (mkRat (67827) 100000)), ((mkRat (337309) 1000000), (mkRat (880667) 1000000)), ((mkRat (223541) 1000000), (mkRat (631357) 1000000)), ((mkRat (880243) 1000000), 1), ((mkRat (61499) 125000), (mkRat (440803) 500000)), ((mkRat (380661) 500000), (mkRat (880667) 1000000)), ((mkRat (708029) 1000000), 1), ((mkRat (344521) 1000000), (mkRat (24759) 31250)), ((mkRat (89151) 200000), (mkRat (864643) 1000000))]
theorem bittt_node_rmmppppmmmmppppStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1CutBox1 bittt_node_rmmppppmmmmppppStage1CutData2 = some bittt_node_rmmppppmmmmppppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1CutData3 : List Cut := (bittt_node_rmmppppmmmmppppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmppppStage1CutBox3 : Box := [((mkRat (414029) 1000000), (mkRat (974031) 1000000)), ((mkRat (298949) 1000000), (mkRat (906421) 1000000)), ((mkRat (51173) 500000), (mkRat (80209) 200000)), ((mkRat (95159) 1000000), (mkRat (65911) 250000)), ((mkRat (114221) 1000000), (mkRat (149037) 250000)), ((mkRat (111883) 500000), (mkRat (168211) 250000)), ((mkRat (337309) 1000000), (mkRat (880657) 1000000)), ((mkRat (223541) 1000000), (mkRat (315057) 500000)), ((mkRat (880243) 1000000), 1), ((mkRat (61499) 125000), (mkRat (440803) 500000)), ((mkRat (380661) 500000), (mkRat (880667) 1000000)), ((mkRat (708029) 1000000), 1), ((mkRat (344521) 1000000), (mkRat (24759) 31250)), ((mkRat (89151) 200000), (mkRat (864643) 1000000))]
theorem bittt_node_rmmppppmmmmppppStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1CutBox2 bittt_node_rmmppppmmmmppppStage1CutData3 = some bittt_node_rmmppppmmmmppppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1CutData4 : List Cut := (bittt_node_rmmppppmmmmppppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmppppStage1CutBox4 : Box := [((mkRat (414029) 1000000), (mkRat (974031) 1000000)), ((mkRat (298949) 1000000), (mkRat (906421) 1000000)), ((mkRat (51173) 500000), (mkRat (80209) 200000)), ((mkRat (95159) 1000000), (mkRat (65911) 250000)), ((mkRat (114293) 1000000), (mkRat (589057) 1000000)), ((mkRat (111883) 500000), (mkRat (168211) 250000)), ((mkRat (337309) 1000000), (mkRat (880657) 1000000)), ((mkRat (223697) 1000000), (mkRat (315057) 500000)), ((mkRat (880243) 1000000), 1), ((mkRat (61499) 125000), (mkRat (440803) 500000)), ((mkRat (380661) 500000), (mkRat (880667) 1000000)), ((mkRat (708029) 1000000), 1), ((mkRat (344521) 1000000), (mkRat (39143) 50000)), ((mkRat (89151) 200000), (mkRat (54037) 62500))]
theorem bittt_node_rmmppppmmmmppppStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1CutBox3 bittt_node_rmmppppmmmmppppStage1CutData4 = some bittt_node_rmmppppmmmmppppStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1CutData5 : List Cut := (bittt_node_rmmppppmmmmppppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmppppStage1CutBox5 : Box := [((mkRat (414029) 1000000), (mkRat (974031) 1000000)), ((mkRat (298949) 1000000), (mkRat (906421) 1000000)), ((mkRat (51173) 500000), (mkRat (80209) 200000)), ((mkRat (95159) 1000000), (mkRat (65911) 250000)), ((mkRat (114293) 1000000), (mkRat (589057) 1000000)), ((mkRat (112649) 500000), (mkRat (168211) 250000)), ((mkRat (43051) 125000), (mkRat (880657) 1000000)), ((mkRat (223697) 1000000), (mkRat (629659) 1000000)), ((mkRat (880243) 1000000), 1), ((mkRat (61499) 125000), (mkRat (440803) 500000)), ((mkRat (380661) 500000), (mkRat (880667) 1000000)), ((mkRat (708029) 1000000), 1), ((mkRat (346707) 1000000), (mkRat (39143) 50000)), ((mkRat (475447) 1000000), (mkRat (54037) 62500))]
theorem bittt_node_rmmppppmmmmppppStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1CutBox4 bittt_node_rmmppppmmmmppppStage1CutData5 = some bittt_node_rmmppppmmmmppppStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1CutData6 : List Cut := (bittt_node_rmmppppmmmmppppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmppppStage1CutBox6 : Box := [((mkRat (414029) 1000000), (mkRat (974031) 1000000)), ((mkRat (298949) 1000000), (mkRat (906421) 1000000)), ((mkRat (102601) 1000000), (mkRat (100249) 250000)), ((mkRat (95159) 1000000), (mkRat (65911) 250000)), ((mkRat (114293) 1000000), (mkRat (589057) 1000000)), ((mkRat (112649) 500000), (mkRat (168211) 250000)), ((mkRat (43051) 125000), (mkRat (880657) 1000000)), ((mkRat (223697) 1000000), (mkRat (629659) 1000000)), ((mkRat (176133) 200000), 1), ((mkRat (61499) 125000), (mkRat (440803) 500000)), ((mkRat (380661) 500000), (mkRat (880657) 1000000)), ((mkRat (8851) 12500), 1), ((mkRat (346707) 1000000), (mkRat (39143) 50000)), ((mkRat (475447) 1000000), (mkRat (54037) 62500))]
theorem bittt_node_rmmppppmmmmppppStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1CutBox5 bittt_node_rmmppppmmmmppppStage1CutData6 = some bittt_node_rmmppppmmmmppppStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1CutData7 : List Cut := (bittt_node_rmmppppmmmmppppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmppppStage1CutBox7 : Box := [((mkRat (414029) 1000000), (mkRat (974031) 1000000)), ((mkRat (298949) 1000000), (mkRat (906063) 1000000)), ((mkRat (102601) 1000000), (mkRat (100249) 250000)), ((mkRat (95479) 1000000), (mkRat (263611) 1000000)), ((mkRat (114293) 1000000), (mkRat (589057) 1000000)), ((mkRat (112649) 500000), (mkRat (168211) 250000)), ((mkRat (43051) 125000), (mkRat (880657) 1000000)), ((mkRat (223697) 1000000), (mkRat (629659) 1000000)), ((mkRat (176133) 200000), 1), ((mkRat (246171) 500000), (mkRat (440803) 500000)), ((mkRat (38069) 50000), (mkRat (880657) 1000000)), ((mkRat (8851) 12500), 1), ((mkRat (346707) 1000000), (mkRat (39143) 50000)), ((mkRat (475447) 1000000), (mkRat (54037) 62500))]
theorem bittt_node_rmmppppmmmmppppStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1CutBox6 bittt_node_rmmppppmmmmppppStage1CutData7 = some bittt_node_rmmppppmmmmppppStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1CutData8 : List Cut := (bittt_node_rmmppppmmmmppppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmppppStage1CutBox8 : Box := [((mkRat (414029) 1000000), (mkRat (973993) 1000000)), ((mkRat (298949) 1000000), (mkRat (906063) 1000000)), ((mkRat (102601) 1000000), (mkRat (100249) 250000)), ((mkRat (95479) 1000000), (mkRat (263611) 1000000)), ((mkRat (114293) 1000000), (mkRat (589057) 1000000)), ((mkRat (112649) 500000), (mkRat (67269) 100000)), ((mkRat (43051) 125000), (mkRat (880609) 1000000)), ((mkRat (223697) 1000000), (mkRat (629659) 1000000)), ((mkRat (176133) 200000), 1), ((mkRat (246171) 500000), (mkRat (17631) 20000)), ((mkRat (38069) 50000), (mkRat (880617) 1000000)), ((mkRat (8851) 12500), 1), ((mkRat (346707) 1000000), (mkRat (39143) 50000)), ((mkRat (475447) 1000000), (mkRat (54037) 62500))]
theorem bittt_node_rmmppppmmmmppppStage1Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1CutBox7 bittt_node_rmmppppmmmmppppStage1CutData8 = some bittt_node_rmmppppmmmmppppStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1CutData9 : List Cut := (bittt_node_rmmppppmmmmppppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmppppStage1CutBox9 : Box := [((mkRat (414029) 1000000), (mkRat (973993) 1000000)), ((mkRat (298949) 1000000), (mkRat (906063) 1000000)), ((mkRat (102601) 1000000), (mkRat (100249) 250000)), ((mkRat (95479) 1000000), (mkRat (263611) 1000000)), ((mkRat (114511) 1000000), (mkRat (294497) 500000)), ((mkRat (112649) 500000), (mkRat (67269) 100000)), ((mkRat (43051) 125000), (mkRat (880609) 1000000)), ((mkRat (224141) 1000000), (mkRat (629659) 1000000)), ((mkRat (176133) 200000), 1), ((mkRat (246171) 500000), (mkRat (17631) 20000)), ((mkRat (38069) 50000), (mkRat (880617) 1000000)), ((mkRat (8851) 12500), 1), ((mkRat (346707) 1000000), (mkRat (778863) 1000000)), ((mkRat (475447) 1000000), (mkRat (172857) 200000))]
theorem bittt_node_rmmppppmmmmppppStage1Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1CutBox8 bittt_node_rmmppppmmmmppppStage1CutData9 = some bittt_node_rmmppppmmmmppppStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1CutData10 : List Cut := (bittt_node_rmmppppmmmmppppStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmppppStage1CutBox10 : Box := [((mkRat (414029) 1000000), (mkRat (973993) 1000000)), ((mkRat (298949) 1000000), (mkRat (906063) 1000000)), ((mkRat (102601) 1000000), (mkRat (100249) 250000)), ((mkRat (95479) 1000000), (mkRat (263611) 1000000)), ((mkRat (114511) 1000000), (mkRat (294497) 500000)), ((mkRat (56373) 250000), (mkRat (67269) 100000)), ((mkRat (172261) 500000), (mkRat (880609) 1000000)), ((mkRat (224141) 1000000), (mkRat (629539) 1000000)), ((mkRat (176133) 200000), 1), ((mkRat (246171) 500000), (mkRat (17631) 20000)), ((mkRat (38069) 50000), (mkRat (880617) 1000000)), ((mkRat (8851) 12500), 1), ((mkRat (69937) 200000), (mkRat (778863) 1000000)), ((mkRat (238167) 500000), (mkRat (172857) 200000))]
theorem bittt_node_rmmppppmmmmppppStage1Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1CutBox9 bittt_node_rmmppppmmmmppppStage1CutData10 = some bittt_node_rmmppppmmmmppppStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1CutData11 : List Cut := (bittt_node_rmmppppmmmmppppStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmppppStage1CutBox11 : Box := [((mkRat (414029) 1000000), (mkRat (973993) 1000000)), ((mkRat (298949) 1000000), (mkRat (906063) 1000000)), ((mkRat (102641) 1000000), (mkRat (25049) 62500)), ((mkRat (95479) 1000000), (mkRat (32933) 125000)), ((mkRat (114511) 1000000), (mkRat (294497) 500000)), ((mkRat (56373) 250000), (mkRat (67269) 100000)), ((mkRat (172261) 500000), (mkRat (880609) 1000000)), ((mkRat (224141) 1000000), (mkRat (629539) 1000000)), ((mkRat (880771) 1000000), 1), ((mkRat (246171) 500000), (mkRat (17631) 20000)), ((mkRat (38069) 50000), (mkRat (880617) 1000000)), ((mkRat (708321) 1000000), 1), ((mkRat (69937) 200000), (mkRat (778863) 1000000)), ((mkRat (238167) 500000), (mkRat (172857) 200000))]
theorem bittt_node_rmmppppmmmmppppStage1Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1CutBox10 bittt_node_rmmppppmmmmppppStage1CutData11 = some bittt_node_rmmppppmmmmppppStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1CutData12 : List Cut := (bittt_node_rmmppppmmmmppppStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmmppppStage1CutBox12 : Box := [((mkRat (103513) 250000), (mkRat (973993) 1000000)), ((mkRat (298949) 1000000), (mkRat (905953) 1000000)), ((mkRat (102641) 1000000), (mkRat (25049) 62500)), ((mkRat (95479) 1000000), (mkRat (32933) 125000)), ((mkRat (114511) 1000000), (mkRat (294497) 500000)), ((mkRat (56373) 250000), (mkRat (67269) 100000)), ((mkRat (172261) 500000), (mkRat (880609) 1000000)), ((mkRat (224141) 1000000), (mkRat (629539) 1000000)), ((mkRat (880771) 1000000), 1), ((mkRat (492789) 1000000), (mkRat (17631) 20000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (708321) 1000000), 1), ((mkRat (69937) 200000), (mkRat (778863) 1000000)), ((mkRat (238167) 500000), (mkRat (172857) 200000))]
theorem bittt_node_rmmppppmmmmppppStage1Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1CutBox11 bittt_node_rmmppppmmmmppppStage1CutData12 = some bittt_node_rmmppppmmmmppppStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1CutData13 : List Cut := (bittt_node_rmmppppmmmmppppStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmmmppppStage1CutBox13 : Box := [((mkRat (103513) 250000), (mkRat (486913) 500000)), ((mkRat (298949) 1000000), (mkRat (905953) 1000000)), ((mkRat (102641) 1000000), (mkRat (25049) 62500)), ((mkRat (95479) 1000000), (mkRat (32933) 125000)), ((mkRat (114529) 1000000), (mkRat (294497) 500000)), ((mkRat (56373) 250000), (mkRat (67269) 100000)), ((mkRat (172261) 500000), (mkRat (880609) 1000000)), ((mkRat (224231) 1000000), (mkRat (629539) 1000000)), ((mkRat (880771) 1000000), 1), ((mkRat (492789) 1000000), (mkRat (17631) 20000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (708321) 1000000), 1), ((mkRat (69937) 200000), (mkRat (155747) 200000)), ((mkRat (238167) 500000), (mkRat (172779) 200000))]
theorem bittt_node_rmmppppmmmmppppStage1Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1CutBox12 bittt_node_rmmppppmmmmppppStage1CutData13 = some bittt_node_rmmppppmmmmppppStage1CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1CutData14 : List Cut := (bittt_node_rmmppppmmmmppppStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmmmmppppStage1CutBox14 : Box := [((mkRat (103513) 250000), (mkRat (486913) 500000)), ((mkRat (298949) 1000000), (mkRat (905953) 1000000)), ((mkRat (102641) 1000000), (mkRat (25049) 62500)), ((mkRat (95479) 1000000), (mkRat (32933) 125000)), ((mkRat (114529) 1000000), (mkRat (117779) 200000)), ((mkRat (112771) 500000), (mkRat (67269) 100000)), ((mkRat (172261) 500000), (mkRat (880609) 1000000)), ((mkRat (224231) 1000000), (mkRat (629539) 1000000)), ((mkRat (440513) 500000), 1), ((mkRat (492789) 1000000), (mkRat (17631) 20000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (708321) 1000000), 1), ((mkRat (349769) 1000000), (mkRat (155747) 200000)), ((mkRat (238201) 500000), (mkRat (172779) 200000))]
theorem bittt_node_rmmppppmmmmppppStage1Cut14_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1CutBox13 bittt_node_rmmppppmmmmppppStage1CutData14 = some bittt_node_rmmppppmmmmppppStage1CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppStage1CutData15 : List Cut := (bittt_node_rmmppppmmmmppppStage1.coordinate.updates.drop 70).take 1
def bittt_node_rmmppppmmmmppppStage1CutBox15 : Box := [((mkRat (103513) 250000), (mkRat (486913) 500000)), ((mkRat (298949) 1000000), (mkRat (905953) 1000000)), ((mkRat (102641) 1000000), (mkRat (25049) 62500)), ((mkRat (95479) 1000000), (mkRat (32933) 125000)), ((mkRat (114529) 1000000), (mkRat (117779) 200000)), ((mkRat (112771) 500000), (mkRat (67269) 100000)), ((mkRat (172261) 500000), (mkRat (880609) 1000000)), ((mkRat (224231) 1000000), (mkRat (629539) 1000000)), ((mkRat (440513) 500000), 1), ((mkRat (492789) 1000000), (mkRat (17631) 20000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (141669) 200000), 1), ((mkRat (349769) 1000000), (mkRat (155747) 200000)), ((mkRat (238201) 500000), (mkRat (172779) 200000))]
theorem bittt_node_rmmppppmmmmppppStage1Cut15_checked : fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1CutBox14 bittt_node_rmmppppmmmmppppStage1CutData15 = some bittt_node_rmmppppmmmmppppStage1CutBox15 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1.coordinate.updates = some bittt_node_rmmppppmmmmppppStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmppppStage1CutData1 ++ (bittt_node_rmmppppmmmmppppStage1CutData2 ++ (bittt_node_rmmppppmmmmppppStage1CutData3 ++ (bittt_node_rmmppppmmmmppppStage1CutData4 ++ (bittt_node_rmmppppmmmmppppStage1CutData5 ++ (bittt_node_rmmppppmmmmppppStage1CutData6 ++ (bittt_node_rmmppppmmmmppppStage1CutData7 ++ (bittt_node_rmmppppmmmmppppStage1CutData8 ++ (bittt_node_rmmppppmmmmppppStage1CutData9 ++ (bittt_node_rmmppppmmmmppppStage1CutData10 ++ (bittt_node_rmmppppmmmmppppStage1CutData11 ++ (bittt_node_rmmppppmmmmppppStage1CutData12 ++ (bittt_node_rmmppppmmmmppppStage1CutData13 ++ (bittt_node_rmmppppmmmmppppStage1CutData14 ++ (bittt_node_rmmppppmmmmppppStage1CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmppppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmppppStage1CutBox15 = bittt_node_rmmppppmmmmppppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1Input updates = some bittt_node_rmmppppmmmmppppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage1Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage1Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppStage1Cut14_checked (bittt_node_rmmppppmmmmppppStage1Cut15_checked))))))))))))))))

theorem bittt_node_rmmppppmmmmppppStage1Coordinate_checked :
    bittt_node_rmmppppmmmmppppStage1.coordinate.check .bittt bittt_node_rmmppppmmmmppppStage1Input bittt_node_rmmppppmmmmppppStage1Facts5 bittt_node_rmmppppmmmmppppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmppppStage1Factors_checked bittt_node_rmmppppmmmmppppStage1Cuts_checked

theorem bittt_node_rmmppppmmmmppppStage1_checked : bittt_node_rmmppppmmmmppppStage1.check .bittt bittt_node_rmmppppmmmmppppStage1Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmppppStage1Signs_checked bittt_node_rmmppppmmmmppppStage1Area_checked (bittt_node_rmmppppmmmmppppStage1Records_eq ▸ bittt_node_rmmppppmmmmppppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
