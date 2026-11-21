module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-1028421991) 113375000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 8⟩ ((1, 6, 8), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨5, 0, 1, 8, 9⟩ ((5, 8, 9), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 3, 5, 6, 9⟩ ((6, 8, 9), true),
    .capacity ⟨(0, 8, 9), [5], 6, ((0, 6, 8), true)⟩ true ((mkRat (9204968149) 15625000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 9) false, ((mkRat (54371777) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 2, 9) true .box, ((mkRat (882153) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 3, 9) 5), [45, 5, 13], ⟨areaIndex (3, 5, 9), false, ((mkRat (481009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [45, 29, 13], ⟨areaIndex (0, 3, 5), false, ((mkRat (667009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [47, 33, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (113511) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [48, 27, 32], ⟨areaIndex (3, 7, 9), false, ((mkRat (529769) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [49, 27, 33], ⟨areaIndex (3, 8, 9), false, ((mkRat (529763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [7, 1, 10, 0, 43], ⟨areaIndex (0, 1, 8), true, ((mkRat (512011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 2, 0, 13, 45], ⟨areaIndex (0, 1, 5), true, ((mkRat (146799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [16, 56, 17, 0, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (52749) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [19, 5, 57, 4, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (2859) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [27, 0, 19, 8, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (13021) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [28, 0, 57, 6, 51], ⟨areaIndex (1, 3, 6), true, ((mkRat (6967) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 9⟩), [59, 5, 57, 8, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (13693) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [58, 6, 28, 4, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (66397) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [61, 6, 28, 8, 51], ⟨areaIndex (3, 6, 9), true, ((mkRat (28009) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 21, 4, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (11919) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [27, 9, 32, 4, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (62761) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [27, 10, 33, 4, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (62761) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [27, 10, 33, 4, 49], ⟨areaIndex (0, 4, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 13, 26, 5, 50], ⟨areaIndex (0, 2, 5), true, ((mkRat (21577) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [27, 2, 21, 8, 52], ⟨areaIndex (1, 3, 9), true, ((mkRat (23337) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [27, 14, 32, 8, 52], ⟨areaIndex (3, 7, 9), true, ((mkRat (39859) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 15, 33, 8, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (39859) 200000))⟩⟩,
    ⟨.relation (.six 0 5 3 7 8 9), [30, 13, 35, 5, 70, 12, 54], ⟨areaIndex (0, 5, 7), true, ((mkRat (10029) 100000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [16, 13, 23, 2, 17, 8, 42], ⟨areaIndex (1, 3, 5), true, ((mkRat (85681) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [64, 68, 4, 17, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (6223) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [66, 68, 10, 23, 7, 74, 43], ⟨areaIndex (2, 5, 8), true, ((mkRat (66123) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [27, 68, 67, 23, 8, 74, 43], ⟨areaIndex (2, 5, 9), true, ((mkRat (19159) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 68, 56], ⟨areaIndex (0, 1, 2), true, ((mkRat (86921) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [60, 6, 37], ⟨areaIndex (0, 1, 6), false, ((mkRat (99441) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [65, 4, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (94559) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [33, 47, 67], ⟨areaIndex (0, 8, 9), false, ((mkRat (266991) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [72, 13, 34], ⟨areaIndex (0, 7, 9), true, ((mkRat (28629) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 70, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (77059) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 71, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (77059) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 3, 7, 8, 9) true)) ⟨areaIndex (0, 3, 9), areaIndex (0, 8, 9), areaIndex (0, 3, 8), (mkRat (1023) 1000)⟩, [8, 80], ⟨areaIndex (0, 3, 8), true, ((mkRat (82937) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 2, false⟩, [37, 73, 5, 56, 77, 3], ⟨areaIndex (0, 2, 5), true, ((mkRat (1729) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [37, 73, 5, 56, 67, 21, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (55587) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [78, 22, 11, 56, 4, 64, 62], ⟨areaIndex (3, 4, 5), true, ((mkRat (222011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [78, 22, 11, 56, 8, 69, 63], ⟨areaIndex (3, 5, 9), true, ((mkRat (188797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 5, 0, 3, true⟩, [42, 76, 13, 85, 3, 45], ⟨areaIndex (0, 3, 5), false, ((mkRat (605069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [89, 28, 11, 6, 0, 73], ⟨areaIndex (1, 3, 6), true, ((mkRat (133007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [46, 32, 81, 67, 40, 41], ⟨areaIndex (0, 2, 9), false, ((mkRat (219759) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [47, 33, 15, 67, 79, 82, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (40509) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [48, 32, 92, 27, 43, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (841067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [49, 33, 71, 27, 0, 1, 55], ⟨areaIndex (0, 1, 9), true, ((mkRat (225531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [49, 33, 71, 27, 23, 74, 75], ⟨areaIndex (2, 5, 9), true, ((mkRat (81367) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [93, 5, 13], ⟨areaIndex (3, 5, 9), false, ((mkRat (469067) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [93, 88, 13], ⟨areaIndex (0, 3, 5), false, ((mkRat (55927) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 18, 90], ⟨areaIndex (1, 2, 3), true, ((mkRat (319007) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 92, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (77709) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [84, 1, 10, 0, 43], ⟨areaIndex (0, 1, 8), true, ((mkRat (516959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 94, 0, 13, 93], ⟨areaIndex (0, 1, 5), true, ((mkRat (151551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [4, 13, 5, 67, 93], ⟨areaIndex (0, 4, 5), true, ((mkRat (1587) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [27, 0, 64, 8, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (12413) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [28, 0, 73, 6, 97], ⟨areaIndex (1, 3, 6), true, ((mkRat (143899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [87, 6, 28, 4, 97], ⟨areaIndex (3, 4, 6), true, ((mkRat (44069) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [88, 6, 28, 8, 97], ⟨areaIndex (3, 6, 9), true, ((mkRat (73399) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 13, 95, 5, 96], ⟨areaIndex (0, 2, 5), true, ((mkRat (15211) 100000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [98, 13, 23, 94, 17, 8, 91], ⟨areaIndex (1, 3, 5), true, ((mkRat (35751) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [64, 107, 4, 17, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (66447) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [83, 107, 10, 23, 84, 109, 43], ⟨areaIndex (2, 5, 8), true, ((mkRat (59781) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 15, 87, 13, 83, 43], ⟨areaIndex (5, 8, 9), true, ((mkRat (2147) 20000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 35, 99, 15, 79, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (211823) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [104, 6, 37], ⟨areaIndex (0, 1, 6), false, ((mkRat (763101) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [99, 4, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (131929) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [83, 4, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (397309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 111], ⟨areaIndex (0, 8, 9), true, ((mkRat (5867) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 112, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (397823) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [33, 86, 111], ⟨areaIndex (4, 5, 8), true, ((mkRat (77881) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [37, 108, 5, 101, 67, 21, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (111959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [113, 22, 11, 101, 4, 64, 105], ⟨areaIndex (3, 4, 5), true, ((mkRat (129343) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [113, 22, 11, 101, 8, 103, 106], ⟨areaIndex (3, 5, 9), true, ((mkRat (1099) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [97, 28, 11, 6, 0, 108], ⟨areaIndex (1, 3, 6), true, ((mkRat (18141) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [93, 121, 13, 5, 93], ⟨areaIndex (0, 3, 5), false, ((mkRat (528267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 1, false⟩, [47, 118, 12, 102, 38, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (495459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [47, 33, 116, 67, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (219847) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [47, 33, 116, 67, 114, 99, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (217191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [49, 33, 112, 27, 0, 1, 100], ⟨areaIndex (0, 1, 9), true, ((mkRat (113087) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [49, 33, 112, 27, 23, 109, 110], ⟨areaIndex (2, 5, 9), true, ((mkRat (173447) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 18, 122], ⟨areaIndex (1, 2, 3), true, ((mkRat (41391) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 126, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (403191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [115, 1, 10, 0, 43], ⟨areaIndex (0, 1, 8), true, ((mkRat (52311) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 127, 0, 13, 93], ⟨areaIndex (0, 1, 5), true, ((mkRat (30353) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [28, 0, 108, 6, 123], ⟨areaIndex (1, 3, 6), true, ((mkRat (76823) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [120, 6, 28, 4, 123], ⟨areaIndex (3, 4, 6), true, ((mkRat (96539) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [121, 6, 28, 8, 123], ⟨areaIndex (3, 6, 9), true, ((mkRat (20109) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 21, 4, 125], ⟨areaIndex (1, 3, 4), true, ((mkRat (3077) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 13, 128, 5, 96], ⟨areaIndex (0, 2, 5), true, ((mkRat (79241) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [129, 13, 23, 127, 17, 8, 91], ⟨areaIndex (1, 3, 5), true, ((mkRat (90121) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [136, 137, 4, 17, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (27019) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [117, 137, 10, 23, 115, 139, 43], ⟨areaIndex (2, 5, 8), true, ((mkRat (62611) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 116, 120, 13, 117, 43], ⟨areaIndex (5, 8, 9), true, ((mkRat (3831) 31250))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 35, 130, 116, 114, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (14331) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [133, 6, 37], ⟨areaIndex (0, 1, 6), false, ((mkRat (376677) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [130, 4, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (34813) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [117, 4, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (409837) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 141], ⟨areaIndex (0, 8, 9), true, ((mkRat (19287) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 142, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (6489) 15625))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [33, 119, 141], ⟨areaIndex (4, 5, 8), true, ((mkRat (327551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [37, 138, 5, 132, 67, 21, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (28029) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [143, 22, 11, 132, 4, 136, 134], ⟨areaIndex (3, 4, 5), true, ((mkRat (136587) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [143, 22, 11, 132, 8, 103, 135], ⟨areaIndex (3, 5, 9), true, ((mkRat (231343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [123, 28, 11, 6, 37, 124], ⟨areaIndex (0, 1, 6), false, ((mkRat (73513) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [123, 28, 11, 6, 0, 138], ⟨areaIndex (1, 3, 6), true, ((mkRat (153907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [93, 151, 13, 5, 93], ⟨areaIndex (0, 3, 5), false, ((mkRat (129181) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 1, false⟩, [47, 148, 12, 102, 38, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (478343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [47, 33, 146, 67, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (106113) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [47, 33, 146, 67, 144, 130, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (45953) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [49, 33, 142, 27, 0, 1, 131], ⟨areaIndex (0, 1, 9), true, ((mkRat (226973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [49, 33, 142, 27, 23, 139, 140], ⟨areaIndex (2, 5, 9), true, ((mkRat (35383) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 18, 153], ⟨areaIndex (1, 2, 3), true, ((mkRat (339907) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 157, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (83153) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [145, 1, 10, 0, 43], ⟨areaIndex (0, 1, 8), true, ((mkRat (104857) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 158, 0, 13, 93], ⟨areaIndex (0, 1, 5), true, ((mkRat (15203) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [27, 0, 136, 8, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (40593) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [150, 6, 28, 4, 154], ⟨areaIndex (3, 4, 6), true, ((mkRat (199999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [151, 6, 28, 8, 154], ⟨areaIndex (3, 6, 9), true, ((mkRat (166543) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 21, 4, 156], ⟨areaIndex (1, 3, 4), true, ((mkRat (51) 250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 13, 159, 5, 96], ⟨areaIndex (0, 2, 5), true, ((mkRat (5017) 31250))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [160, 13, 23, 158, 17, 8, 91], ⟨areaIndex (1, 3, 5), true, ((mkRat (11339) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [167, 168, 4, 17, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (136637) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [147, 168, 10, 23, 145, 170, 43], ⟨areaIndex (2, 5, 8), true, ((mkRat (319057) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 146, 150, 13, 147, 43], ⟨areaIndex (5, 8, 9), true, ((mkRat (66359) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 35, 161, 146, 144, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (1929) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [161, 4, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (145539) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [147, 4, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (42731) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 172], ⟨areaIndex (0, 8, 9), true, ((mkRat (159359) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 173, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (3417) 8000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [33, 149, 172], ⟨areaIndex (4, 5, 8), true, ((mkRat (168917) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [37, 169, 5, 163, 67, 21, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (56121) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [152, 22, 11, 163, 4, 167, 165], ⟨areaIndex (3, 4, 5), true, ((mkRat (35153) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [152, 22, 11, 163, 8, 164, 166], ⟨areaIndex (3, 5, 9), true, ((mkRat (118939) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [154, 28, 11, 6, 37, 155], ⟨areaIndex (0, 1, 6), false, ((mkRat (726133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [154, 28, 11, 6, 0, 169], ⟨areaIndex (1, 3, 6), true, ((mkRat (78779) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [93, 181, 13, 5, 93], ⟨areaIndex (0, 3, 5), false, ((mkRat (510189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 1, false⟩, [47, 178, 12, 102, 38, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (233681) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [47, 33, 176, 67, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (207163) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [47, 33, 176, 67, 174, 161, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (47967) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [49, 33, 173, 27, 0, 1, 162], ⟨areaIndex (0, 1, 9), true, ((mkRat (113563) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [49, 33, 173, 27, 23, 170, 171], ⟨areaIndex (2, 5, 9), true, ((mkRat (44709) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 18, 183], ⟨areaIndex (1, 2, 3), true, ((mkRat (171779) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 187, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (85167) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [175, 1, 10, 0, 43], ⟨areaIndex (0, 1, 8), true, ((mkRat (131481) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 188, 0, 13, 93], ⟨areaIndex (0, 1, 5), true, ((mkRat (1901) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [27, 0, 167, 8, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (51979) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [180, 6, 28, 4, 184], ⟨areaIndex (3, 4, 6), true, ((mkRat (51007) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [181, 6, 28, 8, 184], ⟨areaIndex (3, 6, 9), true, ((mkRat (169867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 21, 4, 186], ⟨areaIndex (1, 3, 4), true, ((mkRat (41797) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 13, 189, 5, 96], ⟨areaIndex (0, 2, 5), true, ((mkRat (161687) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [190, 13, 23, 188, 17, 8, 91], ⟨areaIndex (1, 3, 5), true, ((mkRat (181859) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [197, 198, 4, 17, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (34419) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [177, 198, 10, 23, 175, 200, 43], ⟨areaIndex (2, 5, 8), true, ((mkRat (324321) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 176, 180, 13, 177, 43], ⟨areaIndex (5, 8, 9), true, ((mkRat (69603) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 35, 191, 176, 174, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (125023) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [191, 4, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (75287) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [177, 4, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (439139) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 202], ⟨areaIndex (0, 8, 9), true, ((mkRat (162603) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 203, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (218023) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [33, 179, 202], ⟨areaIndex (4, 5, 8), true, ((mkRat (5382) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [37, 199, 5, 193, 67, 21, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (3509) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [182, 22, 11, 193, 4, 197, 195], ⟨areaIndex (3, 4, 5), true, ((mkRat (142933) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [182, 22, 11, 193, 8, 194, 196], ⟨areaIndex (3, 5, 9), true, ((mkRat (60467) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [184, 28, 11, 6, 37, 185], ⟨areaIndex (0, 1, 6), false, ((mkRat (720623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [184, 28, 11, 6, 0, 199], ⟨areaIndex (1, 3, 6), true, ((mkRat (19957) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [93, 211, 13, 5, 93], ⟨areaIndex (0, 3, 5), false, ((mkRat (506199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 1, false⟩, [47, 208, 12, 102, 38, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (230149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [47, 33, 206, 67, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (203919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [47, 33, 206, 67, 204, 191, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (61867) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [49, 33, 203, 27, 0, 1, 192], ⟨areaIndex (0, 1, 9), true, ((mkRat (227339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [49, 33, 203, 27, 23, 200, 201], ⟨areaIndex (2, 5, 9), true, ((mkRat (180289) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 18, 213], ⟨areaIndex (1, 2, 3), true, ((mkRat (43207) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 217, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (108367) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [205, 1, 10, 0, 43], ⟨areaIndex (0, 1, 8), true, ((mkRat (263517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 218, 0, 13, 93], ⟨areaIndex (0, 1, 5), true, ((mkRat (152151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [27, 0, 197, 8, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (105703) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [210, 6, 28, 4, 214], ⟨areaIndex (3, 4, 6), true, ((mkRat (206489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [211, 6, 28, 8, 214], ⟨areaIndex (3, 6, 9), true, ((mkRat (171939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 21, 4, 216], ⟨areaIndex (1, 3, 4), true, ((mkRat (21231) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 13, 219, 5, 96], ⟨areaIndex (0, 2, 5), true, ((mkRat (162551) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [220, 13, 23, 218, 17, 8, 91], ⟨areaIndex (1, 3, 5), true, ((mkRat (182149) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [227, 228, 4, 17, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (138397) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [207, 228, 10, 23, 205, 230, 43], ⟨areaIndex (2, 5, 8), true, ((mkRat (328119) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 206, 210, 13, 207, 43], ⟨areaIndex (5, 8, 9), true, ((mkRat (71703) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 35, 221, 206, 204, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (256467) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [221, 4, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (308781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [207, 4, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (22403) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 232], ⟨areaIndex (0, 8, 9), true, ((mkRat (164703) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 233, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (442467) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [33, 209, 232], ⟨areaIndex (4, 5, 8), true, ((mkRat (174347) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [37, 229, 5, 223, 67, 21, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (112319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [212, 22, 11, 223, 4, 227, 225], ⟨areaIndex (3, 4, 5), true, ((mkRat (288747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [212, 22, 11, 223, 8, 224, 226], ⟨areaIndex (3, 5, 9), true, ((mkRat (122203) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [214, 28, 11, 6, 37, 215], ⟨areaIndex (0, 1, 6), false, ((mkRat (717123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [214, 28, 11, 6, 0, 229], ⟨areaIndex (1, 3, 6), true, ((mkRat (20121) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [93, 241, 13, 5, 93], ⟨areaIndex (0, 3, 5), false, ((mkRat (503661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 1, false⟩, [47, 238, 12, 102, 38, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (113941) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [47, 33, 236, 67, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (201819) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [47, 33, 236, 67, 234, 221, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (31633) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [49, 33, 233, 27, 0, 1, 222], ⟨areaIndex (0, 1, 9), true, ((mkRat (227483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [49, 33, 233, 27, 23, 230, 231], ⟨areaIndex (2, 5, 9), true, ((mkRat (45329) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 18, 243], ⟨areaIndex (1, 2, 3), true, ((mkRat (43371) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 247, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (54883) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [235, 1, 10, 0, 43], ⟨areaIndex (0, 1, 8), true, ((mkRat (527871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 248, 0, 13, 93], ⟨areaIndex (0, 1, 5), true, ((mkRat (152199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [27, 0, 227, 8, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (213733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [240, 6, 28, 4, 244], ⟨areaIndex (3, 4, 6), true, ((mkRat (104031) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [241, 6, 28, 8, 244], ⟨areaIndex (3, 6, 9), true, ((mkRat (86637) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 21, 4, 246], ⟨areaIndex (1, 3, 4), true, ((mkRat (214519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 13, 249, 5, 96], ⟨areaIndex (0, 2, 5), true, ((mkRat (81581) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [250, 13, 23, 248, 17, 8, 91], ⟨areaIndex (1, 3, 5), true, ((mkRat (182333) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [257, 258, 4, 17, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (138887) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [237, 258, 10, 23, 235, 260, 43], ⟨areaIndex (2, 5, 8), true, ((mkRat (330911) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 236, 240, 13, 237, 43], ⟨areaIndex (5, 8, 9), true, ((mkRat (146177) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 35, 251, 236, 234, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (26101) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [251, 4, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (314377) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [237, 4, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (454481) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 262], ⟨areaIndex (0, 8, 9), true, ((mkRat (332177) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 263, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (44701) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [33, 239, 262], ⟨areaIndex (4, 5, 8), true, ((mkRat (43937) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [242, 22, 11, 253, 4, 257, 255], ⟨areaIndex (3, 4, 5), true, ((mkRat (1453) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [242, 22, 11, 253, 8, 254, 256], ⟨areaIndex (3, 5, 9), true, ((mkRat (246051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [244, 28, 11, 6, 37, 245], ⟨areaIndex (0, 1, 6), false, ((mkRat (35743) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [244, 28, 11, 6, 0, 259], ⟨areaIndex (1, 3, 6), true, ((mkRat (161813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [93, 270, 13, 5, 93], ⟨areaIndex (0, 3, 5), false, ((mkRat (7844) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 1, false⟩, [47, 268, 12, 102, 38, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (113193) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [47, 33, 266, 67, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (400867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [47, 33, 266, 67, 264, 251, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (128543) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [49, 33, 263, 27, 0, 1, 252], ⟨areaIndex (0, 1, 9), true, ((mkRat (28449) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [49, 33, 263, 27, 23, 260, 261], ⟨areaIndex (2, 5, 9), true, ((mkRat (91021) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 18, 272], ⟨areaIndex (1, 2, 3), true, ((mkRat (347813) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 276, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (221543) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [265, 1, 10, 0, 43], ⟨areaIndex (0, 1, 8), true, ((mkRat (528473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 277, 0, 13, 93], ⟨areaIndex (0, 1, 5), true, ((mkRat (30447) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [27, 0, 257, 8, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (2691) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [269, 6, 28, 4, 273], ⟨areaIndex (3, 4, 6), true, ((mkRat (209087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [270, 6, 28, 8, 273], ⟨areaIndex (3, 6, 9), true, ((mkRat (174147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 21, 4, 275], ⟨areaIndex (1, 3, 4), true, ((mkRat (108001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 13, 278, 5, 96], ⟨areaIndex (0, 2, 5), true, ((mkRat (81797) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [279, 13, 23, 277, 17, 8, 91], ⟨areaIndex (1, 3, 5), true, ((mkRat (182457) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [286, 287, 4, 17, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (69611) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [267, 287, 10, 23, 265, 289, 43], ⟨areaIndex (2, 5, 8), true, ((mkRat (332907) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 266, 269, 13, 267, 43], ⟨areaIndex (5, 8, 9), true, ((mkRat (148031) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 35, 280, 266, 264, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (132101) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [280, 4, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (318399) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [267, 4, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (28689) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 291], ⟨areaIndex (0, 8, 9), true, ((mkRat (334031) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 292, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (225101) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [271, 22, 11, 282, 4, 286, 284], ⟨areaIndex (3, 4, 5), true, ((mkRat (72953) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [271, 22, 11, 282, 8, 283, 285], ⟨areaIndex (3, 5, 9), true, ((mkRat (30891) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [273, 28, 11, 6, 37, 274], ⟨areaIndex (0, 1, 6), false, ((mkRat (178343) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [273, 28, 11, 6, 0, 288], ⟨areaIndex (1, 3, 6), true, ((mkRat (81183) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [93, 298, 13, 5, 93], ⟨areaIndex (0, 3, 5), false, ((mkRat (500939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [47, 33, 295, 67, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (399013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [47, 33, 295, 67, 293, 280, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (129971) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [49, 33, 292, 27, 0, 1, 281], ⟨areaIndex (0, 1, 9), true, ((mkRat (22767) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [49, 33, 292, 27, 23, 289, 290], ⟨areaIndex (2, 5, 9), true, ((mkRat (182549) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 18, 300], ⟨areaIndex (1, 2, 3), true, ((mkRat (174183) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 303, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (222971) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [294, 1, 10, 0, 43], ⟨areaIndex (0, 1, 8), true, ((mkRat (528899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 304, 0, 13, 93], ⟨areaIndex (0, 1, 5), true, ((mkRat (152261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [27, 0, 286, 8, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (108159) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [297, 6, 28, 4, 301], ⟨areaIndex (3, 4, 6), true, ((mkRat (209761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [298, 6, 28, 8, 301], ⟨areaIndex (3, 6, 9), true, ((mkRat (174721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 21, 4, 302], ⟨areaIndex (1, 3, 4), true, ((mkRat (108503) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 13, 305, 5, 96], ⟨areaIndex (0, 2, 5), true, ((mkRat (32779) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [306, 13, 23, 304, 17, 8, 91], ⟨areaIndex (1, 3, 5), true, ((mkRat (9127) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [313, 314, 4, 17, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (34863) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [296, 314, 10, 23, 294, 316, 43], ⟨areaIndex (2, 5, 8), true, ((mkRat (66863) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 295, 297, 13, 296, 43], ⟨areaIndex (5, 8, 9), true, ((mkRat (149283) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [313, 11, 4, 22, 1, 28, 37], ⟨areaIndex (4, 5, 6), true, ((mkRat (106769) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [296, 11, 10, 28, 294, 319, 43], ⟨areaIndex (5, 6, 8), true, ((mkRat (19597) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 35, 307, 295, 293, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (53287) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [307, 4, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (64251) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 318], ⟨areaIndex (0, 8, 9), true, ((mkRat (335283) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 321, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (90487) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [37, 315, 5, 309, 67, 21, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (2809) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [299, 22, 11, 309, 4, 313, 311], ⟨areaIndex (3, 4, 5), true, ((mkRat (146307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [299, 22, 11, 309, 8, 310, 312], ⟨areaIndex (3, 5, 9), true, ((mkRat (1549) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [93, 327, 13, 5, 93], ⟨areaIndex (0, 3, 5), false, ((mkRat (500227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [47, 33, 323, 67, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (397761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [47, 33, 323, 67, 322, 307, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (261953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [49, 33, 321, 27, 0, 1, 308], ⟨areaIndex (0, 1, 9), true, ((mkRat (9109) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [49, 33, 321, 27, 23, 316, 317], ⟨areaIndex (2, 5, 9), true, ((mkRat (91451) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [49, 33, 321, 27, 28, 319, 320], ⟨areaIndex (5, 6, 9), true, ((mkRat (106411) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [13, 11, 333], ⟨areaIndex (0, 6, 9), true, ((mkRat (292411) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 330, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (447953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 331, 0, 13, 93], ⟨areaIndex (0, 1, 5), true, ((mkRat (152279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [326, 6, 28, 4, 328], ⟨areaIndex (3, 4, 6), true, ((mkRat (210209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 21, 4, 329], ⟨areaIndex (1, 3, 4), true, ((mkRat (217689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 13, 332, 5, 96], ⟨areaIndex (0, 2, 5), true, ((mkRat (32821) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [338, 339, 4, 17, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (13961) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 323, 326, 13, 324, 43], ⟨areaIndex (5, 8, 9), true, ((mkRat (37533) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [338, 11, 4, 22, 1, 28, 37], ⟨areaIndex (4, 5, 6), true, ((mkRat (106833) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 35, 335, 323, 322, 33, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (267991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [22, 336, 11], ⟨areaIndex (0, 1, 6), true, ((mkRat (338279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [340, 339, 102], ⟨areaIndex (0, 2, 4), true, ((mkRat (92483) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [332, 339, 13], ⟨areaIndex (0, 2, 9), true, ((mkRat (440007) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [337, 43, 6], ⟨areaIndex (0, 4, 6), false, ((mkRat (344071) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [335, 4, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (161633) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [342, 102, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (358533) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 341], ⟨areaIndex (0, 8, 9), true, ((mkRat (84033) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 343, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (453991) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [33, 325, 341], ⟨areaIndex (4, 5, 8), true, ((mkRat (88873) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [43, 337, 349, 6, 348, 335], ⟨areaIndex (3, 6, 7), true, ((mkRat (110569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [328, 28, 11, 6, 10, 351, 352], ⟨areaIndex (4, 6, 8), true, ((mkRat (218369) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [47, 352, 12, 102, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (23597) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [47, 33, 350, 67, 348, 335, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (263361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [48, 32, 356, 27, 348, 46], ⟨areaIndex (0, 7, 9), false, ((mkRat (670563) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 345 (0, 2, 4) true, [((mkRat (-92483) 200000), []), (1, [1])]⟩,
    ⟨.endpoint 9 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 10 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 30 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 335 (3, 4, 7) false, [((mkRat (-1447953) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 351 (3, 4, 8) false, [((mkRat (-1453991) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 20 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 336 (0, 1, 5) false, [((mkRat (-152279) 1000000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 352 (4, 5, 8) true, [((mkRat (-88873) 250000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 353 (3, 6, 7) false, [((mkRat (-110569) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 354 (4, 6, 8) true, [((mkRat (-218369) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 344 (0, 1, 6) false, [((mkRat (-338279) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 356 (3, 7, 9) true, [((mkRat (-263361) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 346 (0, 2, 9) true, [((mkRat (-440007) 1000000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 32 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 343 (3, 8, 9) true, [((mkRat (-267991) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 5 (0, 3, 5) true, [((mkRat (-279) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 6 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 102 (0, 4, 5) false, [((mkRat (-1587) 10000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 355 (0, 4, 5) false, [((mkRat (23597) 62500), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 13 (0, 5, 9) true, [((mkRat (-93) 1000), []), (1, [4, 13]), (-1, [5, 12])]⟩,
    ⟨.endpoint 8 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 349 (0, 4, 6) false, [((mkRat (-358533) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 347 (0, 4, 6) false, [((mkRat (344071) 500000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 334 (0, 6, 9) true, [((mkRat (-292411) 1000000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 350 (0, 8, 9) true, [((mkRat (-84033) 250000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 9, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (5797) 10000)), ⟨.record 30, (mkRat (93) 1000)⟩, ⟨.record 35, (mkRat (93) 1000)⟩, ⟨.record 350, (mkRat (84033) 250000)⟩, ⟨.record 348, (mkRat (161633) 500000)⟩, ⟨.record 53, (mkRat (529769) 1000000)⟩, ⟨.record 8, (mkRat (347) 500)⟩, ⟨.record 357, (mkRat (670563) 1000000)⟩⟩, false, ⟨.record 93, (mkRat (841067) 1000000)⟩⟩, [((mkRat (-841067) 1000000), [2, 8]), ((mkRat (5753389) 4000000), [2, 12]), ((mkRat (5753389) 4000000), [8, 13]), ((mkRat (841067) 1000000), [9]), ((mkRat (-5753389) 4000000), [9, 12]), ((mkRat (-5753389) 4000000), [13])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 25 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 31 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 23 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 35 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 21 (1, 4, 9) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩],
    [⟨0, 1, true, ((mkRat (92483) 200000))⟩,
    ⟨1, 8, true, ((mkRat (91407) 125000))⟩,
    ⟨2, 3, false, ((mkRat (311853) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (75011) 100000))⟩,
    ⟨3, 8, true, ((mkRat (795817) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (465163) 1000000))⟩,
    ⟨4, 2, false, ((mkRat (97069) 250000))⟩,
    ⟨4, 9, true, ((mkRat (146721) 250000))⟩,
    ⟨5, 11, true, ((mkRat (711387) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (994749) 1000000))⟩,
    ⟨7, 4, true, ((mkRat (76541) 500000))⟩,
    ⟨8, 4, false, ((mkRat (30741) 50000))⟩,
    ⟨8, 5, false, ((mkRat (749471) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (68691) 125000))⟩,
    ⟨10, 6, false, ((mkRat (886837) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (17863) 40000))⟩,
    ⟨12, 6, true, ((mkRat (10627) 31250))⟩,
    ⟨13, 12, false, ((mkRat (666277) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (264629) 500000))⟩,
    ⟨15, 1, true, ((mkRat (498787) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (27151) 31250))⟩,
    ⟨17, 12, false, ((mkRat (80981) 125000))⟩,
    ⟨18, 5, true, ((mkRat (73309) 250000))⟩,
    ⟨19, 7, true, ((mkRat (997) 8000))⟩,
    ⟨20, 4, true, ((mkRat (18597) 100000))⟩,
    ⟨21, 4, false, ((mkRat (137231) 250000))⟩,
    ⟨22, 4, true, ((mkRat (26601) 125000))⟩,
    ⟨23, 13, true, ((mkRat (90393) 125000))⟩,
    ⟨24, 6, true, ((mkRat (370123) 1000000))⟩,
    ⟨25, 6, false, ((mkRat (51713) 62500))⟩,
    ⟨26, 6, true, ((mkRat (381507) 1000000))⟩,
    ⟨27, 12, false, ((mkRat (151223) 250000))⟩,
    ⟨28, 1, false, ((mkRat (994749) 1000000))⟩,
    ⟨29, 12, false, ((mkRat (292373) 500000))⟩,
    ⟨30, 2, true, ((mkRat (9349) 100000))⟩,
    ⟨2, 3, false, ((mkRat (264489) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (380079) 500000))⟩,
    ⟨31, 3, true, ((mkRat (9349) 100000))⟩,
    ⟨32, 1, false, ((mkRat (972219) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (844381) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (5513) 6250))⟩,
    ⟨4, 2, false, ((mkRat (388009) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (587641) 1000000))⟩,
    ⟨5, 11, true, ((mkRat (712221) 1000000))⟩,
    ⟨33, 9, false, ((mkRat (220517) 250000))⟩,
    ⟨6, 0, false, ((mkRat (972659) 1000000))⟩,
    ⟨34, 4, false, ((mkRat (122397) 250000))⟩,
    ⟨9, 5, false, ((mkRat (274603) 500000))⟩,
    ⟨11, 7, false, ((mkRat (446179) 1000000))⟩,
    ⟨35, 11, true, ((mkRat (742819) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (327249) 1000000))⟩,
    ⟨15, 1, true, ((mkRat (101287) 200000))⟩,
    ⟨36, 0, false, ((mkRat (469127) 500000))⟩,
    ⟨16, 13, false, ((mkRat (433499) 500000))⟩,
    ⟨18, 5, true, ((mkRat (59779) 200000))⟩,
    ⟨19, 7, true, ((mkRat (128667) 1000000))⟩,
    ⟨22, 4, true, ((mkRat (55021) 250000))⟩,
    ⟨23, 13, true, ((mkRat (362297) 500000))⟩,
    ⟨25, 6, false, ((mkRat (100769) 125000))⟩,
    ⟨26, 6, true, ((mkRat (385833) 1000000))⟩,
    ⟨27, 12, false, ((mkRat (72129) 125000))⟩,
    ⟨28, 1, false, ((mkRat (469127) 500000))⟩,
    ⟨30, 2, true, ((mkRat (1239) 12500))⟩,
    ⟨2, 3, false, ((mkRat (126599) 500000))⟩,
    ⟨2, 10, true, ((mkRat (381723) 500000))⟩,
    ⟨31, 3, true, ((mkRat (1239) 12500))⟩,
    ⟨32, 1, false, ((mkRat (933979) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (3427) 4000))⟩,
    ⟨3, 10, false, ((mkRat (881219) 1000000))⟩,
    ⟨4, 2, false, ((mkRat (384829) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (596359) 1000000))⟩,
    ⟨33, 9, false, ((mkRat (88109) 100000))⟩,
    ⟨34, 4, false, ((mkRat (242913) 500000))⟩,
    ⟨9, 5, false, ((mkRat (109093) 200000))⟩,
    ⟨11, 7, false, ((mkRat (441583) 1000000))⟩,
    ⟨35, 11, true, ((mkRat (378619) 500000))⟩,
    ⟨14, 12, true, ((mkRat (167677) 500000))⟩,
    ⟨15, 1, true, ((mkRat (253753) 500000))⟩,
    ⟨36, 0, false, ((mkRat (18563) 20000))⟩,
    ⟨16, 13, false, ((mkRat (865587) 1000000))⟩,
    ⟨18, 5, true, ((mkRat (150407) 500000))⟩,
    ⟨19, 7, true, ((mkRat (131243) 1000000))⟩,
    ⟨22, 4, true, ((mkRat (44797) 200000))⟩,
    ⟨23, 13, true, ((mkRat (18181) 25000))⟩,
    ⟨25, 6, false, ((mkRat (15999) 20000))⟩,
    ⟨26, 6, true, ((mkRat (77733) 200000))⟩,
    ⟨27, 12, false, ((mkRat (70427) 125000))⟩,
    ⟨28, 1, false, ((mkRat (18563) 20000))⟩],
    [((mkRat (347) 500), (mkRat (18563) 20000)), ((mkRat (253753) 500000), (mkRat (18563) 20000)), ((mkRat (1239) 12500), (mkRat (384829) 1000000)), ((mkRat (1239) 12500), (mkRat (126599) 500000)), ((mkRat (44797) 200000), (mkRat (242913) 500000)), ((mkRat (150407) 500000), (mkRat (109093) 200000)), ((mkRat (77733) 200000), (mkRat (15999) 20000)), ((mkRat (131243) 1000000), (mkRat (441583) 1000000)), ((mkRat (3427) 4000), 1), ((mkRat (596359) 1000000), (mkRat (88109) 100000)), ((mkRat (381723) 500000), (mkRat (881219) 1000000)), ((mkRat (378619) 500000), 1), ((mkRat (167677) 500000), (mkRat (70427) 125000)), ((mkRat (18181) 25000), (mkRat (865587) 1000000))]⟩⟩

def bittt_node_rmpppmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-63802648017) 125000000000)),
    .box (0, 4, 6) false ((mkRat (-138428533783) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-58094551387) 500000000000)),
    .box (0, 6, 9) true ((mkRat (-1058056471) 31250000000)),
    .box (0, 7, 9) true ((mkRat (-395758333) 3125000000)),
    .box (0, 8, 9) true ((mkRat (102594137) 12500000000)),
    .box (1, 2, 9) true ((mkRat (-623920993) 5000000000)),
    .box (1, 3, 9) true ((mkRat (9352564683) 500000000000)),
    .box (1, 5, 7) true ((mkRat (-4988801549) 62500000000)),
    .box (1, 5, 8) true ((mkRat (-398633797) 3125000000)),
    .box (1, 5, 9) true ((mkRat (-3072764383) 100000000000)),
    .box (1, 6, 7) true ((mkRat (-345375867) 2500000000)),
    .box (1, 6, 8) true ((mkRat (-54321286563) 250000000000)),
    .box (1, 6, 9) true ((mkRat (-1227117609) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-14748318467) 125000000000)),
    .box (2, 5, 8) false ((mkRat (-18681451) 200000000)),
    .box (2, 5, 9) false ((mkRat (1953408187) 25000000000)),
    .box (2, 7, 9) true ((mkRat (-77854745853) 500000000000)),
    .box (2, 8, 9) true ((mkRat (-162774757) 1250000000)),
    .box (3, 4, 5) true ((mkRat (-763822369) 12500000000)),
    .box (3, 5, 8) false ((mkRat (-76741968411) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-2630155401) 100000000000)),
    .box (3, 6, 8) false ((mkRat (-25322756699) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-45109327443) 250000000000)),
    .box (4, 5, 9) true ((mkRat (1305441791) 50000000000)),
    .box (4, 6, 7) true ((mkRat (-3635692911) 31250000000)),
    .box (5, 7, 9) true ((mkRat (-2198657) 2000000000)),
    .box (5, 8, 9) true ((mkRat (5622274631) 100000000000)),
    .box (6, 7, 9) true ((mkRat (-3302193999) 62500000000)),
    .box (6, 8, 9) true ((mkRat (-189497739) 20000000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 4, 8), [5, 9], 6, ((0, 6, 8), true)⟩ false ((mkRat (5038509809) 6250000000)),
    .capacity ⟨(0, 7, 9), [5], 6, ((0, 6, 7), true)⟩ true ((mkRat (332797811957) 500000000000)),
    .capacity ⟨(1, 4, 5), [], 6, ((4, 5, 6), true)⟩ false ((mkRat (62054166207) 250000000000)),
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (3292310793) 12500000000)),
    .capacity ⟨(4, 5, 7), [9], 6, ((5, 6, 7), true)⟩ true ((mkRat (61503498653) 100000000000)),
    .capacity ⟨(4, 5, 8), [9], 6, ((5, 6, 8), true)⟩ true ((mkRat (273416335707) 500000000000)),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((5, 6, 9), true)],
    ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (15544559) 100000000))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (58183919) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (38166227471) 250000000000))),
    (.floor (0, 2, 8) true, ((mkRat (96075707107) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (451281033429) 500000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (418119373449) 1000000000000))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 8) true, ((mkRat (5499604321) 10000000000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (344584969) 400000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (18563) 20000))),
    (.cap (0, 1, 8) false .box, ((mkRat (16358068297) 20000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (18563) 20000))),
    (.cap (0, 2, 8) true .box, ((mkRat (18563) 20000))),
    (.cap (0, 2, 9) true .box, ((mkRat (16067891481) 20000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (154714879) 156250000))),
    (.cap (0, 3, 5) true .box, ((mkRat (1308159017) 2500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (5777045203) 6250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (5038509809) 6250000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (326205666287) 500000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (22606669191) 25000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (447789943) 500000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (78197) 100000))),
    (.cap (1, 3, 8) true .box, ((mkRat (2594436121) 3125000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (377745342619) 1000000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (782099) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (880576417) 1250000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (8807216839) 12500000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [19, 6, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (40111) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [41, 27, 17], ⟨areaIndex (0, 1, 9), false, ((mkRat (27869) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [41, 27, 4], ⟨areaIndex (0, 8, 9), false, ((mkRat (61521) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [48, 38, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (217081) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [3, 16, 4, 15, 60], ⟨areaIndex (0, 1, 5), true, ((mkRat (35023) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [18, 62, 19, 0, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (26327) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 9⟩), [22, 1, 25, 0, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (8207) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [64, 9, 63, 8, 40], ⟨areaIndex (3, 4, 5), true, ((mkRat (88673) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 64, 12, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (7209) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [35, 0, 63, 10, 46], ⟨areaIndex (1, 3, 6), true, ((mkRat (7337) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 9⟩), [66, 9, 63, 12, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (152601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [65, 10, 35, 8, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (47983) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [68, 10, 35, 12, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (75233) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 25, 8, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (42651) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [34, 13, 37, 8, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (210771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [34, 14, 38, 8, 61], ⟨areaIndex (3, 4, 8), true, ((mkRat (42749) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [73, 3, 24, 11, 48], ⟨areaIndex (1, 3, 8), true, ((mkRat (68529) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 9⟩), [24, 17, 27, 14, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (22127) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 4, 25, 12, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (12407) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [76, 17, 27, 12, 59], ⟨areaIndex (3, 8, 9), true, ((mkRat (33619) 125000))⟩⟩,
    ⟨.relation (.six 0 1 3 4 8 9), [75, 0, 77, 1, 34, 3, 57], ⟨areaIndex (0, 1, 9), true, ((mkRat (118039) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 9), [71, 17, 34, 3, 25, 11, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (202099) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [18, 16, 28, 78, 19, 12, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (194617) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [9, 20, 35, 58, 10, 19, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (22041) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 8 9), [15, 79, 17, 80, 16, 74, 40], ⟨areaIndex (5, 8, 9), true, ((mkRat (28271) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [34, 62, 72, 80, 12, 23, 45], ⟨areaIndex (1, 5, 9), true, ((mkRat (7691) 62500))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [8, 27, 34, 3, 12, 24, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (51317) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [71, 6, 8, 19, 1, 28, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (38367) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [34, 6, 84, 28, 12, 85, 45], ⟨areaIndex (2, 5, 9), true, ((mkRat (194199) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 34, 27, 8, 17, 71, 57], ⟨areaIndex (0, 1, 9), true, ((mkRat (295181) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 34, 27, 8, 17, 71, 59], ⟨areaIndex (3, 4, 8), true, ((mkRat (466419) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [18, 75, 31, 25, 21, 34, 53], ⟨areaIndex (2, 4, 9), true, ((mkRat (109203) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [67, 10, 40], ⟨areaIndex (0, 1, 6), false, ((mkRat (68841) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [27, 41, 87], ⟨areaIndex (0, 8, 9), false, ((mkRat (429723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [86, 6, 16], ⟨areaIndex (0, 2, 9), true, ((mkRat (439863) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [88, 8, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (562819) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 10, 81], ⟨areaIndex (0, 3, 5), true, ((mkRat (59241) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 82], ⟨areaIndex (0, 8, 9), true, ((mkRat (74771) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [77, 79, 27], ⟨areaIndex (1, 3, 8), true, ((mkRat (564051) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 8, 9)), [27, 83, 82], ⟨areaIndex (1, 5, 8), true, ((mkRat (16457) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [57, 34, 75], ⟨areaIndex (3, 8, 9), false, ((mkRat (500943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [40, 80, 94, 62, 84, 25, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (1273) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [90, 26, 81, 62, 8, 71, 69], ⟨areaIndex (3, 4, 5), true, ((mkRat (291347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [90, 26, 81, 62, 12, 79, 70], ⟨areaIndex (3, 5, 9), true, ((mkRat (232159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 1, false⟩, [41, 97, 15, 62, 41], ⟨areaIndex (0, 1, 5), false, ((mkRat (98941) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 1, false⟩, [41, 27, 95, 87, 41], ⟨areaIndex (0, 1, 9), false, ((mkRat (21291) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 2, true⟩, [41, 27, 95, 87, 39, 43], ⟨areaIndex (0, 2, 9), false, ((mkRat (798229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [41, 27, 95, 87, 40, 47], ⟨areaIndex (0, 3, 9), false, ((mkRat (164247) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [41, 27, 95, 87, 1, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (385699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [41, 27, 95, 87, 0, 53], ⟨areaIndex (1, 3, 9), false, ((mkRat (8833) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [41, 27, 95, 87, 7, 21], ⟨areaIndex (2, 8, 9), true, ((mkRat (122401) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [41, 27, 95, 87, 93, 96], ⟨areaIndex (3, 8, 9), true, ((mkRat (67563) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 4, 8, true⟩, [41, 27, 95, 87, 14, 24], ⟨areaIndex (4, 8, 9), true, ((mkRat (56459) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 5, 0, 3, true⟩, [104, 86, 16, 6, 5, 105], ⟨areaIndex (0, 3, 5), false, ((mkRat (128731) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [111, 35, 81, 10, 40, 102], ⟨areaIndex (0, 1, 6), false, ((mkRat (166091) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [111, 35, 81, 10, 0, 80], ⟨areaIndex (1, 3, 6), true, ((mkRat (40123) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [105, 101, 16, 94, 1, 71, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (53309) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 8, 9, false⟩, [105, 101, 16, 94, 95, 109], ⟨areaIndex (5, 8, 9), true, ((mkRat (115153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 1, true⟩, [91, 115, 16, 15, 3, 87], ⟨areaIndex (0, 1, 5), true, ((mkRat (214077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 2, false⟩, [91, 115, 16, 15, 7, 92], ⟨areaIndex (0, 2, 5), true, ((mkRat (44591) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 4, true⟩, [91, 115, 16, 15, 14, 84], ⟨areaIndex (0, 4, 5), true, ((mkRat (51431) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 1, 3, false⟩, [91, 115, 16, 15, 40, 96, 79], ⟨areaIndex (1, 3, 5), false, ((mkRat (90151) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 8, true⟩, [91, 115, 16, 15, 47, 98], ⟨areaIndex (3, 5, 8), false, ((mkRat (316329) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [54, 35, 32, 29, 117, 94], ⟨areaIndex (0, 5, 6), true, ((mkRat (116837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 2, true⟩, [55, 110, 108, 89, 42, 43], ⟨areaIndex (0, 2, 9), false, ((mkRat (397073) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [45, 100, 118], ⟨areaIndex (0, 3, 5), false, ((mkRat (98621) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [35, 10, 121], ⟨areaIndex (0, 3, 5), true, ((mkRat (302837) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [15, 16, 115], ⟨areaIndex (0, 8, 9), true, ((mkRat (301153) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [29, 20, 113], ⟨areaIndex (1, 2, 3), true, ((mkRat (86623) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [109, 79, 27], ⟨areaIndex (1, 3, 8), true, ((mkRat (565351) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 109, 110], ⟨areaIndex (3, 4, 8), true, ((mkRat (47617) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [100, 10, 35, 8, 123], ⟨areaIndex (3, 4, 6), true, ((mkRat (56293) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [34, 124, 100, 12, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (58161) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [130, 10, 35, 12, 123], ⟨areaIndex (3, 6, 9), true, ((mkRat (34953) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [30, 127, 36, 126, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (21689) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 25, 8, 106], ⟨areaIndex (1, 3, 4), true, ((mkRat (4801) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 3⟩), [28, 116, 19, 124, 119], ⟨areaIndex (0, 2, 5), true, ((mkRat (243733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [32, 124, 35, 134, 54], ⟨areaIndex (0, 5, 6), true, ((mkRat (33641) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 87, 25, 12, 106], ⟨areaIndex (1, 3, 9), true, ((mkRat (238511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 87, 25, 12, 107], ⟨areaIndex (0, 4, 9), true, ((mkRat (260369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [136, 125, 27, 12, 103], ⟨areaIndex (3, 8, 9), true, ((mkRat (320253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [25, 125, 27, 137, 103], ⟨areaIndex (4, 8, 9), true, ((mkRat (122637) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [126, 16, 28, 87, 19, 12, 122], ⟨areaIndex (1, 3, 5), true, ((mkRat (14097) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 5 8 9), [15, 136, 125, 140, 16, 127, 40], ⟨areaIndex (5, 8, 9), true, ((mkRat (15373) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [34, 116, 137, 140, 12, 114, 45], ⟨areaIndex (1, 5, 9), true, ((mkRat (154143) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [133, 134, 8, 19, 1, 28, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (181429) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [128, 134, 14, 28, 93, 143, 45], ⟨areaIndex (2, 5, 8), true, ((mkRat (415881) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 34, 27, 8, 125, 133, 57], ⟨areaIndex (0, 1, 9), true, ((mkRat (313339) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 34, 27, 8, 125, 133, 103], ⟨areaIndex (3, 4, 8), true, ((mkRat (518463) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 5 8), [28, 139, 144, 34, 132, 99, 120], ⟨areaIndex (2, 4, 9), true, ((mkRat (137037) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [19, 134, 116], ⟨areaIndex (0, 1, 2), true, ((mkRat (55081) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [140, 124, 116], ⟨areaIndex (0, 1, 3), true, ((mkRat (371233) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [27, 145, 125], ⟨areaIndex (0, 1, 8), true, ((mkRat (176873) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [27, 41, 145], ⟨areaIndex (0, 8, 9), false, ((mkRat (82313) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [146, 8, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (614863) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 10, 135], ⟨areaIndex (0, 3, 5), true, ((mkRat (80141) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 141], ⟨areaIndex (0, 8, 9), true, ((mkRat (33973) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [138, 136, 27], ⟨areaIndex (1, 3, 8), true, ((mkRat (162941) 250000))⟩⟩,
    ⟨.relation (.affine (1, 5, 8, 9)), [27, 142, 141], ⟨areaIndex (1, 5, 8), true, ((mkRat (400873) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [55, 147, 139], ⟨areaIndex (2, 8, 9), false, ((mkRat (20897) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 138, 139], ⟨areaIndex (3, 4, 8), true, ((mkRat (53589) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [57, 34, 139], ⟨areaIndex (3, 8, 9), false, ((mkRat (488941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [40, 140, 153, 116, 137, 25, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (16709) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [112, 26, 135, 116, 8, 133, 129], ⟨areaIndex (3, 4, 5), true, ((mkRat (5047) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [112, 26, 135, 116, 12, 136, 131], ⟨areaIndex (3, 5, 9), true, ((mkRat (6509) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 1, false⟩, [41, 27, 154, 145, 41], ⟨areaIndex (0, 1, 9), false, ((mkRat (192587) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [41, 27, 154, 145, 40, 47], ⟨areaIndex (0, 3, 9), false, ((mkRat (16423) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [41, 27, 154, 145, 1, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (68203) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 2, true⟩, [41, 27, 154, 145, 148, 51], ⟨areaIndex (1, 2, 9), false, ((mkRat (89781) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [41, 27, 154, 145, 149, 53], ⟨areaIndex (1, 3, 9), false, ((mkRat (38319) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 8, false⟩, [41, 27, 154, 145, 41], ⟨areaIndex (1, 8, 9), false, ((mkRat (32967) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [41, 27, 154, 145, 152, 155], ⟨areaIndex (3, 8, 9), true, ((mkRat (170317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [45, 161, 118, 153, 45], ⟨areaIndex (0, 3, 5), false, ((mkRat (115361) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [170, 35, 135, 10, 149, 140], ⟨areaIndex (1, 3, 6), true, ((mkRat (39019) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [164, 162, 16, 153, 1, 133, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (54827) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 4, 8, false⟩, [48, 139, 154, 137, 48], ⟨areaIndex (4, 8, 9), false, ((mkRat (206063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 1, true⟩, [151, 141, 16, 15, 150, 145], ⟨areaIndex (0, 1, 5), true, ((mkRat (230673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 1, 3, false⟩, [151, 141, 16, 15, 40, 155, 136], ⟨areaIndex (1, 3, 5), false, ((mkRat (76879) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 1, 8, false⟩, [151, 141, 16, 15, 41, 168], ⟨areaIndex (1, 5, 8), false, ((mkRat (485513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 1, 9, false⟩, [151, 141, 16, 15, 163, 27], ⟨areaIndex (1, 5, 9), false, ((mkRat (190087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 2, 8, true⟩, [151, 141, 16, 15, 43, 157], ⟨areaIndex (2, 5, 8), false, ((mkRat (626739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [151, 141, 16, 15, 45, 158, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (200287) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 8, true⟩, [151, 141, 16, 15, 47, 159], ⟨areaIndex (3, 5, 8), false, ((mkRat (308539) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 8, false⟩, [151, 141, 16, 15, 48, 173], ⟨areaIndex (4, 5, 8), false, ((mkRat (244197) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 5, true⟩, [54, 35, 32, 29, 134, 153], ⟨areaIndex (0, 5, 6), true, ((mkRat (8683) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [57, 139, 169, 34, 140, 172, 156], ⟨areaIndex (1, 5, 9), true, ((mkRat (84133) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [140, 153, 174], ⟨areaIndex (0, 1, 3), true, ((mkRat (776789) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [27, 145, 154], ⟨areaIndex (0, 1, 8), true, ((mkRat (746069) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [35, 10, 182], ⟨areaIndex (0, 3, 5), true, ((mkRat (5077) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [139, 137, 154], ⟨areaIndex (0, 4, 8), true, ((mkRat (45171) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [29, 20, 171], ⟨areaIndex (1, 2, 3), true, ((mkRat (76219) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [169, 136, 27], ⟨areaIndex (1, 3, 8), true, ((mkRat (134429) 200000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 9), [27, 183, 141], ⟨areaIndex (1, 5, 8), true, ((mkRat (103749) 250000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 9), [176, 27, 183], ⟨areaIndex (5, 8, 9), false, ((mkRat (224247) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 169, 139], ⟨areaIndex (3, 4, 8), true, ((mkRat (556271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [185, 16, 145, 15, 151], ⟨areaIndex (0, 1, 5), true, ((mkRat (23939) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 5, 8⟩), [188, 190, 19, 189, 175], ⟨areaIndex (1, 2, 8), true, ((mkRat (717563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 5, 8⟩), [188, 190, 19, 189, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (24639) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 5, 8⟩), [51, 175, 19, 189, 190], ⟨areaIndex (1, 2, 3), false, ((mkRat (513007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 5, 9⟩), [136, 172, 195, 25, 177], ⟨areaIndex (1, 3, 4), true, ((mkRat (129067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 8⟩), [30, 194, 33, 188, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (3531) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [197, 186, 195, 8, 40], ⟨areaIndex (3, 4, 5), true, ((mkRat (65993) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 184, 197, 12, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (6347) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 9⟩), [200, 186, 195, 12, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (27311) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 8⟩), [198, 195, 28, 189, 196], ⟨areaIndex (3, 5, 8), true, ((mkRat (52477) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [30, 189, 36, 188, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (62631) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 8⟩), [203, 199, 28, 192, 180], ⟨areaIndex (2, 3, 4), true, ((mkRat (318487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 25, 8, 165], ⟨areaIndex (1, 3, 4), true, ((mkRat (16969) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 3⟩), [28, 193, 19, 186, 175], ⟨areaIndex (0, 2, 5), true, ((mkRat (315457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 8, 9⟩), [190, 16, 183, 15, 191], ⟨areaIndex (0, 1, 5), true, ((mkRat (241891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 8⟩), [28, 190, 202, 19, 178], ⟨areaIndex (1, 3, 5), true, ((mkRat (49407) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 9⟩), [28, 183, 201, 19, 175], ⟨areaIndex (2, 5, 9), true, ((mkRat (235257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 4, 9⟩), [209, 172, 160, 19, 177], ⟨areaIndex (2, 4, 5), true, ((mkRat (201109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 145, 25, 12, 165], ⟨areaIndex (1, 3, 9), true, ((mkRat (68679) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 145, 25, 12, 167], ⟨areaIndex (0, 4, 9), true, ((mkRat (191) 625))⟩⟩,
    ⟨.relation (.six 0 5 1 3 4 9), [205, 16, 34, 207, 25, 186, 167], ⟨areaIndex (0, 4, 5), true, ((mkRat (10173) 40000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 8 9), [189, 16, 27, 186, 211, 15, 159], ⟨areaIndex (0, 1, 5), true, ((mkRat (241903) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [34, 214, 212, 208, 12, 172, 45], ⟨areaIndex (1, 5, 9), true, ((mkRat (87909) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 4 5 8), [213, 27, 15, 25, 187, 215, 181], ⟨areaIndex (0, 1, 9), true, ((mkRat (81579) 250000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 4 5), [204, 215, 210, 211, 28, 25, 166], ⟨areaIndex (3, 4, 5), true, ((mkRat (191007) 500000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 4 5), [179, 166, 204, 215, 28, 25, 211], ⟨areaIndex (2, 4, 5), false, ((mkRat (225371) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 9), [211, 206, 12, 19, 216, 28, 40], ⟨areaIndex (2, 5, 9), true, ((mkRat (260997) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 4 9), [1, 219, 25, 206, 212, 19, 218], ⟨areaIndex (0, 1, 9), true, ((mkRat (181991) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 4 9), [1, 219, 25, 206, 212, 19, 163], ⟨areaIndex (2, 4, 5), true, ((mkRat (212971) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [34, 206, 212, 28, 12, 221, 45], ⟨areaIndex (2, 5, 9), true, ((mkRat (53001) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 5 9), [214, 34, 16, 205, 220, 217, 45], ⟨areaIndex (1, 5, 9), true, ((mkRat (94323) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 5 9), [177, 45, 214, 34, 16, 205, 220], ⟨areaIndex (3, 4, 5), false, ((mkRat (385933) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 2 5 9), [166, 224, 222, 205, 223, 204, 34], ⟨areaIndex (1, 2, 5), false, ((mkRat (70609) 1000000))⟩⟩]⟩, .interval 19 225⟩

def bittt_node_rmpppmmmpStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmmpStage0Facts0 : List SFact := (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmpppmmmpStage0SignData1 : List SignStep := (bittt_node_rmpppmmmpStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmpStage0Facts1 : List SFact := bittt_node_rmpppmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmpStage0Facts0
theorem bittt_node_rmpppmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts0 bittt_node_rmpppmmmpStage0SignData1 = some bittt_node_rmpppmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0SignData2 : List SignStep := (bittt_node_rmpppmmmpStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmpStage0Facts2 : List SFact := bittt_node_rmpppmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmpStage0Facts1
theorem bittt_node_rmpppmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts1 bittt_node_rmpppmmmpStage0SignData2 = some bittt_node_rmpppmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0SignData3 : List SignStep := (bittt_node_rmpppmmmpStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmpStage0Facts3 : List SFact := bittt_node_rmpppmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmpStage0Facts2
theorem bittt_node_rmpppmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts2 bittt_node_rmpppmmmpStage0SignData3 = some bittt_node_rmpppmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0SignData4 : List SignStep := (bittt_node_rmpppmmmpStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmpStage0Facts4 : List SFact := bittt_node_rmpppmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmpStage0Facts3
theorem bittt_node_rmpppmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts3 bittt_node_rmpppmmmpStage0SignData4 = some bittt_node_rmpppmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0SignData5 : List SignStep := (bittt_node_rmpppmmmpStage0.signs.drop 32).take 8
def bittt_node_rmpppmmmpStage0Facts5 : List SFact := bittt_node_rmpppmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmpStage0Facts4
theorem bittt_node_rmpppmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts4 bittt_node_rmpppmmmpStage0SignData5 = some bittt_node_rmpppmmmpStage0Facts5 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0SignData6 : List SignStep := (bittt_node_rmpppmmmpStage0.signs.drop 40).take 3
def bittt_node_rmpppmmmpStage0Facts6 : List SFact := bittt_node_rmpppmmmpStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmpStage0Facts5
theorem bittt_node_rmpppmmmpStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts5 bittt_node_rmpppmmmpStage0SignData6 = some bittt_node_rmpppmmmpStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts0 bittt_node_rmpppmmmpStage0.signs = some bittt_node_rmpppmmmpStage0Facts6 := by
  let chunks := bittt_node_rmpppmmmpStage0SignData1 ++ (bittt_node_rmpppmmmpStage0SignData2 ++ (bittt_node_rmpppmmmpStage0SignData3 ++ (bittt_node_rmpppmmmpStage0SignData4 ++ (bittt_node_rmpppmmmpStage0SignData5 ++ (bittt_node_rmpppmmmpStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts0 steps = some bittt_node_rmpppmmmpStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmpStage0Signs4_checked (replaySigns_compose bittt_node_rmpppmmmpStage0Signs5_checked (bittt_node_rmpppmmmpStage0Signs6_checked))))))

theorem bittt_node_rmpppmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmpStage0.area.seeds (48,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Seeds_checked : bittt_node_rmpppmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmpStage0Seeds0_checked, bittt_node_rmpppmmmpStage0Seeds1_checked, bittt_node_rmpppmmmpStage0Seeds2_checked, bittt_node_rmpppmmmpStage0Seeds3_checked, bittt_node_rmpppmmmpStage0Seeds4_checked, bittt_node_rmpppmmmpStage0Seeds5_checked, bittt_node_rmpppmmmpStage0Seeds6_checked]

def bittt_node_rmpppmmmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨19, true, ((mkRat (54371777) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (279) 1000))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨259, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨29, false, ((mkRat (882153) 1000000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨359, false, ((mkRat (481009) 1000000))⟩,
    ⟨35, false, ((mkRat (667009) 1000000))⟩,
    ⟨49, false, ((mkRat (113511) 250000))⟩,
    ⟨379, false, ((mkRat (529769) 1000000))⟩,
    ⟨389, false, ((mkRat (529763) 1000000))⟩,
    ⟨18, true, ((mkRat (512011) 1000000))⟩,
    ⟨15, true, ((mkRat (146799) 1000000))⟩,
    ⟨135, true, ((mkRat (52749) 500000))⟩,
    ⟨345, true, ((mkRat (2859) 25000))⟩,
    ⟨139, true, ((mkRat (13021) 100000))⟩,
    ⟨136, true, ((mkRat (6967) 62500))⟩,
    ⟨359, true, ((mkRat (13693) 125000))⟩,
    ⟨346, true, ((mkRat (66397) 500000))⟩,
    ⟨369, true, ((mkRat (28009) 250000))⟩,
    ⟨134, true, ((mkRat (11919) 62500))⟩,
    ⟨347, true, ((mkRat (62761) 200000))⟩,
    ⟨348, true, ((mkRat (62761) 200000))⟩,
    ⟨49, true, ((mkRat (99531) 500000))⟩,
    ⟨25, true, ((mkRat (21577) 200000))⟩,
    ⟨139, true, ((mkRat (23337) 125000))⟩,
    ⟨379, true, ((mkRat (39859) 200000))⟩,
    ⟨389, true, ((mkRat (39859) 200000))⟩,
    ⟨57, true, ((mkRat (10029) 100000))⟩,
    ⟨135, true, ((mkRat (85681) 500000))⟩,
    ⟨245, true, ((mkRat (6223) 50000))⟩,
    ⟨258, true, ((mkRat (66123) 250000))⟩,
    ⟨259, true, ((mkRat (19159) 125000))⟩,
    ⟨12, true, ((mkRat (86921) 250000))⟩,
    ⟨16, false, ((mkRat (99441) 125000))⟩,
    ⟨37, true, ((mkRat (94559) 500000))⟩,
    ⟨89, false, ((mkRat (266991) 500000))⟩,
    ⟨79, true, ((mkRat (28629) 100000))⟩,
    ⟨347, true, ((mkRat (77059) 200000))⟩,
    ⟨348, true, ((mkRat (77059) 200000))⟩,
    ⟨38, true, ((mkRat (82937) 250000))⟩,
    ⟨25, true, ((mkRat (1729) 15625))⟩,
    ⟨459, true, ((mkRat (55587) 500000))⟩,
    ⟨345, true, ((mkRat (222011) 1000000))⟩,
    ⟨359, true, ((mkRat (188797) 1000000))⟩,
    ⟨35, false, ((mkRat (605069) 1000000))⟩,
    ⟨136, true, ((mkRat (133007) 1000000))⟩,
    ⟨29, false, ((mkRat (219759) 250000))⟩,
    ⟨379, true, ((mkRat (40509) 200000))⟩,
    ⟨39, false, ((mkRat (841067) 1000000))⟩,
    ⟨19, true, ((mkRat (225531) 1000000))⟩,
    ⟨259, true, ((mkRat (81367) 500000))⟩,
    ⟨359, false, ((mkRat (469067) 1000000))⟩,
    ⟨35, false, ((mkRat (55927) 100000))⟩,
    ⟨123, true, ((mkRat (319007) 1000000))⟩,
    ⟨347, true, ((mkRat (77709) 200000))⟩,
    ⟨18, true, ((mkRat (516959) 1000000))⟩,
    ⟨15, true, ((mkRat (151551) 1000000))⟩,
    ⟨45, true, ((mkRat (1587) 10000))⟩,
    ⟨139, true, ((mkRat (12413) 62500))⟩,
    ⟨136, true, ((mkRat (143899) 1000000))⟩,
    ⟨346, true, ((mkRat (44069) 250000))⟩,
    ⟨369, true, ((mkRat (73399) 500000))⟩,
    ⟨25, true, ((mkRat (15211) 100000))⟩,
    ⟨135, true, ((mkRat (35751) 200000))⟩,
    ⟨245, true, ((mkRat (66447) 500000))⟩,
    ⟨258, true, ((mkRat (59781) 200000))⟩,
    ⟨589, true, ((mkRat (2147) 20000))⟩,
    ⟨389, true, ((mkRat (211823) 1000000))⟩,
    ⟨16, false, ((mkRat (763101) 1000000))⟩,
    ⟨37, true, ((mkRat (131929) 500000))⟩,
    ⟨38, true, ((mkRat (397309) 1000000))⟩,
    ⟨89, true, ((mkRat (5867) 20000))⟩,
    ⟨348, true, ((mkRat (397823) 1000000))⟩,
    ⟨458, true, ((mkRat (77881) 250000))⟩,
    ⟨459, true, ((mkRat (111959) 1000000))⟩,
    ⟨345, true, ((mkRat (129343) 500000))⟩,
    ⟨359, true, ((mkRat (1099) 5000))⟩,
    ⟨136, true, ((mkRat (18141) 125000))⟩,
    ⟨35, false, ((mkRat (528267) 1000000))⟩,
    ⟨15, false, ((mkRat (495459) 1000000))⟩,
    ⟨49, false, ((mkRat (219847) 500000))⟩,
    ⟨379, true, ((mkRat (217191) 1000000))⟩,
    ⟨19, true, ((mkRat (113087) 500000))⟩,
    ⟨259, true, ((mkRat (173447) 1000000))⟩,
    ⟨123, true, ((mkRat (41391) 125000))⟩,
    ⟨347, true, ((mkRat (403191) 1000000))⟩,
    ⟨18, true, ((mkRat (52311) 100000))⟩,
    ⟨15, true, ((mkRat (30353) 200000))⟩,
    ⟨136, true, ((mkRat (76823) 500000))⟩,
    ⟨346, true, ((mkRat (96539) 500000))⟩,
    ⟨369, true, ((mkRat (20109) 125000))⟩,
    ⟨134, true, ((mkRat (3077) 15625))⟩,
    ⟨25, true, ((mkRat (79241) 500000))⟩,
    ⟨135, true, ((mkRat (90121) 500000))⟩,
    ⟨245, true, ((mkRat (27019) 200000))⟩,
    ⟨258, true, ((mkRat (62611) 200000))⟩,
    ⟨589, true, ((mkRat (3831) 31250))⟩,
    ⟨389, true, ((mkRat (14331) 62500))⟩,
    ⟨16, false, ((mkRat (376677) 500000))⟩,
    ⟨37, true, ((mkRat (34813) 125000))⟩,
    ⟨38, true, ((mkRat (409837) 1000000))⟩,
    ⟨89, true, ((mkRat (19287) 62500))⟩,
    ⟨348, true, ((mkRat (6489) 15625))⟩,
    ⟨458, true, ((mkRat (327551) 1000000))⟩,
    ⟨459, true, ((mkRat (28029) 250000))⟩,
    ⟨345, true, ((mkRat (136587) 500000))⟩,
    ⟨359, true, ((mkRat (231343) 1000000))⟩,
    ⟨16, false, ((mkRat (73513) 100000))⟩,
    ⟨136, true, ((mkRat (153907) 1000000))⟩,
    ⟨35, false, ((mkRat (129181) 250000))⟩,
    ⟨15, false, ((mkRat (478343) 1000000))⟩,
    ⟨49, false, ((mkRat (106113) 250000))⟩,
    ⟨379, true, ((mkRat (45953) 200000))⟩,
    ⟨19, true, ((mkRat (226973) 1000000))⟩,
    ⟨259, true, ((mkRat (35383) 200000))⟩,
    ⟨123, true, ((mkRat (339907) 1000000))⟩,
    ⟨347, true, ((mkRat (83153) 200000))⟩,
    ⟨18, true, ((mkRat (104857) 200000))⟩,
    ⟨15, true, ((mkRat (15203) 100000))⟩,
    ⟨139, true, ((mkRat (40593) 200000))⟩,
    ⟨346, true, ((mkRat (199999) 1000000))⟩,
    ⟨369, true, ((mkRat (166543) 1000000))⟩,
    ⟨134, true, ((mkRat (51) 250))⟩,
    ⟨25, true, ((mkRat (5017) 31250))⟩,
    ⟨135, true, ((mkRat (11339) 62500))⟩,
    ⟨245, true, ((mkRat (136637) 1000000))⟩,
    ⟨258, true, ((mkRat (319057) 1000000))⟩,
    ⟨589, true, ((mkRat (66359) 500000))⟩,
    ⟨389, true, ((mkRat (1929) 8000))⟩,
    ⟨37, true, ((mkRat (145539) 500000))⟩,
    ⟨38, true, ((mkRat (42731) 100000))⟩,
    ⟨89, true, ((mkRat (159359) 500000))⟩,
    ⟨348, true, ((mkRat (3417) 8000))⟩,
    ⟨458, true, ((mkRat (168917) 500000))⟩,
    ⟨459, true, ((mkRat (56121) 500000))⟩,
    ⟨345, true, ((mkRat (35153) 125000))⟩,
    ⟨359, true, ((mkRat (118939) 500000))⟩,
    ⟨16, false, ((mkRat (726133) 1000000))⟩,
    ⟨136, true, ((mkRat (78779) 500000))⟩,
    ⟨35, false, ((mkRat (510189) 1000000))⟩,
    ⟨15, false, ((mkRat (233681) 500000))⟩,
    ⟨49, false, ((mkRat (207163) 500000))⟩,
    ⟨379, true, ((mkRat (47967) 200000))⟩,
    ⟨19, true, ((mkRat (113563) 500000))⟩,
    ⟨259, true, ((mkRat (44709) 250000))⟩,
    ⟨123, true, ((mkRat (171779) 500000))⟩,
    ⟨347, true, ((mkRat (85167) 200000))⟩,
    ⟨18, true, ((mkRat (131481) 250000))⟩,
    ⟨15, true, ((mkRat (1901) 12500))⟩,
    ⟨139, true, ((mkRat (51979) 250000))⟩,
    ⟨346, true, ((mkRat (51007) 250000))⟩,
    ⟨369, true, ((mkRat (169867) 1000000))⟩,
    ⟨134, true, ((mkRat (41797) 200000))⟩,
    ⟨25, true, ((mkRat (161687) 1000000))⟩,
    ⟨135, true, ((mkRat (181859) 1000000))⟩,
    ⟨245, true, ((mkRat (34419) 250000))⟩,
    ⟨258, true, ((mkRat (324321) 1000000))⟩,
    ⟨589, true, ((mkRat (69603) 500000))⟩,
    ⟨389, true, ((mkRat (125023) 500000))⟩,
    ⟨37, true, ((mkRat (75287) 250000))⟩,
    ⟨38, true, ((mkRat (439139) 1000000))⟩,
    ⟨89, true, ((mkRat (162603) 500000))⟩,
    ⟨348, true, ((mkRat (218023) 500000))⟩,
    ⟨458, true, ((mkRat (5382) 15625))⟩,
    ⟨459, true, ((mkRat (3509) 31250))⟩,
    ⟨345, true, ((mkRat (142933) 500000))⟩,
    ⟨359, true, ((mkRat (60467) 250000))⟩,
    ⟨16, false, ((mkRat (720623) 1000000))⟩,
    ⟨136, true, ((mkRat (19957) 125000))⟩,
    ⟨35, false, ((mkRat (506199) 1000000))⟩,
    ⟨15, false, ((mkRat (230149) 500000))⟩,
    ⟨49, false, ((mkRat (203919) 500000))⟩,
    ⟨379, true, ((mkRat (61867) 250000))⟩,
    ⟨19, true, ((mkRat (227339) 1000000))⟩,
    ⟨259, true, ((mkRat (180289) 1000000))⟩,
    ⟨123, true, ((mkRat (43207) 125000))⟩,
    ⟨347, true, ((mkRat (108367) 250000))⟩,
    ⟨18, true, ((mkRat (263517) 500000))⟩,
    ⟨15, true, ((mkRat (152151) 1000000))⟩,
    ⟨139, true, ((mkRat (105703) 500000))⟩,
    ⟨346, true, ((mkRat (206489) 1000000))⟩,
    ⟨369, true, ((mkRat (171939) 1000000))⟩,
    ⟨134, true, ((mkRat (21231) 100000))⟩,
    ⟨25, true, ((mkRat (162551) 1000000))⟩,
    ⟨135, true, ((mkRat (182149) 1000000))⟩,
    ⟨245, true, ((mkRat (138397) 1000000))⟩,
    ⟨258, true, ((mkRat (328119) 1000000))⟩,
    ⟨589, true, ((mkRat (71703) 500000))⟩,
    ⟨389, true, ((mkRat (256467) 1000000))⟩,
    ⟨37, true, ((mkRat (308781) 1000000))⟩,
    ⟨38, true, ((mkRat (22403) 50000))⟩,
    ⟨89, true, ((mkRat (164703) 500000))⟩,
    ⟨348, true, ((mkRat (442467) 1000000))⟩,
    ⟨458, true, ((mkRat (174347) 500000))⟩,
    ⟨459, true, ((mkRat (112319) 1000000))⟩,
    ⟨345, true, ((mkRat (288747) 1000000))⟩,
    ⟨359, true, ((mkRat (122203) 500000))⟩,
    ⟨16, false, ((mkRat (717123) 1000000))⟩,
    ⟨136, true, ((mkRat (20121) 125000))⟩,
    ⟨35, false, ((mkRat (503661) 1000000))⟩,
    ⟨15, false, ((mkRat (113941) 250000))⟩,
    ⟨49, false, ((mkRat (201819) 500000))⟩,
    ⟨379, true, ((mkRat (31633) 125000))⟩,
    ⟨19, true, ((mkRat (227483) 1000000))⟩,
    ⟨259, true, ((mkRat (45329) 250000))⟩,
    ⟨123, true, ((mkRat (43371) 125000))⟩,
    ⟨347, true, ((mkRat (54883) 125000))⟩,
    ⟨18, true, ((mkRat (527871) 1000000))⟩,
    ⟨15, true, ((mkRat (152199) 1000000))⟩,
    ⟨139, true, ((mkRat (213733) 1000000))⟩,
    ⟨346, true, ((mkRat (104031) 500000))⟩,
    ⟨369, true, ((mkRat (86637) 500000))⟩,
    ⟨134, true, ((mkRat (214519) 1000000))⟩,
    ⟨25, true, ((mkRat (81581) 500000))⟩,
    ⟨135, true, ((mkRat (182333) 1000000))⟩,
    ⟨245, true, ((mkRat (138887) 1000000))⟩,
    ⟨258, true, ((mkRat (330911) 1000000))⟩,
    ⟨589, true, ((mkRat (146177) 1000000))⟩,
    ⟨389, true, ((mkRat (26101) 100000))⟩,
    ⟨37, true, ((mkRat (314377) 1000000))⟩,
    ⟨38, true, ((mkRat (454481) 1000000))⟩,
    ⟨89, true, ((mkRat (332177) 1000000))⟩,
    ⟨348, true, ((mkRat (44701) 100000))⟩,
    ⟨458, true, ((mkRat (43937) 125000))⟩,
    ⟨345, true, ((mkRat (1453) 5000))⟩,
    ⟨359, true, ((mkRat (246051) 1000000))⟩,
    ⟨16, false, ((mkRat (35743) 50000))⟩,
    ⟨136, true, ((mkRat (161813) 1000000))⟩,
    ⟨35, false, ((mkRat (7844) 15625))⟩,
    ⟨15, false, ((mkRat (113193) 250000))⟩,
    ⟨49, false, ((mkRat (400867) 1000000))⟩,
    ⟨379, true, ((mkRat (128543) 500000))⟩,
    ⟨19, true, ((mkRat (28449) 125000))⟩,
    ⟨259, true, ((mkRat (91021) 500000))⟩,
    ⟨123, true, ((mkRat (347813) 1000000))⟩,
    ⟨347, true, ((mkRat (221543) 500000))⟩,
    ⟨18, true, ((mkRat (528473) 1000000))⟩,
    ⟨15, true, ((mkRat (30447) 200000))⟩,
    ⟨139, true, ((mkRat (2691) 12500))⟩,
    ⟨346, true, ((mkRat (209087) 1000000))⟩,
    ⟨369, true, ((mkRat (174147) 1000000))⟩,
    ⟨134, true, ((mkRat (108001) 500000))⟩,
    ⟨25, true, ((mkRat (81797) 500000))⟩,
    ⟨135, true, ((mkRat (182457) 1000000))⟩,
    ⟨245, true, ((mkRat (69611) 500000))⟩,
    ⟨258, true, ((mkRat (332907) 1000000))⟩,
    ⟨589, true, ((mkRat (148031) 1000000))⟩,
    ⟨389, true, ((mkRat (132101) 500000))⟩,
    ⟨37, true, ((mkRat (318399) 1000000))⟩,
    ⟨38, true, ((mkRat (28689) 62500))⟩,
    ⟨89, true, ((mkRat (334031) 1000000))⟩,
    ⟨348, true, ((mkRat (225101) 500000))⟩,
    ⟨345, true, ((mkRat (72953) 250000))⟩,
    ⟨359, true, ((mkRat (30891) 125000))⟩,
    ⟨16, false, ((mkRat (178343) 250000))⟩,
    ⟨136, true, ((mkRat (81183) 500000))⟩,
    ⟨35, false, ((mkRat (500939) 1000000))⟩,
    ⟨49, false, ((mkRat (399013) 1000000))⟩,
    ⟨379, true, ((mkRat (129971) 500000))⟩,
    ⟨19, true, ((mkRat (22767) 100000))⟩,
    ⟨259, true, ((mkRat (182549) 1000000))⟩,
    ⟨123, true, ((mkRat (174183) 500000))⟩,
    ⟨347, true, ((mkRat (222971) 500000))⟩,
    ⟨18, true, ((mkRat (528899) 1000000))⟩,
    ⟨15, true, ((mkRat (152261) 1000000))⟩,
    ⟨139, true, ((mkRat (108159) 500000))⟩,
    ⟨346, true, ((mkRat (209761) 1000000))⟩,
    ⟨369, true, ((mkRat (174721) 1000000))⟩,
    ⟨134, true, ((mkRat (108503) 500000))⟩,
    ⟨25, true, ((mkRat (32779) 200000))⟩,
    ⟨135, true, ((mkRat (9127) 50000))⟩,
    ⟨245, true, ((mkRat (34863) 250000))⟩,
    ⟨258, true, ((mkRat (66863) 200000))⟩,
    ⟨589, true, ((mkRat (149283) 1000000))⟩,
    ⟨456, true, ((mkRat (106769) 1000000))⟩,
    ⟨568, true, ((mkRat (19597) 125000))⟩,
    ⟨389, true, ((mkRat (53287) 200000))⟩,
    ⟨37, true, ((mkRat (64251) 200000))⟩,
    ⟨89, true, ((mkRat (335283) 1000000))⟩,
    ⟨348, true, ((mkRat (90487) 200000))⟩,
    ⟨459, true, ((mkRat (2809) 25000))⟩,
    ⟨345, true, ((mkRat (146307) 500000))⟩,
    ⟨359, true, ((mkRat (1549) 6250))⟩,
    ⟨35, false, ((mkRat (500227) 1000000))⟩,
    ⟨49, false, ((mkRat (397761) 1000000))⟩,
    ⟨379, true, ((mkRat (261953) 1000000))⟩,
    ⟨19, true, ((mkRat (9109) 40000))⟩,
    ⟨259, true, ((mkRat (91451) 500000))⟩,
    ⟨569, true, ((mkRat (106411) 1000000))⟩,
    ⟨69, true, ((mkRat (292411) 1000000))⟩,
    ⟨347, true, ((mkRat (447953) 1000000))⟩,
    ⟨15, true, ((mkRat (152279) 1000000))⟩,
    ⟨346, true, ((mkRat (210209) 1000000))⟩,
    ⟨134, true, ((mkRat (217689) 1000000))⟩,
    ⟨25, true, ((mkRat (32821) 200000))⟩,
    ⟨245, true, ((mkRat (13961) 100000))⟩,
    ⟨589, true, ((mkRat (37533) 250000))⟩,
    ⟨456, true, ((mkRat (106833) 1000000))⟩,
    ⟨389, true, ((mkRat (267991) 1000000))⟩,
    ⟨16, true, ((mkRat (338279) 1000000))⟩,
    ⟨24, true, ((mkRat (92483) 200000))⟩,
    ⟨29, true, ((mkRat (440007) 1000000))⟩,
    ⟨46, false, ((mkRat (344071) 500000))⟩,
    ⟨37, true, ((mkRat (161633) 500000))⟩,
    ⟨46, true, ((mkRat (358533) 1000000))⟩,
    ⟨89, true, ((mkRat (84033) 250000))⟩,
    ⟨348, true, ((mkRat (453991) 1000000))⟩,
    ⟨458, true, ((mkRat (88873) 250000))⟩,
    ⟨367, true, ((mkRat (110569) 1000000))⟩,
    ⟨468, true, ((mkRat (218369) 500000))⟩,
    ⟨45, false, ((mkRat (23597) 62500))⟩,
    ⟨379, true, ((mkRat (263361) 1000000))⟩,
    ⟨79, false, ((mkRat (670563) 1000000))⟩]
theorem bittt_node_rmpppmmmpStage0Records_eq : bittt_node_rmpppmmmpStage0Records = bittt_node_rmpppmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmpStage0Area0_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area1_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area2_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area3_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area4_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area5_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area6_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area7_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area8_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area9_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area10_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area11_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area12_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area13_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area14_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area15_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area16_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area17_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area18_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area19_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area20_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area21_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area22_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area23_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area24_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area25_checked :
    bittt_node_rmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records (300,8) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Area_checked :
    bittt_node_rmpppmmmpStage0.area.check .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 8)] bittt_node_rmpppmmmpStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmpStage0Area0_checked, bittt_node_rmpppmmmpStage0Area1_checked, bittt_node_rmpppmmmpStage0Area2_checked, bittt_node_rmpppmmmpStage0Area3_checked, bittt_node_rmpppmmmpStage0Area4_checked, bittt_node_rmpppmmmpStage0Area5_checked, bittt_node_rmpppmmmpStage0Area6_checked, bittt_node_rmpppmmmpStage0Area7_checked, bittt_node_rmpppmmmpStage0Area8_checked, bittt_node_rmpppmmmpStage0Area9_checked, bittt_node_rmpppmmmpStage0Area10_checked, bittt_node_rmpppmmmpStage0Area11_checked, bittt_node_rmpppmmmpStage0Area12_checked, bittt_node_rmpppmmmpStage0Area13_checked, bittt_node_rmpppmmmpStage0Area14_checked, bittt_node_rmpppmmmpStage0Area15_checked, bittt_node_rmpppmmmpStage0Area16_checked, bittt_node_rmpppmmmpStage0Area17_checked, bittt_node_rmpppmmmpStage0Area18_checked, bittt_node_rmpppmmmpStage0Area19_checked, bittt_node_rmpppmmmpStage0Area20_checked, bittt_node_rmpppmmmpStage0Area21_checked, bittt_node_rmpppmmmpStage0Area22_checked, bittt_node_rmpppmmmpStage0Area23_checked, bittt_node_rmpppmmmpStage0Area24_checked, bittt_node_rmpppmmmpStage0Area25_checked]

theorem bittt_node_rmpppmmmpStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Factors4_checked :
    (listSlice bittt_node_rmpppmmmpStage0.coordinate.factors (32,5)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Factors_checked : bittt_node_rmpppmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmpStage0Factors0_checked, bittt_node_rmpppmmmpStage0Factors1_checked, bittt_node_rmpppmmmpStage0Factors2_checked, bittt_node_rmpppmmmpStage0Factors3_checked, bittt_node_rmpppmmmpStage0Factors4_checked]

def bittt_node_rmpppmmmpStage0CutData1 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmpStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (92483) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (795817) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0CutData1 = some bittt_node_rmpppmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0CutData2 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmpStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (994749) 1000000)), ((mkRat (92483) 200000), 1), ((mkRat (93) 1000), (mkRat (97069) 250000)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (795817) 1000000), 1), ((mkRat (146721) 250000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (711387) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0CutBox1 bittt_node_rmpppmmmpStage0CutData2 = some bittt_node_rmpppmmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0CutData3 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmpStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (994749) 1000000)), ((mkRat (92483) 200000), 1), ((mkRat (93) 1000), (mkRat (97069) 250000)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (76541) 500000), (mkRat (30741) 50000)), ((mkRat (145079) 500000), (mkRat (68691) 125000)), ((mkRat (295487) 1000000), (mkRat (886837) 1000000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (795817) 1000000), 1), ((mkRat (146721) 250000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (711387) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmpStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0CutBox2 bittt_node_rmpppmmmpStage0CutData3 = some bittt_node_rmpppmmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0CutData4 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmpStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (994749) 1000000)), ((mkRat (498787) 1000000), 1), ((mkRat (93) 1000), (mkRat (97069) 250000)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (76541) 500000), (mkRat (30741) 50000)), ((mkRat (145079) 500000), (mkRat (68691) 125000)), ((mkRat (10627) 31250), (mkRat (886837) 1000000)), ((mkRat (753) 6250), (mkRat (17863) 40000)), ((mkRat (795817) 1000000), 1), ((mkRat (146721) 250000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (711387) 1000000), 1), ((mkRat (156691) 500000), (mkRat (666277) 1000000)), ((mkRat (264629) 500000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmpStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0CutBox3 bittt_node_rmpppmmmpStage0CutData4 = some bittt_node_rmpppmmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0CutData5 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmpStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (994749) 1000000)), ((mkRat (498787) 1000000), 1), ((mkRat (93) 1000), (mkRat (97069) 250000)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (18597) 100000), (mkRat (30741) 50000)), ((mkRat (73309) 250000), (mkRat (68691) 125000)), ((mkRat (10627) 31250), (mkRat (886837) 1000000)), ((mkRat (997) 8000), (mkRat (17863) 40000)), ((mkRat (795817) 1000000), 1), ((mkRat (146721) 250000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (711387) 1000000), 1), ((mkRat (156691) 500000), (mkRat (80981) 125000)), ((mkRat (264629) 500000), (mkRat (27151) 31250))]
theorem bittt_node_rmpppmmmpStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0CutBox4 bittt_node_rmpppmmmpStage0CutData5 = some bittt_node_rmpppmmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0CutData6 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmpStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (994749) 1000000)), ((mkRat (498787) 1000000), 1), ((mkRat (93) 1000), (mkRat (97069) 250000)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (26601) 125000), (mkRat (137231) 250000)), ((mkRat (73309) 250000), (mkRat (68691) 125000)), ((mkRat (370123) 1000000), (mkRat (51713) 62500)), ((mkRat (997) 8000), (mkRat (17863) 40000)), ((mkRat (795817) 1000000), 1), ((mkRat (146721) 250000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (711387) 1000000), 1), ((mkRat (156691) 500000), (mkRat (80981) 125000)), ((mkRat (90393) 125000), (mkRat (27151) 31250))]
theorem bittt_node_rmpppmmmpStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0CutBox5 bittt_node_rmpppmmmpStage0CutData6 = some bittt_node_rmpppmmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0CutData7 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmpStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (994749) 1000000)), ((mkRat (498787) 1000000), (mkRat (994749) 1000000)), ((mkRat (9349) 100000), (mkRat (97069) 250000)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (26601) 125000), (mkRat (137231) 250000)), ((mkRat (73309) 250000), (mkRat (68691) 125000)), ((mkRat (381507) 1000000), (mkRat (51713) 62500)), ((mkRat (997) 8000), (mkRat (17863) 40000)), ((mkRat (795817) 1000000), 1), ((mkRat (146721) 250000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (711387) 1000000), 1), ((mkRat (156691) 500000), (mkRat (292373) 500000)), ((mkRat (90393) 125000), (mkRat (27151) 31250))]
theorem bittt_node_rmpppmmmpStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0CutBox6 bittt_node_rmpppmmmpStage0CutData7 = some bittt_node_rmpppmmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0CutData8 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmpStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (994749) 1000000)), ((mkRat (498787) 1000000), (mkRat (972219) 1000000)), ((mkRat (9349) 100000), (mkRat (97069) 250000)), ((mkRat (9349) 100000), (mkRat (264489) 1000000)), ((mkRat (26601) 125000), (mkRat (137231) 250000)), ((mkRat (73309) 250000), (mkRat (68691) 125000)), ((mkRat (381507) 1000000), (mkRat (51713) 62500)), ((mkRat (997) 8000), (mkRat (17863) 40000)), ((mkRat (844381) 1000000), 1), ((mkRat (146721) 250000), (mkRat (11027) 12500)), ((mkRat (380079) 500000), (mkRat (441077) 500000)), ((mkRat (711387) 1000000), 1), ((mkRat (156691) 500000), (mkRat (292373) 500000)), ((mkRat (90393) 125000), (mkRat (27151) 31250))]
theorem bittt_node_rmpppmmmpStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0CutBox7 bittt_node_rmpppmmmpStage0CutData8 = some bittt_node_rmpppmmmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0CutData9 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmpStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (994749) 1000000)), ((mkRat (498787) 1000000), (mkRat (972219) 1000000)), ((mkRat (9349) 100000), (mkRat (388009) 1000000)), ((mkRat (9349) 100000), (mkRat (264489) 1000000)), ((mkRat (26601) 125000), (mkRat (137231) 250000)), ((mkRat (73309) 250000), (mkRat (68691) 125000)), ((mkRat (381507) 1000000), (mkRat (51713) 62500)), ((mkRat (997) 8000), (mkRat (17863) 40000)), ((mkRat (844381) 1000000), 1), ((mkRat (587641) 1000000), (mkRat (220517) 250000)), ((mkRat (380079) 500000), (mkRat (5513) 6250)), ((mkRat (712221) 1000000), 1), ((mkRat (156691) 500000), (mkRat (292373) 500000)), ((mkRat (90393) 125000), (mkRat (27151) 31250))]
theorem bittt_node_rmpppmmmpStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0CutBox8 bittt_node_rmpppmmmpStage0CutData9 = some bittt_node_rmpppmmmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0CutData10 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmpStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (972659) 1000000)), ((mkRat (498787) 1000000), (mkRat (972219) 1000000)), ((mkRat (9349) 100000), (mkRat (388009) 1000000)), ((mkRat (9349) 100000), (mkRat (264489) 1000000)), ((mkRat (26601) 125000), (mkRat (122397) 250000)), ((mkRat (73309) 250000), (mkRat (274603) 500000)), ((mkRat (381507) 1000000), (mkRat (51713) 62500)), ((mkRat (997) 8000), (mkRat (446179) 1000000)), ((mkRat (844381) 1000000), 1), ((mkRat (587641) 1000000), (mkRat (220517) 250000)), ((mkRat (380079) 500000), (mkRat (5513) 6250)), ((mkRat (742819) 1000000), 1), ((mkRat (156691) 500000), (mkRat (292373) 500000)), ((mkRat (90393) 125000), (mkRat (27151) 31250))]
theorem bittt_node_rmpppmmmpStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0CutBox9 bittt_node_rmpppmmmpStage0CutData10 = some bittt_node_rmpppmmmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0CutData11 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmpStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (469127) 500000)), ((mkRat (101287) 200000), (mkRat (972219) 1000000)), ((mkRat (9349) 100000), (mkRat (388009) 1000000)), ((mkRat (9349) 100000), (mkRat (264489) 1000000)), ((mkRat (26601) 125000), (mkRat (122397) 250000)), ((mkRat (59779) 200000), (mkRat (274603) 500000)), ((mkRat (381507) 1000000), (mkRat (51713) 62500)), ((mkRat (997) 8000), (mkRat (446179) 1000000)), ((mkRat (844381) 1000000), 1), ((mkRat (587641) 1000000), (mkRat (220517) 250000)), ((mkRat (380079) 500000), (mkRat (5513) 6250)), ((mkRat (742819) 1000000), 1), ((mkRat (327249) 1000000), (mkRat (292373) 500000)), ((mkRat (90393) 125000), (mkRat (433499) 500000))]
theorem bittt_node_rmpppmmmpStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0CutBox10 bittt_node_rmpppmmmpStage0CutData11 = some bittt_node_rmpppmmmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0CutData12 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmpStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (469127) 500000)), ((mkRat (101287) 200000), (mkRat (972219) 1000000)), ((mkRat (9349) 100000), (mkRat (388009) 1000000)), ((mkRat (9349) 100000), (mkRat (264489) 1000000)), ((mkRat (55021) 250000), (mkRat (122397) 250000)), ((mkRat (59779) 200000), (mkRat (274603) 500000)), ((mkRat (385833) 1000000), (mkRat (100769) 125000)), ((mkRat (128667) 1000000), (mkRat (446179) 1000000)), ((mkRat (844381) 1000000), 1), ((mkRat (587641) 1000000), (mkRat (220517) 250000)), ((mkRat (380079) 500000), (mkRat (5513) 6250)), ((mkRat (742819) 1000000), 1), ((mkRat (327249) 1000000), (mkRat (292373) 500000)), ((mkRat (362297) 500000), (mkRat (433499) 500000))]
theorem bittt_node_rmpppmmmpStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0CutBox11 bittt_node_rmpppmmmpStage0CutData12 = some bittt_node_rmpppmmmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0CutData13 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmpStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (469127) 500000)), ((mkRat (101287) 200000), (mkRat (469127) 500000)), ((mkRat (1239) 12500), (mkRat (388009) 1000000)), ((mkRat (9349) 100000), (mkRat (126599) 500000)), ((mkRat (55021) 250000), (mkRat (122397) 250000)), ((mkRat (59779) 200000), (mkRat (274603) 500000)), ((mkRat (385833) 1000000), (mkRat (100769) 125000)), ((mkRat (128667) 1000000), (mkRat (446179) 1000000)), ((mkRat (844381) 1000000), 1), ((mkRat (587641) 1000000), (mkRat (220517) 250000)), ((mkRat (381723) 500000), (mkRat (5513) 6250)), ((mkRat (742819) 1000000), 1), ((mkRat (327249) 1000000), (mkRat (72129) 125000)), ((mkRat (362297) 500000), (mkRat (433499) 500000))]
theorem bittt_node_rmpppmmmpStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0CutBox12 bittt_node_rmpppmmmpStage0CutData13 = some bittt_node_rmpppmmmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0CutData14 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmpStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (469127) 500000)), ((mkRat (101287) 200000), (mkRat (933979) 1000000)), ((mkRat (1239) 12500), (mkRat (384829) 1000000)), ((mkRat (1239) 12500), (mkRat (126599) 500000)), ((mkRat (55021) 250000), (mkRat (122397) 250000)), ((mkRat (59779) 200000), (mkRat (274603) 500000)), ((mkRat (385833) 1000000), (mkRat (100769) 125000)), ((mkRat (128667) 1000000), (mkRat (446179) 1000000)), ((mkRat (3427) 4000), 1), ((mkRat (587641) 1000000), (mkRat (220517) 250000)), ((mkRat (381723) 500000), (mkRat (881219) 1000000)), ((mkRat (742819) 1000000), 1), ((mkRat (327249) 1000000), (mkRat (72129) 125000)), ((mkRat (362297) 500000), (mkRat (433499) 500000))]
theorem bittt_node_rmpppmmmpStage0Cut14_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0CutBox13 bittt_node_rmpppmmmpStage0CutData14 = some bittt_node_rmpppmmmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0CutData15 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmmpStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (469127) 500000)), ((mkRat (101287) 200000), (mkRat (933979) 1000000)), ((mkRat (1239) 12500), (mkRat (384829) 1000000)), ((mkRat (1239) 12500), (mkRat (126599) 500000)), ((mkRat (55021) 250000), (mkRat (242913) 500000)), ((mkRat (59779) 200000), (mkRat (109093) 200000)), ((mkRat (385833) 1000000), (mkRat (100769) 125000)), ((mkRat (128667) 1000000), (mkRat (441583) 1000000)), ((mkRat (3427) 4000), 1), ((mkRat (596359) 1000000), (mkRat (88109) 100000)), ((mkRat (381723) 500000), (mkRat (881219) 1000000)), ((mkRat (742819) 1000000), 1), ((mkRat (327249) 1000000), (mkRat (72129) 125000)), ((mkRat (362297) 500000), (mkRat (433499) 500000))]
theorem bittt_node_rmpppmmmpStage0Cut15_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0CutBox14 bittt_node_rmpppmmmpStage0CutData15 = some bittt_node_rmpppmmmpStage0CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0CutData16 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmpppmmmpStage0CutBox16 : Box := [((mkRat (347) 500), (mkRat (18563) 20000)), ((mkRat (253753) 500000), (mkRat (933979) 1000000)), ((mkRat (1239) 12500), (mkRat (384829) 1000000)), ((mkRat (1239) 12500), (mkRat (126599) 500000)), ((mkRat (55021) 250000), (mkRat (242913) 500000)), ((mkRat (59779) 200000), (mkRat (109093) 200000)), ((mkRat (385833) 1000000), (mkRat (100769) 125000)), ((mkRat (128667) 1000000), (mkRat (441583) 1000000)), ((mkRat (3427) 4000), 1), ((mkRat (596359) 1000000), (mkRat (88109) 100000)), ((mkRat (381723) 500000), (mkRat (881219) 1000000)), ((mkRat (378619) 500000), 1), ((mkRat (167677) 500000), (mkRat (72129) 125000)), ((mkRat (362297) 500000), (mkRat (865587) 1000000))]
theorem bittt_node_rmpppmmmpStage0Cut16_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0CutBox15 bittt_node_rmpppmmmpStage0CutData16 = some bittt_node_rmpppmmmpStage0CutBox16 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0CutData17 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 80).take 5
def bittt_node_rmpppmmmpStage0CutBox17 : Box := [((mkRat (347) 500), (mkRat (18563) 20000)), ((mkRat (253753) 500000), (mkRat (933979) 1000000)), ((mkRat (1239) 12500), (mkRat (384829) 1000000)), ((mkRat (1239) 12500), (mkRat (126599) 500000)), ((mkRat (44797) 200000), (mkRat (242913) 500000)), ((mkRat (150407) 500000), (mkRat (109093) 200000)), ((mkRat (385833) 1000000), (mkRat (15999) 20000)), ((mkRat (131243) 1000000), (mkRat (441583) 1000000)), ((mkRat (3427) 4000), 1), ((mkRat (596359) 1000000), (mkRat (88109) 100000)), ((mkRat (381723) 500000), (mkRat (881219) 1000000)), ((mkRat (378619) 500000), 1), ((mkRat (167677) 500000), (mkRat (72129) 125000)), ((mkRat (18181) 25000), (mkRat (865587) 1000000))]
theorem bittt_node_rmpppmmmpStage0Cut17_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0CutBox16 bittt_node_rmpppmmmpStage0CutData17 = some bittt_node_rmpppmmmpStage0CutBox17 := by
  decide +kernel

def bittt_node_rmpppmmmpStage0CutData18 : List Cut := (bittt_node_rmpppmmmpStage0.coordinate.updates.drop 85).take 3
def bittt_node_rmpppmmmpStage0CutBox18 : Box := [((mkRat (347) 500), (mkRat (18563) 20000)), ((mkRat (253753) 500000), (mkRat (18563) 20000)), ((mkRat (1239) 12500), (mkRat (384829) 1000000)), ((mkRat (1239) 12500), (mkRat (126599) 500000)), ((mkRat (44797) 200000), (mkRat (242913) 500000)), ((mkRat (150407) 500000), (mkRat (109093) 200000)), ((mkRat (77733) 200000), (mkRat (15999) 20000)), ((mkRat (131243) 1000000), (mkRat (441583) 1000000)), ((mkRat (3427) 4000), 1), ((mkRat (596359) 1000000), (mkRat (88109) 100000)), ((mkRat (381723) 500000), (mkRat (881219) 1000000)), ((mkRat (378619) 500000), 1), ((mkRat (167677) 500000), (mkRat (70427) 125000)), ((mkRat (18181) 25000), (mkRat (865587) 1000000))]
theorem bittt_node_rmpppmmmpStage0Cut18_checked : fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0CutBox17 bittt_node_rmpppmmmpStage0CutData18 = some bittt_node_rmpppmmmpStage0CutBox18 := by
  decide +kernel

theorem bittt_node_rmpppmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0.coordinate.updates = some bittt_node_rmpppmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmpStage0CutData1 ++ (bittt_node_rmpppmmmpStage0CutData2 ++ (bittt_node_rmpppmmmpStage0CutData3 ++ (bittt_node_rmpppmmmpStage0CutData4 ++ (bittt_node_rmpppmmmpStage0CutData5 ++ (bittt_node_rmpppmmmpStage0CutData6 ++ (bittt_node_rmpppmmmpStage0CutData7 ++ (bittt_node_rmpppmmmpStage0CutData8 ++ (bittt_node_rmpppmmmpStage0CutData9 ++ (bittt_node_rmpppmmmpStage0CutData10 ++ (bittt_node_rmpppmmmpStage0CutData11 ++ (bittt_node_rmpppmmmpStage0CutData12 ++ (bittt_node_rmpppmmmpStage0CutData13 ++ (bittt_node_rmpppmmmpStage0CutData14 ++ (bittt_node_rmpppmmmpStage0CutData15 ++ (bittt_node_rmpppmmmpStage0CutData16 ++ (bittt_node_rmpppmmmpStage0CutData17 ++ (bittt_node_rmpppmmmpStage0CutData18)))))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmpStage0CutBox18 = bittt_node_rmpppmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0Input updates = some bittt_node_rmpppmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmpStage0Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmmpStage0Cut15_checked (fastRefineBox_compose bittt_node_rmpppmmmpStage0Cut16_checked (fastRefineBox_compose bittt_node_rmpppmmmpStage0Cut17_checked (bittt_node_rmpppmmmpStage0Cut18_checked)))))))))))))))))))

theorem bittt_node_rmpppmmmpStage0Coordinate_checked :
    bittt_node_rmpppmmmpStage0.coordinate.check .bittt bittt_node_rmpppmmmpStage0Input bittt_node_rmpppmmmpStage0Facts6 bittt_node_rmpppmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmpStage0Factors_checked bittt_node_rmpppmmmpStage0Cuts_checked

theorem bittt_node_rmpppmmmpStage0_checked : bittt_node_rmpppmmmpStage0.check .bittt bittt_node_rmpppmmmpStage0Input (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmpStage0Signs_checked bittt_node_rmpppmmmpStage0Area_checked (bittt_node_rmpppmmmpStage0Records_eq ▸ bittt_node_rmpppmmmpStage0Coordinate_checked)

def bittt_node_rmpppmmmpEndInput : Box := [((mkRat (347) 500), (mkRat (18563) 20000)), ((mkRat (253753) 500000), (mkRat (18563) 20000)), ((mkRat (1239) 12500), (mkRat (384829) 1000000)), ((mkRat (1239) 12500), (mkRat (126599) 500000)), ((mkRat (44797) 200000), (mkRat (242913) 500000)), ((mkRat (150407) 500000), (mkRat (109093) 200000)), ((mkRat (77733) 200000), (mkRat (15999) 20000)), ((mkRat (131243) 1000000), (mkRat (441583) 1000000)), ((mkRat (3427) 4000), 1), ((mkRat (596359) 1000000), (mkRat (88109) 100000)), ((mkRat (381723) 500000), (mkRat (881219) 1000000)), ((mkRat (378619) 500000), 1), ((mkRat (167677) 500000), (mkRat (70427) 125000)), ((mkRat (18181) 25000), (mkRat (865587) 1000000))]

def bittt_node_rmpppmmmpEndFacts0 : List SFact := (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmpppmmmpEndSignData1 : List SignStep := (bittt_node_rmpppmmmpEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmpEndFacts1 : List SFact := bittt_node_rmpppmmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmpEndFacts0
theorem bittt_node_rmpppmmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts0 bittt_node_rmpppmmmpEndSignData1 = some bittt_node_rmpppmmmpEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmpEndSignData2 : List SignStep := (bittt_node_rmpppmmmpEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmpEndFacts2 : List SFact := bittt_node_rmpppmmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmpEndFacts1
theorem bittt_node_rmpppmmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts1 bittt_node_rmpppmmmpEndSignData2 = some bittt_node_rmpppmmmpEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmpEndSignData3 : List SignStep := (bittt_node_rmpppmmmpEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmpEndFacts3 : List SFact := bittt_node_rmpppmmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmpEndFacts2
theorem bittt_node_rmpppmmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts2 bittt_node_rmpppmmmpEndSignData3 = some bittt_node_rmpppmmmpEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmpEndSignData4 : List SignStep := (bittt_node_rmpppmmmpEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmpEndFacts4 : List SFact := bittt_node_rmpppmmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmpEndFacts3
theorem bittt_node_rmpppmmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts3 bittt_node_rmpppmmmpEndSignData4 = some bittt_node_rmpppmmmpEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmpEndSignData5 : List SignStep := (bittt_node_rmpppmmmpEnd.signs.drop 32).take 8
def bittt_node_rmpppmmmpEndFacts5 : List SFact := bittt_node_rmpppmmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmpEndFacts4
theorem bittt_node_rmpppmmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts4 bittt_node_rmpppmmmpEndSignData5 = some bittt_node_rmpppmmmpEndFacts5 := by
  decide +kernel

def bittt_node_rmpppmmmpEndSignData6 : List SignStep := (bittt_node_rmpppmmmpEnd.signs.drop 40).take 5
def bittt_node_rmpppmmmpEndFacts6 : List SFact := bittt_node_rmpppmmmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmpEndFacts5
theorem bittt_node_rmpppmmmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts5 bittt_node_rmpppmmmpEndSignData6 = some bittt_node_rmpppmmmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts0 bittt_node_rmpppmmmpEnd.signs = some bittt_node_rmpppmmmpEndFacts6 := by
  let chunks := bittt_node_rmpppmmmpEndSignData1 ++ (bittt_node_rmpppmmmpEndSignData2 ++ (bittt_node_rmpppmmmpEndSignData3 ++ (bittt_node_rmpppmmmpEndSignData4 ++ (bittt_node_rmpppmmmpEndSignData5 ++ (bittt_node_rmpppmmmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts0 steps = some bittt_node_rmpppmmmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmpEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmpEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmpEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmpEndSigns4_checked (replaySigns_compose bittt_node_rmpppmmmpEndSigns5_checked (bittt_node_rmpppmmmpEndSigns6_checked))))))

theorem bittt_node_rmpppmmmpEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndSeeds3_checked :
    (listSlice bittt_node_rmpppmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndSeeds4_checked :
    (listSlice bittt_node_rmpppmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndSeeds5_checked :
    (listSlice bittt_node_rmpppmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndSeeds6_checked :
    (listSlice bittt_node_rmpppmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndSeeds7_checked :
    (listSlice bittt_node_rmpppmmmpEnd.area.seeds (56,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndSeeds_checked : bittt_node_rmpppmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmpEndSeeds0_checked, bittt_node_rmpppmmmpEndSeeds1_checked, bittt_node_rmpppmmmpEndSeeds2_checked, bittt_node_rmpppmmmpEndSeeds3_checked, bittt_node_rmpppmmmpEndSeeds4_checked, bittt_node_rmpppmmmpEndSeeds5_checked, bittt_node_rmpppmmmpEndSeeds6_checked, bittt_node_rmpppmmmpEndSeeds7_checked]

def bittt_node_rmpppmmmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (15544559) 100000000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (58183919) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (38166227471) 250000000000))⟩,
    ⟨28, true, ((mkRat (96075707107) 250000000000))⟩,
    ⟨34, true, ((mkRat (451281033429) 500000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (418119373449) 1000000000000))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (5499604321) 10000000000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (344584969) 400000000))⟩,
    ⟨13, false, ((mkRat (18563) 20000))⟩,
    ⟨18, false, ((mkRat (16358068297) 20000000000))⟩,
    ⟨24, false, ((mkRat (18563) 20000))⟩,
    ⟨28, false, ((mkRat (18563) 20000))⟩,
    ⟨29, false, ((mkRat (16067891481) 20000000000))⟩,
    ⟨34, false, ((mkRat (154714879) 156250000))⟩,
    ⟨35, false, ((mkRat (1308159017) 2500000000))⟩,
    ⟨38, false, ((mkRat (5777045203) 6250000000))⟩,
    ⟨48, false, ((mkRat (5038509809) 6250000000))⟩,
    ⟨123, false, ((mkRat (326205666287) 500000000000))⟩,
    ⟨127, false, ((mkRat (22606669191) 25000000000))⟩,
    ⟨128, false, ((mkRat (447789943) 500000000))⟩,
    ⟨137, false, ((mkRat (78197) 100000))⟩,
    ⟨138, false, ((mkRat (2594436121) 3125000000))⟩,
    ⟨235, false, ((mkRat (377745342619) 1000000000000))⟩,
    ⟨248, false, ((mkRat (782099) 1000000))⟩,
    ⟨347, false, ((mkRat (880576417) 1250000000))⟩,
    ⟨348, false, ((mkRat (8807216839) 12500000000))⟩,
    ⟨12, true, ((mkRat (40111) 100000))⟩,
    ⟨19, false, ((mkRat (27869) 62500))⟩,
    ⟨89, false, ((mkRat (61521) 125000))⟩,
    ⟨49, false, ((mkRat (217081) 500000))⟩,
    ⟨15, true, ((mkRat (35023) 200000))⟩,
    ⟨135, true, ((mkRat (26327) 200000))⟩,
    ⟨134, true, ((mkRat (8207) 50000))⟩,
    ⟨345, true, ((mkRat (88673) 500000))⟩,
    ⟨139, true, ((mkRat (7209) 40000))⟩,
    ⟨136, true, ((mkRat (7337) 50000))⟩,
    ⟨359, true, ((mkRat (152601) 1000000))⟩,
    ⟨346, true, ((mkRat (47983) 250000))⟩,
    ⟨369, true, ((mkRat (75233) 500000))⟩,
    ⟨134, true, ((mkRat (42651) 200000))⟩,
    ⟨49, true, ((mkRat (210771) 1000000))⟩,
    ⟨348, true, ((mkRat (42749) 125000))⟩,
    ⟨138, true, ((mkRat (68529) 200000))⟩,
    ⟨489, true, ((mkRat (22127) 200000))⟩,
    ⟨139, true, ((mkRat (12407) 62500))⟩,
    ⟨389, true, ((mkRat (33619) 125000))⟩,
    ⟨19, true, ((mkRat (118039) 500000))⟩,
    ⟨139, true, ((mkRat (202099) 1000000))⟩,
    ⟨135, true, ((mkRat (194617) 1000000))⟩,
    ⟨56, true, ((mkRat (22041) 200000))⟩,
    ⟨589, true, ((mkRat (28271) 250000))⟩,
    ⟨159, true, ((mkRat (7691) 62500))⟩,
    ⟨49, true, ((mkRat (51317) 200000))⟩,
    ⟨245, true, ((mkRat (38367) 250000))⟩,
    ⟨259, true, ((mkRat (194199) 1000000))⟩,
    ⟨19, true, ((mkRat (295181) 1000000))⟩,
    ⟨348, true, ((mkRat (466419) 1000000))⟩,
    ⟨249, true, ((mkRat (109203) 1000000))⟩,
    ⟨16, false, ((mkRat (68841) 100000))⟩,
    ⟨89, false, ((mkRat (429723) 1000000))⟩,
    ⟨29, true, ((mkRat (439863) 1000000))⟩,
    ⟨38, true, ((mkRat (562819) 1000000))⟩,
    ⟨35, true, ((mkRat (59241) 200000))⟩,
    ⟨89, true, ((mkRat (74771) 250000))⟩,
    ⟨138, true, ((mkRat (564051) 1000000))⟩,
    ⟨158, true, ((mkRat (16457) 50000))⟩,
    ⟨389, false, ((mkRat (500943) 1000000))⟩,
    ⟨459, true, ((mkRat (1273) 10000))⟩,
    ⟨345, true, ((mkRat (291347) 1000000))⟩,
    ⟨359, true, ((mkRat (232159) 1000000))⟩,
    ⟨15, false, ((mkRat (98941) 250000))⟩,
    ⟨19, false, ((mkRat (21291) 50000))⟩,
    ⟨29, false, ((mkRat (798229) 1000000))⟩,
    ⟨39, false, ((mkRat (164247) 200000))⟩,
    ⟨49, false, ((mkRat (385699) 1000000))⟩,
    ⟨139, false, ((mkRat (8833) 25000))⟩,
    ⟨289, true, ((mkRat (122401) 500000))⟩,
    ⟨389, true, ((mkRat (67563) 250000))⟩,
    ⟨489, true, ((mkRat (56459) 500000))⟩,
    ⟨35, false, ((mkRat (128731) 250000))⟩,
    ⟨16, false, ((mkRat (166091) 250000))⟩,
    ⟨136, true, ((mkRat (40123) 250000))⟩,
    ⟨145, true, ((mkRat (53309) 500000))⟩,
    ⟨589, true, ((mkRat (115153) 1000000))⟩,
    ⟨15, true, ((mkRat (214077) 1000000))⟩,
    ⟨25, true, ((mkRat (44591) 250000))⟩,
    ⟨45, true, ((mkRat (51431) 250000))⟩,
    ⟨135, false, ((mkRat (90151) 250000))⟩,
    ⟨358, false, ((mkRat (316329) 500000))⟩,
    ⟨56, true, ((mkRat (116837) 1000000))⟩,
    ⟨29, false, ((mkRat (397073) 500000))⟩,
    ⟨35, false, ((mkRat (98621) 200000))⟩,
    ⟨35, true, ((mkRat (302837) 1000000))⟩,
    ⟨89, true, ((mkRat (301153) 1000000))⟩,
    ⟨123, true, ((mkRat (86623) 250000))⟩,
    ⟨138, true, ((mkRat (565351) 1000000))⟩,
    ⟨348, true, ((mkRat (47617) 100000))⟩,
    ⟨346, true, ((mkRat (56293) 250000))⟩,
    ⟨359, true, ((mkRat (58161) 250000))⟩,
    ⟨369, true, ((mkRat (34953) 200000))⟩,
    ⟨238, true, ((mkRat (21689) 200000))⟩,
    ⟨134, true, ((mkRat (4801) 20000))⟩,
    ⟨25, true, ((mkRat (243733) 1000000))⟩,
    ⟨56, true, ((mkRat (33641) 250000))⟩,
    ⟨139, true, ((mkRat (238511) 1000000))⟩,
    ⟨49, true, ((mkRat (260369) 1000000))⟩,
    ⟨389, true, ((mkRat (320253) 1000000))⟩,
    ⟨489, true, ((mkRat (122637) 1000000))⟩,
    ⟨135, true, ((mkRat (14097) 62500))⟩,
    ⟨589, true, ((mkRat (15373) 100000))⟩,
    ⟨159, true, ((mkRat (154143) 1000000))⟩,
    ⟨245, true, ((mkRat (181429) 1000000))⟩,
    ⟨258, true, ((mkRat (415881) 1000000))⟩,
    ⟨19, true, ((mkRat (313339) 1000000))⟩,
    ⟨348, true, ((mkRat (518463) 1000000))⟩,
    ⟨249, true, ((mkRat (137037) 1000000))⟩,
    ⟨12, true, ((mkRat (55081) 100000))⟩,
    ⟨13, true, ((mkRat (371233) 500000))⟩,
    ⟨18, true, ((mkRat (176873) 250000))⟩,
    ⟨89, false, ((mkRat (82313) 200000))⟩,
    ⟨38, true, ((mkRat (614863) 1000000))⟩,
    ⟨35, true, ((mkRat (80141) 250000))⟩,
    ⟨89, true, ((mkRat (33973) 100000))⟩,
    ⟨138, true, ((mkRat (162941) 250000))⟩,
    ⟨158, true, ((mkRat (400873) 1000000))⟩,
    ⟨289, false, ((mkRat (20897) 40000))⟩,
    ⟨348, true, ((mkRat (53589) 100000))⟩,
    ⟨389, false, ((mkRat (488941) 1000000))⟩,
    ⟨459, true, ((mkRat (16709) 125000))⟩,
    ⟨345, true, ((mkRat (5047) 15625))⟩,
    ⟨359, true, ((mkRat (6509) 25000))⟩,
    ⟨19, false, ((mkRat (192587) 500000))⟩,
    ⟨39, false, ((mkRat (16423) 20000))⟩,
    ⟨49, false, ((mkRat (68203) 200000))⟩,
    ⟨129, false, ((mkRat (89781) 250000))⟩,
    ⟨139, false, ((mkRat (38319) 125000))⟩,
    ⟨189, false, ((mkRat (32967) 200000))⟩,
    ⟨389, true, ((mkRat (170317) 500000))⟩,
    ⟨35, false, ((mkRat (115361) 250000))⟩,
    ⟨136, true, ((mkRat (39019) 200000))⟩,
    ⟨145, true, ((mkRat (54827) 500000))⟩,
    ⟨489, false, ((mkRat (206063) 1000000))⟩,
    ⟨15, true, ((mkRat (230673) 1000000))⟩,
    ⟨135, false, ((mkRat (76879) 250000))⟩,
    ⟨158, false, ((mkRat (485513) 1000000))⟩,
    ⟨159, false, ((mkRat (190087) 1000000))⟩,
    ⟨258, false, ((mkRat (626739) 1000000))⟩,
    ⟨345, false, ((mkRat (200287) 500000))⟩,
    ⟨358, false, ((mkRat (308539) 500000))⟩,
    ⟨458, false, ((mkRat (244197) 500000))⟩,
    ⟨56, true, ((mkRat (8683) 62500))⟩,
    ⟨159, true, ((mkRat (84133) 500000))⟩,
    ⟨13, true, ((mkRat (776789) 1000000))⟩,
    ⟨18, true, ((mkRat (746069) 1000000))⟩,
    ⟨35, true, ((mkRat (5077) 15625))⟩,
    ⟨48, true, ((mkRat (45171) 62500))⟩,
    ⟨123, true, ((mkRat (76219) 200000))⟩,
    ⟨138, true, ((mkRat (134429) 200000))⟩,
    ⟨158, true, ((mkRat (103749) 250000))⟩,
    ⟨589, false, ((mkRat (224247) 1000000))⟩,
    ⟨348, true, ((mkRat (556271) 1000000))⟩,
    ⟨15, true, ((mkRat (23939) 100000))⟩,
    ⟨128, true, ((mkRat (717563) 1000000))⟩,
    ⟨135, true, ((mkRat (24639) 100000))⟩,
    ⟨123, false, ((mkRat (513007) 1000000))⟩,
    ⟨134, true, ((mkRat (129067) 500000))⟩,
    ⟨238, true, ((mkRat (3531) 31250))⟩,
    ⟨345, true, ((mkRat (65993) 200000))⟩,
    ⟨139, true, ((mkRat (6347) 25000))⟩,
    ⟨359, true, ((mkRat (27311) 100000))⟩,
    ⟨358, true, ((mkRat (52477) 125000))⟩,
    ⟨238, true, ((mkRat (62631) 500000))⟩,
    ⟨234, true, ((mkRat (318487) 1000000))⟩,
    ⟨134, true, ((mkRat (16969) 62500))⟩,
    ⟨25, true, ((mkRat (315457) 1000000))⟩,
    ⟨15, true, ((mkRat (241891) 1000000))⟩,
    ⟨135, true, ((mkRat (49407) 200000))⟩,
    ⟨259, true, ((mkRat (235257) 1000000))⟩,
    ⟨245, true, ((mkRat (201109) 1000000))⟩,
    ⟨139, true, ((mkRat (68679) 250000))⟩,
    ⟨49, true, ((mkRat (191) 625))⟩,
    ⟨45, true, ((mkRat (10173) 40000))⟩,
    ⟨15, true, ((mkRat (241903) 1000000))⟩,
    ⟨159, true, ((mkRat (87909) 500000))⟩,
    ⟨19, true, ((mkRat (81579) 250000))⟩,
    ⟨345, true, ((mkRat (191007) 500000))⟩,
    ⟨245, false, ((mkRat (225371) 1000000))⟩,
    ⟨259, true, ((mkRat (260997) 1000000))⟩,
    ⟨19, true, ((mkRat (181991) 500000))⟩,
    ⟨245, true, ((mkRat (212971) 1000000))⟩,
    ⟨259, true, ((mkRat (53001) 200000))⟩,
    ⟨159, true, ((mkRat (94323) 500000))⟩,
    ⟨345, false, ((mkRat (385933) 1000000))⟩,
    ⟨125, false, ((mkRat (70609) 1000000))⟩]
theorem bittt_node_rmpppmmmpEndRecords_eq : bittt_node_rmpppmmmpEndRecords = bittt_node_rmpppmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmpEndArea0_checked :
    bittt_node_rmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 bittt_node_rmpppmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndArea1_checked :
    bittt_node_rmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 bittt_node_rmpppmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndArea2_checked :
    bittt_node_rmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 bittt_node_rmpppmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndArea3_checked :
    bittt_node_rmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 bittt_node_rmpppmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndArea4_checked :
    bittt_node_rmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 bittt_node_rmpppmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndArea5_checked :
    bittt_node_rmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 bittt_node_rmpppmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndArea6_checked :
    bittt_node_rmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 bittt_node_rmpppmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndArea7_checked :
    bittt_node_rmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 bittt_node_rmpppmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndArea8_checked :
    bittt_node_rmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 bittt_node_rmpppmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndArea9_checked :
    bittt_node_rmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 bittt_node_rmpppmmmpEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndArea10_checked :
    bittt_node_rmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 bittt_node_rmpppmmmpEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndArea11_checked :
    bittt_node_rmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 bittt_node_rmpppmmmpEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndArea12_checked :
    bittt_node_rmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 bittt_node_rmpppmmmpEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndArea13_checked :
    bittt_node_rmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 bittt_node_rmpppmmmpEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmpEndArea_checked :
    bittt_node_rmpppmmmpEnd.area.check .bittt bittt_node_rmpppmmmpEndInput bittt_node_rmpppmmmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12)] bittt_node_rmpppmmmpEndRecords_eq (by decide +kernel) bittt_node_rmpppmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmpEndArea0_checked, bittt_node_rmpppmmmpEndArea1_checked, bittt_node_rmpppmmmpEndArea2_checked, bittt_node_rmpppmmmpEndArea3_checked, bittt_node_rmpppmmmpEndArea4_checked, bittt_node_rmpppmmmpEndArea5_checked, bittt_node_rmpppmmmpEndArea6_checked, bittt_node_rmpppmmmpEndArea7_checked, bittt_node_rmpppmmmpEndArea8_checked, bittt_node_rmpppmmmpEndArea9_checked, bittt_node_rmpppmmmpEndArea10_checked, bittt_node_rmpppmmmpEndArea11_checked, bittt_node_rmpppmmmpEndArea12_checked, bittt_node_rmpppmmmpEndArea13_checked]

theorem bittt_node_rmpppmmmpEnd_checked : bittt_node_rmpppmmmpEnd.check .bittt bittt_node_rmpppmmmpEndInput (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmpppmmmpEndSigns_checked bittt_node_rmpppmmmpEndArea_checked
  rw [← bittt_node_rmpppmmmpEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmmp : Branch :=
  .refine bittt_node_rmpppmmmpStage0 (.area bittt_node_rmpppmmmpEnd)

theorem bittt_node_rmpppmmmp_checked : bittt_node_rmpppmmmp.check .bittt [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  change bittt_node_rmpppmmmpStage0.check .bittt bittt_node_rmpppmmmpStage0Input (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) && (bittt_node_rmpppmmmpEnd.check .bittt bittt_node_rmpppmmmpEndInput (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true
  rw [bittt_node_rmpppmmmpStage0_checked, bittt_node_rmpppmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
