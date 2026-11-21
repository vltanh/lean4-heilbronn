module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpppmmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (1504201609) 45350000000)),
    .box (0, 3, 9) true ((mkRat (1528685423) 113375000000)),
    .box (0, 4, 5) false ((mkRat (17463743057) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-4344731661) 56687500000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), false)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 7, 8, 9⟩ ((6, 8, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 6) true .box, ((mkRat (907) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (480833537) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 3, 7) 5), [43, 4, 10], ⟨areaIndex (3, 5, 7), false, ((mkRat (12801) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 29, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (12801) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [3, 14, 5, 8, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (28239) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [5, 11, 4, 15, 49], ⟨areaIndex (0, 5, 7), true, ((mkRat (7147) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 11, 4, 16, 49], ⟨areaIndex (0, 5, 8), true, ((mkRat (7147) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 7, 30, 5, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (18819) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 50, 36, 5, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (63431) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [22, 12, 31, 6, 23, 52, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (122419) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [54, 25, 37, 3, 15, 24, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (80811) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 7), [4, 33, 51, 23, 5, 31, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (130967) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [53, 8, 15, 24, 7, 36, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (47301) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [55, 4, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (308419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [53, 43, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (127791) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [34, 57, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (316967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [35, 57, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (316967) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 55, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (308419) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 30, 58], ⟨areaIndex (3, 4, 8), true, ((mkRat (140301) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [41, 21, 9, 2, 7, 20, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (112071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [42, 23, 57, 59, 39, 40], ⟨areaIndex (0, 2, 6), false, ((mkRat (827243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [42, 23, 57, 59, 54, 28, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (6011) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 53, 15, 7, 61, 64, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (139633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [43, 53, 15, 7, 12, 26, 67], ⟨areaIndex (6, 8, 9), true, ((mkRat (115013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [60, 65, 11, 4, 3, 62], ⟨areaIndex (0, 4, 5), true, ((mkRat (168113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [60, 65, 11, 4, 6, 56], ⟨areaIndex (0, 5, 8), true, ((mkRat (24907) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [60, 65, 11, 4, 42, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (689233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [72, 31, 55, 23, 3, 70], ⟨areaIndex (0, 4, 6), true, ((mkRat (27153) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [47, 68, 30, 25, 42, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (168213) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [65, 4, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (298071) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [34, 73, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (64353) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [35, 73, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (64353) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 30, 68], ⟨areaIndex (3, 4, 8), true, ((mkRat (325633) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 69], ⟨areaIndex (3, 6, 8), true, ((mkRat (301013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 11, 4, 77, 60], ⟨areaIndex (0, 4, 5), true, ((mkRat (42203) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [3, 54, 5, 76, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (342761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 75, 30, 5, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (4797) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [23, 80, 31, 3, 72], ⟨areaIndex (0, 4, 6), true, ((mkRat (135859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 81, 36, 5, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (67353) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [63, 12, 31, 6, 23, 71, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (63439) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [84, 25, 37, 3, 15, 78, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (168701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [85, 4, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (156439) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [82, 43, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (63711) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [34, 83, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (321859) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [35, 83, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (321859) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 85, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (156439) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [66, 21, 9, 2, 75, 20, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (58027) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [42, 23, 83, 87, 39, 40], ⟨areaIndex (0, 2, 6), false, ((mkRat (412147) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [42, 23, 83, 87, 84, 28, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (6057) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 82, 15, 75, 89, 78, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (145771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [43, 82, 15, 75, 12, 79, 94], ⟨areaIndex (6, 8, 9), true, ((mkRat (11783) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [88, 92, 11, 4, 3, 90], ⟨areaIndex (0, 4, 5), true, ((mkRat (84657) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [88, 92, 11, 4, 6, 86], ⟨areaIndex (0, 5, 8), true, ((mkRat (125929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [88, 92, 11, 4, 42, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (344179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [74, 35, 13, 83, 84, 36, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (97611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [99, 31, 85, 23, 3, 97], ⟨areaIndex (0, 4, 6), true, ((mkRat (136099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [92, 4, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (151027) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [34, 101, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (322099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [35, 101, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (322099) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 30, 95], ⟨areaIndex (3, 4, 8), true, ((mkRat (331771) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 96], ⟨areaIndex (3, 6, 8), true, ((mkRat (30383) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 11, 4, 104, 88], ⟨areaIndex (0, 4, 5), true, ((mkRat (169349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [3, 84, 5, 103, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (174919) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 102, 30, 5, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (3853) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [23, 107, 31, 3, 99], ⟨areaIndex (0, 4, 6), true, ((mkRat (17013) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 108, 36, 5, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (67813) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [91, 12, 31, 6, 23, 98, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (7971) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [111, 25, 37, 3, 15, 105, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (84809) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [112, 4, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (4899) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [109, 43, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (25469) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [34, 110, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (40263) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [35, 110, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (40263) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 112, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (4899) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [93, 21, 9, 2, 102, 20, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (58293) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [42, 23, 110, 114, 39, 40], ⟨areaIndex (0, 2, 6), false, ((mkRat (824147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 109, 15, 102, 116, 105, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (146597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [43, 109, 15, 102, 12, 106, 100], ⟨areaIndex (6, 8, 9), true, ((mkRat (59211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [115, 119, 11, 4, 3, 117], ⟨areaIndex (0, 4, 5), true, ((mkRat (169453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [115, 119, 11, 4, 6, 113], ⟨areaIndex (0, 5, 8), true, ((mkRat (126139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [115, 119, 11, 4, 42, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (27527) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [74, 35, 13, 110, 111, 36, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (97713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [125, 31, 112, 23, 3, 123], ⟨areaIndex (0, 4, 6), true, ((mkRat (68077) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [119, 4, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (151293) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [34, 127, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (161077) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [35, 127, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (161077) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 30, 121], ⟨areaIndex (3, 4, 8), true, ((mkRat (332597) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 122], ⟨areaIndex (3, 6, 8), true, ((mkRat (152211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 11, 4, 130, 115], ⟨areaIndex (0, 4, 5), true, ((mkRat (8473) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [3, 111, 5, 129, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (350679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 128, 30, 5, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (12047) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [23, 133, 31, 3, 125], ⟨areaIndex (0, 4, 6), true, ((mkRat (27231) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 134, 36, 5, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (27147) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [118, 12, 31, 6, 23, 124, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (63817) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [137, 25, 37, 3, 15, 131, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (169739) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [138, 4, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (156817) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [135, 43, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (318337) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [34, 136, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (64431) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [35, 136, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (64431) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 138, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (156817) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [120, 21, 9, 2, 128, 20, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (2333) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [42, 23, 136, 140, 39, 40], ⟨areaIndex (0, 2, 6), false, ((mkRat (206029) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 135, 15, 128, 142, 131, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (14671) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [43, 135, 15, 128, 12, 132, 126], ⟨areaIndex (6, 8, 9), true, ((mkRat (118529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [141, 145, 11, 4, 3, 143], ⟨areaIndex (0, 4, 5), true, ((mkRat (84737) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [141, 145, 11, 4, 6, 139], ⟨areaIndex (0, 5, 8), true, ((mkRat (126167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [141, 145, 11, 4, 42, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (13763) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [74, 35, 13, 136, 137, 36, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (3909) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [151, 31, 138, 23, 3, 149], ⟨areaIndex (0, 4, 6), true, ((mkRat (68081) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [145, 4, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (6053) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [34, 153, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (161081) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [35, 153, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (161081) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 30, 147], ⟨areaIndex (3, 4, 8), true, ((mkRat (33271) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 148], ⟨areaIndex (3, 6, 8), true, ((mkRat (304529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [3, 137, 5, 155, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (17539) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 154, 30, 5, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (96383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [157, 0, 18, 3, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (13181) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 159, 36, 5, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (33937) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [144, 12, 31, 6, 23, 150, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (3989) 31250))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [161, 2, 3, 17, 0, 19, 38], ⟨areaIndex (2, 4, 5), true, ((mkRat (49423) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [162, 25, 37, 3, 15, 157, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (33951) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 37, 157, 15, 155, 160, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (14551) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [163, 4, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (19603) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [160, 43, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (636667) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 163, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (19603) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 160, 166], ⟨areaIndex (3, 4, 7), true, ((mkRat (334893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [146, 21, 9, 2, 154, 20, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (58329) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [42, 23, 153, 167, 39, 40], ⟨areaIndex (0, 2, 6), false, ((mkRat (51507) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 160, 15, 154, 155, 157, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (73363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [43, 160, 15, 154, 12, 158, 152], ⟨areaIndex (6, 8, 9), true, ((mkRat (23709) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [168, 171, 11, 4, 3, 156], ⟨areaIndex (0, 4, 5), true, ((mkRat (42369) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [168, 171, 11, 4, 5, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (114959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [168, 171, 11, 4, 6, 165], ⟨areaIndex (0, 5, 8), true, ((mkRat (126171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [168, 171, 11, 4, 42, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (688147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [45, 34, 12, 153, 15, 166, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (98911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [74, 35, 13, 153, 162, 36, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (48863) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [178, 31, 163, 23, 3, 175], ⟨areaIndex (0, 4, 6), true, ((mkRat (136163) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [171, 4, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (151329) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [34, 181, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (322163) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [35, 181, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (322163) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 30, 173], ⟨areaIndex (3, 4, 8), true, ((mkRat (166363) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [160, 27, 179], ⟨areaIndex (3, 6, 7), true, ((mkRat (144147) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 174], ⟨areaIndex (3, 6, 8), true, ((mkRat (60909) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 11, 4, 184, 168], ⟨areaIndex (0, 4, 5), true, ((mkRat (169477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [3, 162, 5, 183, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (43849) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [169, 12, 31, 6, 23, 177, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (2553) 20000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [170, 2, 189, 19, 5, 164, 42], ⟨areaIndex (2, 5, 7), true, ((mkRat (66761) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 37, 185, 15, 183, 160, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (145511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [164, 2, 188], ⟨areaIndex (0, 2, 4), true, ((mkRat (361323) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [191, 2, 176], ⟨areaIndex (0, 2, 7), true, ((mkRat (341481) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 190, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (6273) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 160, 192], ⟨areaIndex (3, 4, 7), true, ((mkRat (167447) 500000))⟩⟩,
    ⟨.relation (.contact 0), [193], ⟨areaIndex (0, 1, 3), true, ((mkRat (361323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [172, 21, 9, 2, 182, 20, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (116659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [42, 195, 188, 4, 5, 196], ⟨areaIndex (3, 5, 7), true, ((mkRat (250989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 160, 15, 182, 183, 185, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (146727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [43, 160, 15, 182, 12, 187, 180], ⟨areaIndex (6, 8, 9), true, ((mkRat (29637) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [198, 4, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (302659) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 30, 200], ⟨areaIndex (3, 4, 8), true, ((mkRat (332727) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 201], ⟨areaIndex (3, 6, 8), true, ((mkRat (76137) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [195, 12, 31, 6, 23, 177, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (127651) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [205, 4, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (313651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 160, 15, 202, 183, 203, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (18341) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [168, 198, 11, 4, 12, 204, 201], ⟨areaIndex (5, 6, 8), true, ((mkRat (127633) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 30, 207], ⟨areaIndex (3, 4, 8), true, ((mkRat (41591) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [31, 34, 208], ⟨areaIndex (4, 5, 8), true, ((mkRat (313633) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 194 (0, 2, 7) true, [((mkRat (-341481) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 5 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 6 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 197 (0, 1, 3) false, [((mkRat (-361323) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 209 (3, 4, 8) false, [((mkRat (-166591) 125000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 36 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 18 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 199 (3, 5, 7) false, [((mkRat (-250989) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 210 (4, 5, 8) true, [((mkRat (-313633) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 186 (3, 6, 7) false, [((mkRat (-144147) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 34 (4, 6, 8) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 160 (3, 7, 9) true, [((mkRat (-96383) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 207 (4, 8, 9) false, [((mkRat (-18341) 125000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 192 (4, 7, 9) false, [((mkRat (-145511) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 30 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 31 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 176 (0, 5, 7) true, [((mkRat (-114959) 1000000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 206 (0, 3, 6) true, [((mkRat (-313651) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 202 (0, 3, 9) true, [((mkRat (-302659) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 204 (3, 6, 8) false, [((mkRat (-76137) 250000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 32 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.top .extremeSum, [((mkRat (-17029) 10000), []), (1, [8]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 28 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 4 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (2, 3, 4, 5) [6] false), [((mkRat (551) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 3]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩],
    [⟨0, 1, true, ((mkRat (48387) 125000))⟩,
    ⟨1, 2, false, ((mkRat (311863) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (75011) 100000))⟩,
    ⟨2, 11, true, ((mkRat (183083) 250000))⟩,
    ⟨3, 0, true, ((mkRat (361323) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (114961) 250000))⟩,
    ⟨5, 10, true, ((mkRat (465163) 1000000))⟩,
    ⟨5, 11, true, ((mkRat (39791) 50000))⟩,
    ⟨6, 0, false, ((mkRat (488709) 500000))⟩,
    ⟨7, 4, false, ((mkRat (79253) 100000))⟩,
    ⟨8, 4, false, ((mkRat (700449) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (602571) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (634683) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (222371) 250000))⟩,
    ⟨12, 12, false, ((mkRat (877867) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (81407) 100000))⟩,
    ⟨14, 13, false, ((mkRat (796997) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (34607) 40000))⟩,
    ⟨16, 6, true, ((mkRat (52083) 250000))⟩,
    ⟨17, 4, true, ((mkRat (205401) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (13321) 40000))⟩,
    ⟨19, 13, true, ((mkRat (341781) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (633039) 1000000))⟩,
    ⟨21, 12, true, ((mkRat (432039) 1000000))⟩,
    ⟨22, 0, true, ((mkRat (48387) 125000))⟩,
    ⟨22, 1, false, ((mkRat (488709) 500000))⟩,
    ⟨23, 11, true, ((mkRat (867957) 1000000))⟩,
    ⟨24, 8, true, ((mkRat (7029) 10000))⟩,
    ⟨25, 2, true, ((mkRat (23787) 250000))⟩,
    ⟨1, 2, false, ((mkRat (267691) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (760879) 1000000))⟩,
    ⟨26, 3, true, ((mkRat (23787) 250000))⟩,
    ⟨27, 10, false, ((mkRat (110229) 125000))⟩,
    ⟨5, 9, false, ((mkRat (881783) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (60509) 125000))⟩,
    ⟨6, 0, false, ((mkRat (18337) 20000))⟩,
    ⟨8, 4, false, ((mkRat (340467) 500000))⟩,
    ⟨9, 5, false, ((mkRat (601323) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (881783) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (397587) 500000))⟩,
    ⟨15, 12, false, ((mkRat (865013) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (107129) 500000))⟩,
    ⟨28, 5, true, ((mkRat (112543) 1000000))⟩,
    ⟨17, 4, true, ((mkRat (220083) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (334037) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (171883) 500000))⟩,
    ⟨20, 6, false, ((mkRat (632231) 1000000))⟩,
    ⟨21, 12, true, ((mkRat (109591) 250000))⟩,
    ⟨22, 1, false, ((mkRat (18337) 20000))⟩,
    ⟨29, 3, false, ((mkRat (401003) 1000000))⟩,
    ⟨30, 4, false, ((mkRat (339243) 500000))⟩,
    ⟨31, 10, false, ((mkRat (35271) 40000))⟩,
    ⟨23, 11, true, ((mkRat (175821) 200000))⟩,
    ⟨32, 8, true, ((mkRat (351879) 500000))⟩,
    ⟨25, 2, true, ((mkRat (50717) 500000))⟩,
    ⟨0, 1, true, ((mkRat (387261) 1000000))⟩,
    ⟨1, 2, false, ((mkRat (266829) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (95673) 125000))⟩,
    ⟨26, 3, true, ((mkRat (50717) 500000))⟩,
    ⟨27, 10, false, ((mkRat (880823) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (220169) 250000))⟩,
    ⟨5, 10, true, ((mkRat (248913) 500000))⟩,
    ⟨6, 0, false, ((mkRat (453607) 500000))⟩,
    ⟨7, 5, false, ((mkRat (58801) 100000))⟩,
    ⟨8, 4, false, ((mkRat (677907) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (630033) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (220169) 250000))⟩,
    ⟨14, 13, false, ((mkRat (793321) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (432181) 500000))⟩,
    ⟨16, 6, true, ((mkRat (11109) 50000))⟩,
    ⟨28, 5, true, ((mkRat (115323) 1000000))⟩,
    ⟨17, 4, true, ((mkRat (22269) 100000))⟩,
    ⟨18, 7, true, ((mkRat (336187) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (86781) 250000))⟩,
    ⟨20, 6, false, ((mkRat (314969) 500000))⟩,
    ⟨21, 12, true, ((mkRat (445131) 1000000))⟩,
    ⟨22, 0, true, ((mkRat (387261) 1000000))⟩,
    ⟨22, 1, false, ((mkRat (453607) 500000))⟩,
    ⟨29, 3, false, ((mkRat (396813) 1000000))⟩,
    ⟨30, 4, false, ((mkRat (673081) 1000000))⟩,
    ⟨31, 10, false, ((mkRat (440327) 500000))⟩,
    ⟨23, 9, false, ((mkRat (17613) 20000))⟩,
    ⟨23, 11, true, ((mkRat (442367) 500000))⟩,
    ⟨32, 8, true, ((mkRat (88657) 125000))⟩],
    [((mkRat (387261) 1000000), (mkRat (453607) 500000)), ((mkRat (387261) 1000000), (mkRat (453607) 500000)), ((mkRat (50717) 500000), (mkRat (266829) 1000000)), ((mkRat (50717) 500000), (mkRat (396813) 1000000)), ((mkRat (22269) 100000), (mkRat (673081) 1000000)), ((mkRat (115323) 1000000), (mkRat (58801) 100000)), ((mkRat (11109) 50000), (mkRat (314969) 500000)), ((mkRat (336187) 1000000), (mkRat (220169) 250000)), ((mkRat (88657) 125000), 1), ((mkRat (95673) 125000), (mkRat (17613) 20000)), ((mkRat (248913) 500000), (mkRat (440327) 500000)), ((mkRat (442367) 500000), 1), ((mkRat (445131) 1000000), (mkRat (432181) 500000)), ((mkRat (86781) 250000), (mkRat (793321) 1000000))]⟩⟩

def bittt_node_rpmpmmpppmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-84050636699) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-58243575951) 500000000000)),
    .box (0, 4, 5) false ((mkRat (1064001213) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-130330914027) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (16502036869) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-2932459119) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-31953249241) 500000000000)),
    .box (4, 6, 7) true ((mkRat (6433467767) 125000000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), false)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (34467900597) 50000000000)),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 7, 8, 9⟩ ((6, 8, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (894118784023) 1000000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (7196052631) 20000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (15774281209) 100000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (453607) 500000))),
    (.cap (0, 2, 4) true .box, ((mkRat (453607) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427785911) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (50544207931) 62500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (237375879379) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (197727972861) 250000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (103643978023) 125000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (353019645203) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (21880531383) 31250000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (34467900597) 50000000000)))], #[⟨.relation (.fan (0, 3, 7) 9), [41, 29, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (155677) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 12, 4, 10, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (87601) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [5, 12, 4, 15, 48], ⟨areaIndex (0, 5, 7), true, ((mkRat (3673) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 12, 4, 16, 48], ⟨areaIndex (0, 5, 8), true, ((mkRat (3673) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [24, 5, 28, 3, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (145749) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 7, 30, 5, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (95301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [23, 49, 31, 3, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (140851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 8, 35, 5, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (139969) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [22, 13, 31, 6, 23, 51, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (128231) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [18, 2, 3, 17, 0, 20, 38], ⟨areaIndex (2, 4, 5), true, ((mkRat (117361) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [55, 25, 37, 3, 15, 24, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (21801) 125000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [53, 9, 15, 24, 7, 35, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (97047) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 37, 24, 15, 9, 53, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (28581) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [52, 3, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (376909) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 3, 48], ⟨areaIndex (0, 4, 9), true, ((mkRat (36441) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [56, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (314231) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [53, 41, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (620407) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [33, 54, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (326851) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 56, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (314231) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 53, 60], ⟨areaIndex (3, 4, 7), true, ((mkRat (165603) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 30, 59], ⟨areaIndex (3, 4, 8), true, ((mkRat (283047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [39, 57, 49, 2, 7, 21, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (117061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [40, 66, 49, 4, 5, 67], ⟨areaIndex (3, 5, 7), true, ((mkRat (50293) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [40, 23, 54, 63, 55, 28, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (97413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [41, 70, 50, 4, 42, 28], ⟨areaIndex (3, 5, 8), false, ((mkRat (691619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 53, 15, 7, 65, 68, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (35603) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [41, 53, 15, 7, 13, 26, 71], ⟨areaIndex (6, 8, 9), true, ((mkRat (14489) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [64, 69, 12, 4, 3, 62], ⟨areaIndex (0, 4, 5), true, ((mkRat (37731) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [64, 69, 12, 4, 5, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (29493) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [64, 69, 12, 4, 6, 58], ⟨areaIndex (0, 5, 8), true, ((mkRat (5207) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [64, 69, 12, 4, 40, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (169763) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [43, 33, 13, 54, 12, 32, 36], ⟨areaIndex (5, 6, 9), true, ((mkRat (11487) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [44, 34, 14, 54, 55, 35, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (24567) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [78, 31, 56, 23, 3, 75], ⟨areaIndex (0, 4, 6), true, ((mkRat (148291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [72, 36, 30, 69, 63, 11, 13], ⟨areaIndex (0, 6, 9), true, ((mkRat (30687) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [69, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (303061) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [33, 81, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (334291) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 30, 73], ⟨areaIndex (3, 4, 8), true, ((mkRat (82103) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 74], ⟨areaIndex (3, 6, 8), true, ((mkRat (37739) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [31, 34, 79], ⟨areaIndex (4, 5, 9), true, ((mkRat (30087) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 83, 30, 5, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (48829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 61, 35, 5, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (142241) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [66, 13, 31, 6, 23, 77, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (6693) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [89, 25, 37, 3, 15, 85, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (181273) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 37, 85, 15, 84, 88, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (38531) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [67, 3, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (416617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 3, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (366711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [90, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (15993) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [88, 41, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (12361) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 90, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (15993) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 88, 92], ⟨areaIndex (3, 4, 7), true, ((mkRat (172391) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [39, 57, 75, 2, 83, 21, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (60087) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [40, 97, 75, 4, 5, 98], ⟨areaIndex (3, 5, 7), true, ((mkRat (16043) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [41, 100, 76, 4, 42, 28], ⟨areaIndex (3, 5, 8), false, ((mkRat (691107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 88, 15, 83, 84, 85, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (149209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [41, 88, 15, 83, 13, 86, 80], ⟨areaIndex (6, 8, 9), true, ((mkRat (59499) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [96, 99, 12, 4, 3, 94], ⟨areaIndex (0, 4, 5), true, ((mkRat (189721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [96, 99, 12, 4, 5, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (59211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [96, 99, 12, 4, 6, 91], ⟨areaIndex (0, 5, 8), true, ((mkRat (26341) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [96, 99, 12, 4, 40, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (169467) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [96, 99, 12, 4, 13, 86, 103], ⟨areaIndex (5, 6, 8), true, ((mkRat (128347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [43, 33, 13, 81, 12, 87, 36], ⟨areaIndex (5, 6, 9), true, ((mkRat (58721) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [44, 34, 82, 81, 89, 35, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (98523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [107, 31, 90, 23, 3, 104], ⟨areaIndex (0, 4, 6), true, ((mkRat (148697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [101, 36, 30, 99, 95, 11, 13], ⟨areaIndex (0, 6, 9), true, ((mkRat (123527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [47, 108, 33, 31, 3, 4, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (161617) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [99, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (153087) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [33, 111, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (334697) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 30, 102], ⟨areaIndex (3, 4, 8), true, ((mkRat (335209) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 103], ⟨areaIndex (3, 6, 8), true, ((mkRat (152499) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [31, 34, 109], ⟨areaIndex (4, 5, 9), true, ((mkRat (151721) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 114, 30, 5, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (48981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 93, 35, 5, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (36879) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [97, 13, 31, 6, 23, 106, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (67351) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [120, 25, 37, 3, 15, 116, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (182877) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 37, 116, 15, 115, 119, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (77469) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [98, 3, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (430193) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 3, 96], ⟨areaIndex (0, 4, 9), true, ((mkRat (92267) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [119, 41, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (308873) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 121, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (160351) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 119, 123], ⟨areaIndex (3, 4, 7), true, ((mkRat (3459) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [39, 57, 104, 2, 114, 21, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (120577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [40, 127, 104, 4, 5, 128], ⟨areaIndex (3, 5, 7), true, ((mkRat (32173) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [41, 130, 105, 4, 42, 28], ⟨areaIndex (3, 5, 8), false, ((mkRat (690579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 119, 15, 114, 115, 116, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (150131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [41, 119, 15, 114, 13, 117, 110], ⟨areaIndex (6, 8, 9), true, ((mkRat (11947) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [42, 30, 122, 114, 40, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (828669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [126, 129, 12, 4, 3, 125], ⟨areaIndex (0, 4, 5), true, ((mkRat (190169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [126, 129, 12, 4, 5, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (1481) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [126, 129, 12, 4, 6, 122], ⟨areaIndex (0, 5, 8), true, ((mkRat (132011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [126, 129, 12, 4, 40, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (338857) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [126, 129, 12, 4, 13, 117, 133], ⟨areaIndex (5, 6, 8), true, ((mkRat (1289) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [43, 33, 13, 111, 12, 118, 36], ⟨areaIndex (5, 6, 9), true, ((mkRat (7359) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [134, 34, 112, 111, 120, 35, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (49559) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [138, 31, 121, 23, 3, 135], ⟨areaIndex (0, 4, 6), true, ((mkRat (18599) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [131, 36, 30, 129, 113, 11, 13], ⟨areaIndex (0, 6, 9), true, ((mkRat (24801) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [47, 139, 33, 31, 3, 4, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (323877) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [129, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (306577) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [33, 142, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (41849) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 30, 132], ⟨areaIndex (3, 4, 8), true, ((mkRat (336131) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 133], ⟨areaIndex (3, 6, 8), true, ((mkRat (30547) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [31, 34, 140], ⟨areaIndex (4, 5, 9), true, ((mkRat (4746) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 145, 30, 5, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (49001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 124, 35, 5, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (149319) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [127, 13, 31, 6, 23, 137, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (134837) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [151, 25, 37, 3, 15, 147, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (183239) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 37, 147, 15, 146, 150, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (155053) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [128, 3, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (431311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 3, 126], ⟨areaIndex (0, 4, 9), true, ((mkRat (92343) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [150, 41, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (308853) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 152, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (320837) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 150, 154], ⟨areaIndex (3, 4, 7), true, ((mkRat (69211) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [39, 57, 135, 2, 145, 21, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (120629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [40, 158, 135, 4, 5, 159], ⟨areaIndex (3, 5, 7), true, ((mkRat (257493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [41, 161, 136, 4, 42, 28], ⟨areaIndex (3, 5, 8), false, ((mkRat (69051) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 150, 15, 145, 146, 147, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (7513) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [41, 150, 15, 145, 13, 148, 141], ⟨areaIndex (6, 8, 9), true, ((mkRat (119753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [42, 30, 153, 145, 40, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (165717) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [157, 160, 12, 4, 3, 156], ⟨areaIndex (0, 4, 5), true, ((mkRat (190227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [157, 160, 12, 4, 5, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (14811) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [157, 160, 12, 4, 6, 153], ⟨areaIndex (0, 5, 8), true, ((mkRat (66037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [157, 160, 12, 4, 40, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (338847) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [157, 160, 12, 4, 13, 148, 164], ⟨areaIndex (5, 6, 8), true, ((mkRat (16127) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [43, 33, 13, 142, 12, 149, 36], ⟨areaIndex (5, 6, 9), true, ((mkRat (5889) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [165, 34, 143, 142, 151, 35, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (99321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [169, 31, 152, 23, 3, 166], ⟨areaIndex (0, 4, 6), true, ((mkRat (37201) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [162, 36, 30, 160, 144, 11, 13], ⟨areaIndex (0, 6, 9), true, ((mkRat (24819) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [47, 170, 33, 31, 3, 4, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (81003) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [160, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (306629) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [33, 173, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (83701) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 30, 163], ⟨areaIndex (3, 4, 8), true, ((mkRat (16813) 50000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 164], ⟨areaIndex (3, 6, 8), true, ((mkRat (305753) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [31, 34, 171], ⟨areaIndex (4, 5, 9), true, ((mkRat (15189) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 176, 30, 5, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (98007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 155, 35, 5, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (149467) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [158, 13, 31, 6, 23, 168, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (6743) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [182, 25, 37, 3, 15, 178, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (45819) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 37, 178, 15, 177, 181, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (38767) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [159, 3, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (215733) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 3, 157], ⟨areaIndex (0, 4, 9), true, ((mkRat (92353) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [181, 41, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (617701) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 183, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (16043) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 181, 185], ⟨areaIndex (3, 4, 7), true, ((mkRat (13843) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [39, 57, 166, 2, 176, 21, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (24127) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [40, 189, 166, 4, 5, 190], ⟨areaIndex (3, 5, 7), true, ((mkRat (257511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [41, 192, 167, 4, 42, 28], ⟨areaIndex (3, 5, 8), false, ((mkRat (690501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 181, 15, 176, 177, 178, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (75139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [41, 181, 15, 176, 13, 179, 172], ⟨areaIndex (6, 8, 9), true, ((mkRat (59931) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [42, 30, 184, 176, 40, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (414287) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [188, 191, 12, 4, 3, 187], ⟨areaIndex (0, 4, 5), true, ((mkRat (38047) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [188, 191, 12, 4, 5, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (118489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [188, 191, 12, 4, 6, 184], ⟨areaIndex (0, 5, 8), true, ((mkRat (132081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [188, 191, 12, 4, 40, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (677691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [43, 33, 13, 173, 12, 180, 36], ⟨areaIndex (5, 6, 9), true, ((mkRat (14723) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [43, 33, 13, 173, 15, 185, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (50149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [196, 34, 174, 173, 182, 35, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (99337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [200, 31, 183, 23, 3, 197], ⟨areaIndex (0, 4, 6), true, ((mkRat (74403) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [193, 36, 30, 191, 175, 11, 13], ⟨areaIndex (0, 6, 9), true, ((mkRat (124113) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [191, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (61327) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [33, 204, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (167403) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 30, 194], ⟨areaIndex (3, 4, 8), true, ((mkRat (168139) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 195], ⟨areaIndex (3, 6, 8), true, ((mkRat (152931) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [31, 34, 201], ⟨areaIndex (4, 5, 9), true, ((mkRat (37973) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 206, 30, 5, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (12251) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 186, 35, 5, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (9343) 62500))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [189, 13, 31, 6, 23, 199, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (134863) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [212, 25, 37, 3, 15, 208, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (183281) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 37, 208, 15, 207, 211, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (155071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [190, 3, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (215743) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 3, 188], ⟨areaIndex (0, 4, 9), true, ((mkRat (369417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [211, 41, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (6177) 10000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 213, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (320863) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 211, 215], ⟨areaIndex (3, 4, 7), true, ((mkRat (346079) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [211, 27, 202], ⟨areaIndex (3, 6, 7), true, ((mkRat (145653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [39, 57, 197, 2, 206, 21, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (30159) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [41, 211, 15, 206, 13, 209, 203], ⟨areaIndex (6, 8, 9), true, ((mkRat (119881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [42, 30, 214, 206, 40, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (828573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [218, 222, 12, 4, 3, 217], ⟨areaIndex (0, 4, 5), true, ((mkRat (47559) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [218, 222, 12, 4, 6, 214], ⟨areaIndex (0, 5, 8), true, ((mkRat (66041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [43, 33, 13, 204, 12, 210, 36], ⟨areaIndex (5, 6, 9), true, ((mkRat (23557) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [224, 34, 205, 204, 212, 35, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (4967) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [57, 2, 225], ⟨areaIndex (0, 2, 4), true, ((mkRat (400597) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [222, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (76659) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 223], ⟨areaIndex (3, 6, 8), true, ((mkRat (305881) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [31, 34, 227], ⟨areaIndex (4, 5, 9), true, ((mkRat (60757) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [219, 13, 31, 6, 23, 226, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (8429) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [220, 2, 216, 20, 5, 57, 40], ⟨areaIndex (2, 5, 7), true, ((mkRat (971) 6250))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [234, 2, 198], ⟨areaIndex (0, 2, 7), true, ((mkRat (366849) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 233, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (10027) 31250))⟩⟩,
    ⟨.relation (.contact 0), [229], ⟨areaIndex (0, 1, 3), true, ((mkRat (400597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [40, 236, 225, 4, 5, 220], ⟨areaIndex (3, 5, 7), true, ((mkRat (128757) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [41, 211, 15, 230, 13, 231, 228], ⟨areaIndex (6, 8, 9), true, ((mkRat (29971) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 239], ⟨areaIndex (3, 6, 8), true, ((mkRat (76471) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [41, 211, 15, 230, 13, 240, 228], ⟨areaIndex (6, 8, 9), true, ((mkRat (23977) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [218, 222, 12, 4, 13, 240, 241], ⟨areaIndex (5, 6, 8), true, ((mkRat (129099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [47, 242, 33, 31, 3, 4, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (81027) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 235 (0, 2, 7) true, [((mkRat (-366849) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 5 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 237 (0, 1, 3) false, [((mkRat (-400597) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 28 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 35 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 19 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 238 (3, 5, 7) false, [((mkRat (-128757) 500000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 221 (3, 6, 7) false, [((mkRat (-145653) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 33 (4, 6, 8) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 215 (4, 7, 9) false, [((mkRat (-155071) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 30 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 31 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 4 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 198 (0, 5, 7) true, [((mkRat (-118489) 1000000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 243 (0, 3, 6) true, [((mkRat (-81027) 250000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 230 (0, 3, 9) true, [((mkRat (-76659) 250000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 232 (4, 5, 9) true, [((mkRat (-60757) 200000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (2, 3, 4, 5) [6] false), [((mkRat (551) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 3]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩],
    [⟨0, 2, true, ((mkRat (102511) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (208283) 500000))⟩,
    ⟨2, 2, false, ((mkRat (65791) 250000))⟩,
    ⟨2, 9, true, ((mkRat (383353) 500000))⟩,
    ⟨3, 0, true, ((mkRat (400597) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (102511) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (176097) 200000))⟩,
    ⟨6, 9, false, ((mkRat (880459) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (501149) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (56393) 62500))⟩,
    ⟨8, 5, false, ((mkRat (72287) 125000))⟩,
    ⟨9, 4, false, ((mkRat (83623) 125000))⟩,
    ⟨10, 6, false, ((mkRat (312773) 500000))⟩,
    ⟨11, 7, false, ((mkRat (880459) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (390791) 500000))⟩,
    ⟨13, 12, false, ((mkRat (215951) 250000))⟩,
    ⟨14, 6, true, ((mkRat (223873) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (28957) 250000))⟩,
    ⟨16, 4, true, ((mkRat (227881) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (347057) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (176133) 500000))⟩,
    ⟨19, 12, true, ((mkRat (238531) 500000))⟩,
    ⟨20, 0, true, ((mkRat (208283) 500000))⟩,
    ⟨20, 1, false, ((mkRat (56393) 62500))⟩,
    ⟨21, 3, false, ((mkRat (396089) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (167209) 250000))⟩,
    ⟨23, 10, false, ((mkRat (176091) 200000))⟩,
    ⟨24, 11, true, ((mkRat (886251) 1000000))⟩,
    ⟨25, 8, true, ((mkRat (3551) 5000))⟩,
    ⟨0, 2, true, ((mkRat (103071) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (26041) 62500))⟩,
    ⟨2, 2, false, ((mkRat (52509) 200000))⟩,
    ⟨2, 9, true, ((mkRat (767201) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (103071) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (880369) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (176071) 200000))⟩,
    ⟨6, 10, true, ((mkRat (502557) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (900997) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (570371) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (668701) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (312613) 500000))⟩,
    ⟨11, 7, false, ((mkRat (176071) 200000))⟩,
    ⟨12, 13, false, ((mkRat (777221) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (215769) 250000))⟩,
    ⟨14, 6, true, ((mkRat (225143) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (116487) 1000000))⟩,
    ⟨16, 4, true, ((mkRat (57141) 250000))⟩,
    ⟨17, 7, true, ((mkRat (347313) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (355807) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (478551) 1000000))⟩,
    ⟨20, 0, true, ((mkRat (26041) 62500))⟩,
    ⟨20, 1, false, ((mkRat (900997) 1000000))⟩,
    ⟨21, 3, false, ((mkRat (6183) 15625))⟩,
    ⟨22, 4, false, ((mkRat (83443) 125000))⟩,
    ⟨23, 10, false, ((mkRat (880353) 1000000))⟩,
    ⟨24, 11, true, ((mkRat (13857) 15625))⟩,
    ⟨25, 8, true, ((mkRat (710691) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (51609) 500000))⟩,
    ⟨1, 1, true, ((mkRat (83341) 200000))⟩,
    ⟨2, 2, false, ((mkRat (262217) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (191839) 250000))⟩,
    ⟨4, 3, true, ((mkRat (51609) 500000))⟩,
    ⟨5, 10, false, ((mkRat (88033) 100000))⟩,
    ⟨6, 9, false, ((mkRat (880327) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (50297) 100000))⟩,
    ⟨7, 0, false, ((mkRat (90049) 100000))⟩,
    ⟨8, 5, false, ((mkRat (142209) 250000))⟩,
    ⟨10, 6, false, ((mkRat (312571) 500000))⟩,
    ⟨11, 7, false, ((mkRat (880327) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (388497) 500000))⟩,
    ⟨13, 12, false, ((mkRat (86259) 100000))⟩,
    ⟨14, 6, true, ((mkRat (225457) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (116591) 1000000))⟩,
    ⟨16, 4, true, ((mkRat (2859) 12500))⟩,
    ⟨17, 7, true, ((mkRat (347379) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (356031) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (478777) 1000000))⟩,
    ⟨20, 0, true, ((mkRat (83341) 200000))⟩,
    ⟨20, 1, false, ((mkRat (90049) 100000))⟩,
    ⟨21, 3, false, ((mkRat (395613) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (20847) 31250))⟩,
    ⟨24, 11, true, ((mkRat (887029) 1000000))⟩,
    ⟨25, 8, true, ((mkRat (35541) 50000))⟩],
    [((mkRat (83341) 200000), (mkRat (90049) 100000)), ((mkRat (83341) 200000), (mkRat (90049) 100000)), ((mkRat (51609) 500000), (mkRat (262217) 1000000)), ((mkRat (51609) 500000), (mkRat (395613) 1000000)), ((mkRat (2859) 12500), (mkRat (20847) 31250)), ((mkRat (116591) 1000000), (mkRat (142209) 250000)), ((mkRat (225457) 1000000), (mkRat (312571) 500000)), ((mkRat (347379) 1000000), (mkRat (880327) 1000000)), ((mkRat (35541) 50000), 1), ((mkRat (191839) 250000), (mkRat (880327) 1000000)), ((mkRat (50297) 100000), (mkRat (88033) 100000)), ((mkRat (887029) 1000000), 1), ((mkRat (478777) 1000000), (mkRat (86259) 100000)), ((mkRat (356031) 1000000), (mkRat (388497) 500000))]⟩⟩

def bittt_node_rpmpmmpppmmmmStage0Input : Box := [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (639943) 1000000)), ((mkRat (103303) 500000), (mkRat (164691) 200000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (206091) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (170757) 500000), (mkRat (427447) 500000))]

def bittt_node_rpmpmmpppmmmmStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))

def bittt_node_rpmpmmpppmmmmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmmStage0Facts1 : List SFact := bittt_node_rpmpmmpppmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmStage0Facts0
theorem bittt_node_rpmpmmpppmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts0 bittt_node_rpmpmmpppmmmmStage0SignData1 = some bittt_node_rpmpmmpppmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmmStage0Facts2 : List SFact := bittt_node_rpmpmmpppmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmStage0Facts1
theorem bittt_node_rpmpmmpppmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts1 bittt_node_rpmpmmpppmmmmStage0SignData2 = some bittt_node_rpmpmmpppmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmmStage0Facts3 : List SFact := bittt_node_rpmpmmpppmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmStage0Facts2
theorem bittt_node_rpmpmmpppmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts2 bittt_node_rpmpmmpppmmmmStage0SignData3 = some bittt_node_rpmpmmpppmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmmStage0Facts4 : List SFact := bittt_node_rpmpmmpppmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmStage0Facts3
theorem bittt_node_rpmpmmpppmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts3 bittt_node_rpmpmmpppmmmmStage0SignData4 = some bittt_node_rpmpmmpppmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmmStage0.signs.drop 32).take 5
def bittt_node_rpmpmmpppmmmmStage0Facts5 : List SFact := bittt_node_rpmpmmpppmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmStage0Facts4
theorem bittt_node_rpmpmmpppmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts4 bittt_node_rpmpmmpppmmmmStage0SignData5 = some bittt_node_rpmpmmpppmmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts0 bittt_node_rpmpmmpppmmmmStage0.signs = some bittt_node_rpmpmmpppmmmmStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmmStage0SignData1 ++ (bittt_node_rpmpmmpppmmmmStage0SignData2 ++ (bittt_node_rpmpmmpppmmmmStage0SignData3 ++ (bittt_node_rpmpmmpppmmmmStage0SignData4 ++ (bittt_node_rpmpmmpppmmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts0 steps = some bittt_node_rpmpmmpppmmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmStage0Signs4_checked (bittt_node_rpmpmmpppmmmmStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Seeds_checked : bittt_node_rpmpmmpppmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmStage0Seeds0_checked, bittt_node_rpmpmmpppmmmmStage0Seeds1_checked, bittt_node_rpmpmmpppmmmmStage0Seeds2_checked, bittt_node_rpmpmmpppmmmmStage0Seeds3_checked, bittt_node_rpmpmmpppmmmmStage0Seeds4_checked, bittt_node_rpmpmmpppmmmmStage0Seeds5_checked]

def bittt_node_rpmpmmpppmmmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨26, false, ((mkRat (907) 1000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (480833537) 500000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨357, false, ((mkRat (12801) 20000))⟩,
    ⟨39, false, ((mkRat (12801) 20000))⟩,
    ⟨47, true, ((mkRat (28239) 100000))⟩,
    ⟨57, true, ((mkRat (7147) 62500))⟩,
    ⟨58, true, ((mkRat (7147) 62500))⟩,
    ⟨379, true, ((mkRat (18819) 200000))⟩,
    ⟨78, true, ((mkRat (63431) 500000))⟩,
    ⟨356, true, ((mkRat (122419) 1000000))⟩,
    ⟨89, true, ((mkRat (80811) 500000))⟩,
    ⟨46, true, ((mkRat (130967) 1000000))⟩,
    ⟨489, true, ((mkRat (47301) 500000))⟩,
    ⟨36, true, ((mkRat (308419) 1000000))⟩,
    ⟨39, false, ((mkRat (127791) 200000))⟩,
    ⟨48, true, ((mkRat (316967) 1000000))⟩,
    ⟨49, true, ((mkRat (316967) 1000000))⟩,
    ⟨345, true, ((mkRat (308419) 1000000))⟩,
    ⟨348, true, ((mkRat (140301) 500000))⟩,
    ⟨359, true, ((mkRat (112071) 1000000))⟩,
    ⟨26, false, ((mkRat (827243) 1000000))⟩,
    ⟨678, true, ((mkRat (6011) 62500))⟩,
    ⟨489, true, ((mkRat (139633) 1000000))⟩,
    ⟨689, true, ((mkRat (115013) 1000000))⟩,
    ⟨45, true, ((mkRat (168113) 1000000))⟩,
    ⟨58, true, ((mkRat (24907) 200000))⟩,
    ⟨345, false, ((mkRat (689233) 1000000))⟩,
    ⟨46, true, ((mkRat (27153) 200000))⟩,
    ⟨49, false, ((mkRat (168213) 200000))⟩,
    ⟨39, true, ((mkRat (298071) 1000000))⟩,
    ⟨48, true, ((mkRat (64353) 200000))⟩,
    ⟨49, true, ((mkRat (64353) 200000))⟩,
    ⟨348, true, ((mkRat (325633) 1000000))⟩,
    ⟨368, true, ((mkRat (301013) 1000000))⟩,
    ⟨45, true, ((mkRat (42203) 250000))⟩,
    ⟨47, true, ((mkRat (342761) 1000000))⟩,
    ⟨379, true, ((mkRat (4797) 50000))⟩,
    ⟨46, true, ((mkRat (135859) 1000000))⟩,
    ⟨78, true, ((mkRat (67353) 500000))⟩,
    ⟨356, true, ((mkRat (63439) 500000))⟩,
    ⟨89, true, ((mkRat (168701) 1000000))⟩,
    ⟨36, true, ((mkRat (156439) 500000))⟩,
    ⟨39, false, ((mkRat (63711) 100000))⟩,
    ⟨48, true, ((mkRat (321859) 1000000))⟩,
    ⟨49, true, ((mkRat (321859) 1000000))⟩,
    ⟨345, true, ((mkRat (156439) 500000))⟩,
    ⟨359, true, ((mkRat (58027) 500000))⟩,
    ⟨26, false, ((mkRat (412147) 500000))⟩,
    ⟨678, true, ((mkRat (6057) 62500))⟩,
    ⟨489, true, ((mkRat (145771) 1000000))⟩,
    ⟨689, true, ((mkRat (11783) 100000))⟩,
    ⟨45, true, ((mkRat (84657) 500000))⟩,
    ⟨58, true, ((mkRat (125929) 1000000))⟩,
    ⟨345, false, ((mkRat (344179) 500000))⟩,
    ⟨678, true, ((mkRat (97611) 1000000))⟩,
    ⟨46, true, ((mkRat (136099) 1000000))⟩,
    ⟨39, true, ((mkRat (151027) 500000))⟩,
    ⟨48, true, ((mkRat (322099) 1000000))⟩,
    ⟨49, true, ((mkRat (322099) 1000000))⟩,
    ⟨348, true, ((mkRat (331771) 1000000))⟩,
    ⟨368, true, ((mkRat (30383) 100000))⟩,
    ⟨45, true, ((mkRat (169349) 1000000))⟩,
    ⟨47, true, ((mkRat (174919) 500000))⟩,
    ⟨379, true, ((mkRat (3853) 40000))⟩,
    ⟨46, true, ((mkRat (17013) 125000))⟩,
    ⟨78, true, ((mkRat (67813) 500000))⟩,
    ⟨356, true, ((mkRat (7971) 62500))⟩,
    ⟨89, true, ((mkRat (84809) 500000))⟩,
    ⟨36, true, ((mkRat (4899) 15625))⟩,
    ⟨39, false, ((mkRat (25469) 40000))⟩,
    ⟨48, true, ((mkRat (40263) 125000))⟩,
    ⟨49, true, ((mkRat (40263) 125000))⟩,
    ⟨345, true, ((mkRat (4899) 15625))⟩,
    ⟨359, true, ((mkRat (58293) 500000))⟩,
    ⟨26, false, ((mkRat (824147) 1000000))⟩,
    ⟨489, true, ((mkRat (146597) 1000000))⟩,
    ⟨689, true, ((mkRat (59211) 500000))⟩,
    ⟨45, true, ((mkRat (169453) 1000000))⟩,
    ⟨58, true, ((mkRat (126139) 1000000))⟩,
    ⟨345, false, ((mkRat (27527) 40000))⟩,
    ⟨678, true, ((mkRat (97713) 1000000))⟩,
    ⟨46, true, ((mkRat (68077) 500000))⟩,
    ⟨39, true, ((mkRat (151293) 500000))⟩,
    ⟨48, true, ((mkRat (161077) 500000))⟩,
    ⟨49, true, ((mkRat (161077) 500000))⟩,
    ⟨348, true, ((mkRat (332597) 1000000))⟩,
    ⟨368, true, ((mkRat (152211) 500000))⟩,
    ⟨45, true, ((mkRat (8473) 50000))⟩,
    ⟨47, true, ((mkRat (350679) 1000000))⟩,
    ⟨379, true, ((mkRat (12047) 125000))⟩,
    ⟨46, true, ((mkRat (27231) 200000))⟩,
    ⟨78, true, ((mkRat (27147) 200000))⟩,
    ⟨356, true, ((mkRat (63817) 500000))⟩,
    ⟨89, true, ((mkRat (169739) 1000000))⟩,
    ⟨36, true, ((mkRat (156817) 500000))⟩,
    ⟨39, false, ((mkRat (318337) 500000))⟩,
    ⟨48, true, ((mkRat (64431) 200000))⟩,
    ⟨49, true, ((mkRat (64431) 200000))⟩,
    ⟨345, true, ((mkRat (156817) 500000))⟩,
    ⟨359, true, ((mkRat (2333) 20000))⟩,
    ⟨26, false, ((mkRat (206029) 250000))⟩,
    ⟨489, true, ((mkRat (14671) 100000))⟩,
    ⟨689, true, ((mkRat (118529) 1000000))⟩,
    ⟨45, true, ((mkRat (84737) 500000))⟩,
    ⟨58, true, ((mkRat (126167) 1000000))⟩,
    ⟨345, false, ((mkRat (13763) 20000))⟩,
    ⟨678, true, ((mkRat (3909) 40000))⟩,
    ⟨46, true, ((mkRat (68081) 500000))⟩,
    ⟨39, true, ((mkRat (6053) 20000))⟩,
    ⟨48, true, ((mkRat (161081) 500000))⟩,
    ⟨49, true, ((mkRat (161081) 500000))⟩,
    ⟨348, true, ((mkRat (33271) 100000))⟩,
    ⟨368, true, ((mkRat (304529) 1000000))⟩,
    ⟨47, true, ((mkRat (17539) 50000))⟩,
    ⟨379, true, ((mkRat (96383) 1000000))⟩,
    ⟨134, true, ((mkRat (13181) 100000))⟩,
    ⟨78, true, ((mkRat (33937) 250000))⟩,
    ⟨356, true, ((mkRat (3989) 31250))⟩,
    ⟨245, true, ((mkRat (49423) 500000))⟩,
    ⟨89, true, ((mkRat (33951) 200000))⟩,
    ⟨479, true, ((mkRat (14551) 100000))⟩,
    ⟨36, true, ((mkRat (19603) 62500))⟩,
    ⟨39, false, ((mkRat (636667) 1000000))⟩,
    ⟨345, true, ((mkRat (19603) 62500))⟩,
    ⟨347, true, ((mkRat (334893) 1000000))⟩,
    ⟨359, true, ((mkRat (58329) 500000))⟩,
    ⟨26, false, ((mkRat (51507) 62500))⟩,
    ⟨489, true, ((mkRat (73363) 500000))⟩,
    ⟨689, true, ((mkRat (23709) 200000))⟩,
    ⟨45, true, ((mkRat (42369) 250000))⟩,
    ⟨57, true, ((mkRat (114959) 1000000))⟩,
    ⟨58, true, ((mkRat (126171) 1000000))⟩,
    ⟨345, false, ((mkRat (688147) 1000000))⟩,
    ⟨679, true, ((mkRat (98911) 1000000))⟩,
    ⟨678, true, ((mkRat (48863) 500000))⟩,
    ⟨46, true, ((mkRat (136163) 1000000))⟩,
    ⟨39, true, ((mkRat (151329) 500000))⟩,
    ⟨48, true, ((mkRat (322163) 1000000))⟩,
    ⟨49, true, ((mkRat (322163) 1000000))⟩,
    ⟨348, true, ((mkRat (166363) 500000))⟩,
    ⟨367, true, ((mkRat (144147) 500000))⟩,
    ⟨368, true, ((mkRat (60909) 200000))⟩,
    ⟨45, true, ((mkRat (169477) 1000000))⟩,
    ⟨47, true, ((mkRat (43849) 125000))⟩,
    ⟨356, true, ((mkRat (2553) 20000))⟩,
    ⟨257, true, ((mkRat (66761) 500000))⟩,
    ⟨479, true, ((mkRat (145511) 1000000))⟩,
    ⟨24, true, ((mkRat (361323) 1000000))⟩,
    ⟨27, true, ((mkRat (341481) 1000000))⟩,
    ⟨345, true, ((mkRat (6273) 20000))⟩,
    ⟨347, true, ((mkRat (167447) 500000))⟩,
    ⟨13, true, ((mkRat (361323) 1000000))⟩,
    ⟨359, true, ((mkRat (116659) 1000000))⟩,
    ⟨357, true, ((mkRat (250989) 1000000))⟩,
    ⟨489, true, ((mkRat (146727) 1000000))⟩,
    ⟨689, true, ((mkRat (29637) 250000))⟩,
    ⟨39, true, ((mkRat (302659) 1000000))⟩,
    ⟨348, true, ((mkRat (332727) 1000000))⟩,
    ⟨368, true, ((mkRat (76137) 250000))⟩,
    ⟨356, true, ((mkRat (127651) 1000000))⟩,
    ⟨36, true, ((mkRat (313651) 1000000))⟩,
    ⟨489, true, ((mkRat (18341) 125000))⟩,
    ⟨568, true, ((mkRat (127633) 1000000))⟩,
    ⟨348, true, ((mkRat (41591) 125000))⟩,
    ⟨458, true, ((mkRat (313633) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmmmStage0Records_eq : bittt_node_rpmpmmpppmmmmStage0Records = bittt_node_rpmpmmpppmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmmStage0Area0_checked :
    bittt_node_rpmpmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Area1_checked :
    bittt_node_rpmpmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Area2_checked :
    bittt_node_rpmpmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Area3_checked :
    bittt_node_rpmpmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Area4_checked :
    bittt_node_rpmpmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Area5_checked :
    bittt_node_rpmpmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Area6_checked :
    bittt_node_rpmpmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Area7_checked :
    bittt_node_rpmpmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Area8_checked :
    bittt_node_rpmpmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Area9_checked :
    bittt_node_rpmpmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Area10_checked :
    bittt_node_rpmpmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Area11_checked :
    bittt_node_rpmpmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Area12_checked :
    bittt_node_rpmpmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Area13_checked :
    bittt_node_rpmpmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records (156,7) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Area_checked :
    bittt_node_rpmpmmpppmmmmStage0.area.check .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 7)] bittt_node_rpmpmmpppmmmmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmStage0Area0_checked, bittt_node_rpmpmmpppmmmmStage0Area1_checked, bittt_node_rpmpmmpppmmmmStage0Area2_checked, bittt_node_rpmpmmpppmmmmStage0Area3_checked, bittt_node_rpmpmmpppmmmmStage0Area4_checked, bittt_node_rpmpmmpppmmmmStage0Area5_checked, bittt_node_rpmpmmpppmmmmStage0Area6_checked, bittt_node_rpmpmmpppmmmmStage0Area7_checked, bittt_node_rpmpmmpppmmmmStage0Area8_checked, bittt_node_rpmpmmpppmmmmStage0Area9_checked, bittt_node_rpmpmmpppmmmmStage0Area10_checked, bittt_node_rpmpmmpppmmmmStage0Area11_checked, bittt_node_rpmpmmpppmmmmStage0Area12_checked, bittt_node_rpmpmmpppmmmmStage0Area13_checked]

theorem bittt_node_rpmpmmpppmmmmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Factors4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage0.coordinate.factors (32,1)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Factors_checked : bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmStage0Factors0_checked, bittt_node_rpmpmmpppmmmmStage0Factors1_checked, bittt_node_rpmpmmpppmmmmStage0Factors2_checked, bittt_node_rpmpmmpppmmmmStage0Factors3_checked, bittt_node_rpmpmmpppmmmmStage0Factors4_checked]

def bittt_node_rpmpmmpppmmmmStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmmStage0CutBox1 : Box := [((mkRat (361323) 1000000), 1), ((mkRat (48387) 125000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (639943) 1000000)), ((mkRat (103303) 500000), (mkRat (164691) 200000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (206091) 500000), (mkRat (441077) 500000)), ((mkRat (183083) 250000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (170757) 500000), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0CutData1 = some bittt_node_rpmpmmpppmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmmStage0CutBox2 : Box := [((mkRat (361323) 1000000), (mkRat (488709) 500000)), ((mkRat (48387) 125000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (79253) 100000)), ((mkRat (21957) 200000), (mkRat (639943) 1000000)), ((mkRat (103303) 500000), (mkRat (164691) 200000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (170757) 500000), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0CutBox1 bittt_node_rpmpmmpppmmmmStage0CutData2 = some bittt_node_rpmpmmpppmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmmStage0CutBox3 : Box := [((mkRat (361323) 1000000), (mkRat (488709) 500000)), ((mkRat (48387) 125000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (700449) 1000000)), ((mkRat (21957) 200000), (mkRat (602571) 1000000)), ((mkRat (103303) 500000), (mkRat (634683) 1000000)), ((mkRat (298207) 1000000), (mkRat (222371) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (420671) 1000000), (mkRat (877867) 1000000)), ((mkRat (170757) 500000), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0CutBox2 bittt_node_rpmpmmpppmmmmStage0CutData3 = some bittt_node_rpmpmmpppmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmmStage0CutBox4 : Box := [((mkRat (361323) 1000000), (mkRat (488709) 500000)), ((mkRat (48387) 125000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (205401) 1000000), (mkRat (700449) 1000000)), ((mkRat (21957) 200000), (mkRat (602571) 1000000)), ((mkRat (52083) 250000), (mkRat (634683) 1000000)), ((mkRat (298207) 1000000), (mkRat (222371) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (420671) 1000000), (mkRat (34607) 40000)), ((mkRat (170757) 500000), (mkRat (796997) 1000000))]
theorem bittt_node_rpmpmmpppmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0CutBox3 bittt_node_rpmpmmpppmmmmStage0CutData4 = some bittt_node_rpmpmmpppmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmmStage0CutBox5 : Box := [((mkRat (48387) 125000), (mkRat (488709) 500000)), ((mkRat (48387) 125000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (205401) 1000000), (mkRat (700449) 1000000)), ((mkRat (21957) 200000), (mkRat (602571) 1000000)), ((mkRat (52083) 250000), (mkRat (633039) 1000000)), ((mkRat (13321) 40000), (mkRat (222371) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (432039) 1000000), (mkRat (34607) 40000)), ((mkRat (341781) 1000000), (mkRat (796997) 1000000))]
theorem bittt_node_rpmpmmpppmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0CutBox4 bittt_node_rpmpmmpppmmmmStage0CutData5 = some bittt_node_rpmpmmpppmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0CutData6 : List Cut := (bittt_node_rpmpmmpppmmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmmStage0CutBox6 : Box := [((mkRat (48387) 125000), (mkRat (488709) 500000)), ((mkRat (48387) 125000), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (267691) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (205401) 1000000), (mkRat (700449) 1000000)), ((mkRat (21957) 200000), (mkRat (602571) 1000000)), ((mkRat (52083) 250000), (mkRat (633039) 1000000)), ((mkRat (13321) 40000), (mkRat (222371) 250000)), ((mkRat (7029) 10000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (867957) 1000000), 1), ((mkRat (432039) 1000000), (mkRat (34607) 40000)), ((mkRat (341781) 1000000), (mkRat (796997) 1000000))]
theorem bittt_node_rpmpmmpppmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0CutBox5 bittt_node_rpmpmmpppmmmmStage0CutData6 = some bittt_node_rpmpmmpppmmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0CutData7 : List Cut := (bittt_node_rpmpmmpppmmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmmStage0CutBox7 : Box := [((mkRat (48387) 125000), (mkRat (488709) 500000)), ((mkRat (48387) 125000), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (267691) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (205401) 1000000), (mkRat (700449) 1000000)), ((mkRat (21957) 200000), (mkRat (602571) 1000000)), ((mkRat (52083) 250000), (mkRat (633039) 1000000)), ((mkRat (13321) 40000), (mkRat (222371) 250000)), ((mkRat (7029) 10000), 1), ((mkRat (760879) 1000000), (mkRat (881783) 1000000)), ((mkRat (60509) 125000), (mkRat (110229) 125000)), ((mkRat (867957) 1000000), 1), ((mkRat (432039) 1000000), (mkRat (34607) 40000)), ((mkRat (341781) 1000000), (mkRat (796997) 1000000))]
theorem bittt_node_rpmpmmpppmmmmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0CutBox6 bittt_node_rpmpmmpppmmmmStage0CutData7 = some bittt_node_rpmpmmpppmmmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0CutData8 : List Cut := (bittt_node_rpmpmmpppmmmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmmmmStage0CutBox8 : Box := [((mkRat (48387) 125000), (mkRat (18337) 20000)), ((mkRat (48387) 125000), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (267691) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (205401) 1000000), (mkRat (340467) 500000)), ((mkRat (21957) 200000), (mkRat (601323) 1000000)), ((mkRat (52083) 250000), (mkRat (633039) 1000000)), ((mkRat (13321) 40000), (mkRat (881783) 1000000)), ((mkRat (7029) 10000), 1), ((mkRat (760879) 1000000), (mkRat (881783) 1000000)), ((mkRat (60509) 125000), (mkRat (110229) 125000)), ((mkRat (867957) 1000000), 1), ((mkRat (432039) 1000000), (mkRat (34607) 40000)), ((mkRat (341781) 1000000), (mkRat (397587) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0CutBox7 bittt_node_rpmpmmpppmmmmStage0CutData8 = some bittt_node_rpmpmmpppmmmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0CutData9 : List Cut := (bittt_node_rpmpmmpppmmmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmmmmStage0CutBox9 : Box := [((mkRat (48387) 125000), (mkRat (18337) 20000)), ((mkRat (48387) 125000), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (267691) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (220083) 1000000), (mkRat (340467) 500000)), ((mkRat (112543) 1000000), (mkRat (601323) 1000000)), ((mkRat (107129) 500000), (mkRat (633039) 1000000)), ((mkRat (334037) 1000000), (mkRat (881783) 1000000)), ((mkRat (7029) 10000), 1), ((mkRat (760879) 1000000), (mkRat (881783) 1000000)), ((mkRat (60509) 125000), (mkRat (110229) 125000)), ((mkRat (867957) 1000000), 1), ((mkRat (432039) 1000000), (mkRat (865013) 1000000)), ((mkRat (341781) 1000000), (mkRat (397587) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0CutBox8 bittt_node_rpmpmmpppmmmmStage0CutData9 = some bittt_node_rpmpmmpppmmmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0CutData10 : List Cut := (bittt_node_rpmpmmpppmmmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmmmmStage0CutBox10 : Box := [((mkRat (48387) 125000), (mkRat (18337) 20000)), ((mkRat (48387) 125000), (mkRat (18337) 20000)), ((mkRat (23787) 250000), (mkRat (267691) 1000000)), ((mkRat (23787) 250000), (mkRat (401003) 1000000)), ((mkRat (220083) 1000000), (mkRat (340467) 500000)), ((mkRat (112543) 1000000), (mkRat (601323) 1000000)), ((mkRat (107129) 500000), (mkRat (632231) 1000000)), ((mkRat (334037) 1000000), (mkRat (881783) 1000000)), ((mkRat (7029) 10000), 1), ((mkRat (760879) 1000000), (mkRat (881783) 1000000)), ((mkRat (60509) 125000), (mkRat (110229) 125000)), ((mkRat (867957) 1000000), 1), ((mkRat (109591) 250000), (mkRat (865013) 1000000)), ((mkRat (171883) 500000), (mkRat (397587) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0CutBox9 bittt_node_rpmpmmpppmmmmStage0CutData10 = some bittt_node_rpmpmmpppmmmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0CutData11 : List Cut := (bittt_node_rpmpmmpppmmmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmmmmStage0CutBox11 : Box := [((mkRat (48387) 125000), (mkRat (18337) 20000)), ((mkRat (48387) 125000), (mkRat (18337) 20000)), ((mkRat (50717) 500000), (mkRat (267691) 1000000)), ((mkRat (23787) 250000), (mkRat (401003) 1000000)), ((mkRat (220083) 1000000), (mkRat (339243) 500000)), ((mkRat (112543) 1000000), (mkRat (601323) 1000000)), ((mkRat (107129) 500000), (mkRat (632231) 1000000)), ((mkRat (334037) 1000000), (mkRat (881783) 1000000)), ((mkRat (351879) 500000), 1), ((mkRat (760879) 1000000), (mkRat (881783) 1000000)), ((mkRat (60509) 125000), (mkRat (35271) 40000)), ((mkRat (175821) 200000), 1), ((mkRat (109591) 250000), (mkRat (865013) 1000000)), ((mkRat (171883) 500000), (mkRat (397587) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0CutBox10 bittt_node_rpmpmmpppmmmmStage0CutData11 = some bittt_node_rpmpmmpppmmmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0CutData12 : List Cut := (bittt_node_rpmpmmpppmmmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmmmmStage0CutBox12 : Box := [((mkRat (48387) 125000), (mkRat (18337) 20000)), ((mkRat (387261) 1000000), (mkRat (18337) 20000)), ((mkRat (50717) 500000), (mkRat (266829) 1000000)), ((mkRat (50717) 500000), (mkRat (401003) 1000000)), ((mkRat (220083) 1000000), (mkRat (339243) 500000)), ((mkRat (112543) 1000000), (mkRat (601323) 1000000)), ((mkRat (107129) 500000), (mkRat (632231) 1000000)), ((mkRat (334037) 1000000), (mkRat (881783) 1000000)), ((mkRat (351879) 500000), 1), ((mkRat (95673) 125000), (mkRat (881783) 1000000)), ((mkRat (60509) 125000), (mkRat (880823) 1000000)), ((mkRat (175821) 200000), 1), ((mkRat (109591) 250000), (mkRat (865013) 1000000)), ((mkRat (171883) 500000), (mkRat (397587) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0CutBox11 bittt_node_rpmpmmpppmmmmStage0CutData12 = some bittt_node_rpmpmmpppmmmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0CutData13 : List Cut := (bittt_node_rpmpmmpppmmmmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpppmmmmStage0CutBox13 : Box := [((mkRat (48387) 125000), (mkRat (453607) 500000)), ((mkRat (387261) 1000000), (mkRat (18337) 20000)), ((mkRat (50717) 500000), (mkRat (266829) 1000000)), ((mkRat (50717) 500000), (mkRat (401003) 1000000)), ((mkRat (220083) 1000000), (mkRat (677907) 1000000)), ((mkRat (112543) 1000000), (mkRat (58801) 100000)), ((mkRat (107129) 500000), (mkRat (632231) 1000000)), ((mkRat (334037) 1000000), (mkRat (881783) 1000000)), ((mkRat (351879) 500000), 1), ((mkRat (95673) 125000), (mkRat (220169) 250000)), ((mkRat (248913) 500000), (mkRat (880823) 1000000)), ((mkRat (175821) 200000), 1), ((mkRat (109591) 250000), (mkRat (865013) 1000000)), ((mkRat (171883) 500000), (mkRat (397587) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0CutBox12 bittt_node_rpmpmmpppmmmmStage0CutData13 = some bittt_node_rpmpmmpppmmmmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0CutData14 : List Cut := (bittt_node_rpmpmmpppmmmmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpppmmmmStage0CutBox14 : Box := [((mkRat (48387) 125000), (mkRat (453607) 500000)), ((mkRat (387261) 1000000), (mkRat (18337) 20000)), ((mkRat (50717) 500000), (mkRat (266829) 1000000)), ((mkRat (50717) 500000), (mkRat (401003) 1000000)), ((mkRat (220083) 1000000), (mkRat (677907) 1000000)), ((mkRat (112543) 1000000), (mkRat (58801) 100000)), ((mkRat (11109) 50000), (mkRat (630033) 1000000)), ((mkRat (334037) 1000000), (mkRat (220169) 250000)), ((mkRat (351879) 500000), 1), ((mkRat (95673) 125000), (mkRat (220169) 250000)), ((mkRat (248913) 500000), (mkRat (880823) 1000000)), ((mkRat (175821) 200000), 1), ((mkRat (109591) 250000), (mkRat (432181) 500000)), ((mkRat (171883) 500000), (mkRat (793321) 1000000))]
theorem bittt_node_rpmpmmpppmmmmStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0CutBox13 bittt_node_rpmpmmpppmmmmStage0CutData14 = some bittt_node_rpmpmmpppmmmmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0CutData15 : List Cut := (bittt_node_rpmpmmpppmmmmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpppmmmmStage0CutBox15 : Box := [((mkRat (48387) 125000), (mkRat (453607) 500000)), ((mkRat (387261) 1000000), (mkRat (18337) 20000)), ((mkRat (50717) 500000), (mkRat (266829) 1000000)), ((mkRat (50717) 500000), (mkRat (401003) 1000000)), ((mkRat (22269) 100000), (mkRat (677907) 1000000)), ((mkRat (115323) 1000000), (mkRat (58801) 100000)), ((mkRat (11109) 50000), (mkRat (314969) 500000)), ((mkRat (336187) 1000000), (mkRat (220169) 250000)), ((mkRat (351879) 500000), 1), ((mkRat (95673) 125000), (mkRat (220169) 250000)), ((mkRat (248913) 500000), (mkRat (880823) 1000000)), ((mkRat (175821) 200000), 1), ((mkRat (109591) 250000), (mkRat (432181) 500000)), ((mkRat (86781) 250000), (mkRat (793321) 1000000))]
theorem bittt_node_rpmpmmpppmmmmStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0CutBox14 bittt_node_rpmpmmpppmmmmStage0CutData15 = some bittt_node_rpmpmmpppmmmmStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0CutData16 : List Cut := (bittt_node_rpmpmmpppmmmmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmpppmmmmStage0CutBox16 : Box := [((mkRat (387261) 1000000), (mkRat (453607) 500000)), ((mkRat (387261) 1000000), (mkRat (453607) 500000)), ((mkRat (50717) 500000), (mkRat (266829) 1000000)), ((mkRat (50717) 500000), (mkRat (396813) 1000000)), ((mkRat (22269) 100000), (mkRat (673081) 1000000)), ((mkRat (115323) 1000000), (mkRat (58801) 100000)), ((mkRat (11109) 50000), (mkRat (314969) 500000)), ((mkRat (336187) 1000000), (mkRat (220169) 250000)), ((mkRat (351879) 500000), 1), ((mkRat (95673) 125000), (mkRat (220169) 250000)), ((mkRat (248913) 500000), (mkRat (880823) 1000000)), ((mkRat (175821) 200000), 1), ((mkRat (445131) 1000000), (mkRat (432181) 500000)), ((mkRat (86781) 250000), (mkRat (793321) 1000000))]
theorem bittt_node_rpmpmmpppmmmmStage0Cut16_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0CutBox15 bittt_node_rpmpmmpppmmmmStage0CutData16 = some bittt_node_rpmpmmpppmmmmStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage0CutData17 : List Cut := (bittt_node_rpmpmmpppmmmmStage0.coordinate.updates.drop 80).take 4
def bittt_node_rpmpmmpppmmmmStage0CutBox17 : Box := [((mkRat (387261) 1000000), (mkRat (453607) 500000)), ((mkRat (387261) 1000000), (mkRat (453607) 500000)), ((mkRat (50717) 500000), (mkRat (266829) 1000000)), ((mkRat (50717) 500000), (mkRat (396813) 1000000)), ((mkRat (22269) 100000), (mkRat (673081) 1000000)), ((mkRat (115323) 1000000), (mkRat (58801) 100000)), ((mkRat (11109) 50000), (mkRat (314969) 500000)), ((mkRat (336187) 1000000), (mkRat (220169) 250000)), ((mkRat (88657) 125000), 1), ((mkRat (95673) 125000), (mkRat (17613) 20000)), ((mkRat (248913) 500000), (mkRat (440327) 500000)), ((mkRat (442367) 500000), 1), ((mkRat (445131) 1000000), (mkRat (432181) 500000)), ((mkRat (86781) 250000), (mkRat (793321) 1000000))]
theorem bittt_node_rpmpmmpppmmmmStage0Cut17_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0CutBox16 bittt_node_rpmpmmpppmmmmStage0CutData17 = some bittt_node_rpmpmmpppmmmmStage0CutBox17 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0.coordinate.updates = some bittt_node_rpmpmmpppmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmmStage0CutData1 ++ (bittt_node_rpmpmmpppmmmmStage0CutData2 ++ (bittt_node_rpmpmmpppmmmmStage0CutData3 ++ (bittt_node_rpmpmmpppmmmmStage0CutData4 ++ (bittt_node_rpmpmmpppmmmmStage0CutData5 ++ (bittt_node_rpmpmmpppmmmmStage0CutData6 ++ (bittt_node_rpmpmmpppmmmmStage0CutData7 ++ (bittt_node_rpmpmmpppmmmmStage0CutData8 ++ (bittt_node_rpmpmmpppmmmmStage0CutData9 ++ (bittt_node_rpmpmmpppmmmmStage0CutData10 ++ (bittt_node_rpmpmmpppmmmmStage0CutData11 ++ (bittt_node_rpmpmmpppmmmmStage0CutData12 ++ (bittt_node_rpmpmmpppmmmmStage0CutData13 ++ (bittt_node_rpmpmmpppmmmmStage0CutData14 ++ (bittt_node_rpmpmmpppmmmmStage0CutData15 ++ (bittt_node_rpmpmmpppmmmmStage0CutData16 ++ (bittt_node_rpmpmmpppmmmmStage0CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmmStage0CutBox17 = bittt_node_rpmpmmpppmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0Input updates = some bittt_node_rpmpmmpppmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage0Cut16_checked (bittt_node_rpmpmmpppmmmmStage0Cut17_checked))))))))))))))))))

theorem bittt_node_rpmpmmpppmmmmStage0Coordinate_checked :
    bittt_node_rpmpmmpppmmmmStage0.coordinate.check .bittt bittt_node_rpmpmmpppmmmmStage0Input bittt_node_rpmpmmpppmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmmStage0Factors_checked bittt_node_rpmpmmpppmmmmStage0Cuts_checked

theorem bittt_node_rpmpmmpppmmmmStage0_checked : bittt_node_rpmpmmpppmmmmStage0.check .bittt bittt_node_rpmpmmpppmmmmStage0Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmmStage0Signs_checked bittt_node_rpmpmmpppmmmmStage0Area_checked (bittt_node_rpmpmmpppmmmmStage0Records_eq ▸ bittt_node_rpmpmmpppmmmmStage0Coordinate_checked)

def bittt_node_rpmpmmpppmmmmStage1Input : Box := [((mkRat (387261) 1000000), (mkRat (453607) 500000)), ((mkRat (387261) 1000000), (mkRat (453607) 500000)), ((mkRat (50717) 500000), (mkRat (266829) 1000000)), ((mkRat (50717) 500000), (mkRat (396813) 1000000)), ((mkRat (22269) 100000), (mkRat (673081) 1000000)), ((mkRat (115323) 1000000), (mkRat (58801) 100000)), ((mkRat (11109) 50000), (mkRat (314969) 500000)), ((mkRat (336187) 1000000), (mkRat (220169) 250000)), ((mkRat (88657) 125000), 1), ((mkRat (95673) 125000), (mkRat (17613) 20000)), ((mkRat (248913) 500000), (mkRat (440327) 500000)), ((mkRat (442367) 500000), 1), ((mkRat (445131) 1000000), (mkRat (432181) 500000)), ((mkRat (86781) 250000), (mkRat (793321) 1000000))]

def bittt_node_rpmpmmpppmmmmStage1Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))

def bittt_node_rpmpmmpppmmmmStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmmStage1Facts1 : List SFact := bittt_node_rpmpmmpppmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmStage1Facts0
theorem bittt_node_rpmpmmpppmmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts0 bittt_node_rpmpmmpppmmmmStage1SignData1 = some bittt_node_rpmpmmpppmmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmmStage1Facts2 : List SFact := bittt_node_rpmpmmpppmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmStage1Facts1
theorem bittt_node_rpmpmmpppmmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts1 bittt_node_rpmpmmpppmmmmStage1SignData2 = some bittt_node_rpmpmmpppmmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmmStage1Facts3 : List SFact := bittt_node_rpmpmmpppmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmStage1Facts2
theorem bittt_node_rpmpmmpppmmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts2 bittt_node_rpmpmmpppmmmmStage1SignData3 = some bittt_node_rpmpmmpppmmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmmStage1Facts4 : List SFact := bittt_node_rpmpmmpppmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmStage1Facts3
theorem bittt_node_rpmpmmpppmmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts3 bittt_node_rpmpmmpppmmmmStage1SignData4 = some bittt_node_rpmpmmpppmmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmmStage1.signs.drop 32).take 6
def bittt_node_rpmpmmpppmmmmStage1Facts5 : List SFact := bittt_node_rpmpmmpppmmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmStage1Facts4
theorem bittt_node_rpmpmmpppmmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts4 bittt_node_rpmpmmpppmmmmStage1SignData5 = some bittt_node_rpmpmmpppmmmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts0 bittt_node_rpmpmmpppmmmmStage1.signs = some bittt_node_rpmpmmpppmmmmStage1Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmmStage1SignData1 ++ (bittt_node_rpmpmmpppmmmmStage1SignData2 ++ (bittt_node_rpmpmmpppmmmmStage1SignData3 ++ (bittt_node_rpmpmmpppmmmmStage1SignData4 ++ (bittt_node_rpmpmmpppmmmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts0 steps = some bittt_node_rpmpmmpppmmmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmStage1Signs4_checked (bittt_node_rpmpmmpppmmmmStage1Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Seeds_checked : bittt_node_rpmpmmpppmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmStage1Seeds0_checked, bittt_node_rpmpmmpppmmmmStage1Seeds1_checked, bittt_node_rpmpmmpppmmmmStage1Seeds2_checked, bittt_node_rpmpmmpppmmmmStage1Seeds3_checked, bittt_node_rpmpmmpppmmmmStage1Seeds4_checked, bittt_node_rpmpmmpppmmmmStage1Seeds5_checked]

def bittt_node_rpmpmmpppmmmmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (894118784023) 1000000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (7196052631) 20000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (15774281209) 100000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (453607) 500000))⟩,
    ⟨24, false, ((mkRat (453607) 500000))⟩,
    ⟨34, false, ((mkRat (247427785911) 250000000000))⟩,
    ⟨37, false, ((mkRat (50544207931) 62500000000))⟩,
    ⟨38, false, ((mkRat (237375879379) 250000000000))⟩,
    ⟨48, false, ((mkRat (197727972861) 250000000000))⟩,
    ⟨49, false, ((mkRat (103643978023) 125000000000))⟩,
    ⟨345, false, ((mkRat (353019645203) 500000000000))⟩,
    ⟨347, false, ((mkRat (21880531383) 31250000000))⟩,
    ⟨458, false, ((mkRat (34467900597) 50000000000))⟩,
    ⟨39, false, ((mkRat (155677) 250000))⟩,
    ⟨45, true, ((mkRat (87601) 500000))⟩,
    ⟨57, true, ((mkRat (3673) 31250))⟩,
    ⟨58, true, ((mkRat (3673) 31250))⟩,
    ⟨347, true, ((mkRat (145749) 500000))⟩,
    ⟨379, true, ((mkRat (95301) 1000000))⟩,
    ⟨46, true, ((mkRat (140851) 1000000))⟩,
    ⟨78, true, ((mkRat (139969) 1000000))⟩,
    ⟨356, true, ((mkRat (128231) 1000000))⟩,
    ⟨245, true, ((mkRat (117361) 1000000))⟩,
    ⟨89, true, ((mkRat (21801) 125000))⟩,
    ⟨489, true, ((mkRat (97047) 1000000))⟩,
    ⟨479, true, ((mkRat (28581) 200000))⟩,
    ⟨47, true, ((mkRat (376909) 1000000))⟩,
    ⟨49, true, ((mkRat (36441) 100000))⟩,
    ⟨36, true, ((mkRat (314231) 1000000))⟩,
    ⟨39, false, ((mkRat (620407) 1000000))⟩,
    ⟨48, true, ((mkRat (326851) 1000000))⟩,
    ⟨345, true, ((mkRat (314231) 1000000))⟩,
    ⟨347, true, ((mkRat (165603) 500000))⟩,
    ⟨348, true, ((mkRat (283047) 1000000))⟩,
    ⟨359, true, ((mkRat (117061) 1000000))⟩,
    ⟨357, true, ((mkRat (50293) 200000))⟩,
    ⟨678, true, ((mkRat (97413) 1000000))⟩,
    ⟨358, false, ((mkRat (691619) 1000000))⟩,
    ⟨489, true, ((mkRat (35603) 250000))⟩,
    ⟨689, true, ((mkRat (14489) 125000))⟩,
    ⟨45, true, ((mkRat (37731) 200000))⟩,
    ⟨57, true, ((mkRat (29493) 250000))⟩,
    ⟨58, true, ((mkRat (5207) 40000))⟩,
    ⟨345, false, ((mkRat (169763) 250000))⟩,
    ⟨569, true, ((mkRat (11487) 100000))⟩,
    ⟨678, true, ((mkRat (24567) 250000))⟩,
    ⟨46, true, ((mkRat (148291) 1000000))⟩,
    ⟨69, true, ((mkRat (30687) 250000))⟩,
    ⟨39, true, ((mkRat (303061) 1000000))⟩,
    ⟨48, true, ((mkRat (334291) 1000000))⟩,
    ⟨348, true, ((mkRat (82103) 250000))⟩,
    ⟨368, true, ((mkRat (37739) 125000))⟩,
    ⟨459, true, ((mkRat (30087) 100000))⟩,
    ⟨379, true, ((mkRat (48829) 500000))⟩,
    ⟨78, true, ((mkRat (142241) 1000000))⟩,
    ⟨356, true, ((mkRat (6693) 50000))⟩,
    ⟨89, true, ((mkRat (181273) 1000000))⟩,
    ⟨479, true, ((mkRat (38531) 250000))⟩,
    ⟨47, true, ((mkRat (416617) 1000000))⟩,
    ⟨49, true, ((mkRat (366711) 1000000))⟩,
    ⟨36, true, ((mkRat (15993) 50000))⟩,
    ⟨39, false, ((mkRat (12361) 20000))⟩,
    ⟨345, true, ((mkRat (15993) 50000))⟩,
    ⟨347, true, ((mkRat (172391) 500000))⟩,
    ⟨359, true, ((mkRat (60087) 500000))⟩,
    ⟨357, true, ((mkRat (16043) 62500))⟩,
    ⟨358, false, ((mkRat (691107) 1000000))⟩,
    ⟨489, true, ((mkRat (149209) 1000000))⟩,
    ⟨689, true, ((mkRat (59499) 500000))⟩,
    ⟨45, true, ((mkRat (189721) 1000000))⟩,
    ⟨57, true, ((mkRat (59211) 500000))⟩,
    ⟨58, true, ((mkRat (26341) 200000))⟩,
    ⟨345, false, ((mkRat (169467) 250000))⟩,
    ⟨568, true, ((mkRat (128347) 1000000))⟩,
    ⟨569, true, ((mkRat (58721) 500000))⟩,
    ⟨678, true, ((mkRat (98523) 1000000))⟩,
    ⟨46, true, ((mkRat (148697) 1000000))⟩,
    ⟨69, true, ((mkRat (123527) 1000000))⟩,
    ⟨36, true, ((mkRat (161617) 500000))⟩,
    ⟨39, true, ((mkRat (153087) 500000))⟩,
    ⟨48, true, ((mkRat (334697) 1000000))⟩,
    ⟨348, true, ((mkRat (335209) 1000000))⟩,
    ⟨368, true, ((mkRat (152499) 500000))⟩,
    ⟨459, true, ((mkRat (151721) 500000))⟩,
    ⟨379, true, ((mkRat (48981) 500000))⟩,
    ⟨78, true, ((mkRat (36879) 250000))⟩,
    ⟨356, true, ((mkRat (67351) 500000))⟩,
    ⟨89, true, ((mkRat (182877) 1000000))⟩,
    ⟨479, true, ((mkRat (77469) 500000))⟩,
    ⟨47, true, ((mkRat (430193) 1000000))⟩,
    ⟨49, true, ((mkRat (92267) 250000))⟩,
    ⟨39, false, ((mkRat (308873) 500000))⟩,
    ⟨345, true, ((mkRat (160351) 500000))⟩,
    ⟨347, true, ((mkRat (3459) 10000))⟩,
    ⟨359, true, ((mkRat (120577) 1000000))⟩,
    ⟨357, true, ((mkRat (32173) 125000))⟩,
    ⟨358, false, ((mkRat (690579) 1000000))⟩,
    ⟨489, true, ((mkRat (150131) 1000000))⟩,
    ⟨689, true, ((mkRat (11947) 100000))⟩,
    ⟨49, false, ((mkRat (828669) 1000000))⟩,
    ⟨45, true, ((mkRat (190169) 1000000))⟩,
    ⟨57, true, ((mkRat (1481) 12500))⟩,
    ⟨58, true, ((mkRat (132011) 1000000))⟩,
    ⟨345, false, ((mkRat (338857) 500000))⟩,
    ⟨568, true, ((mkRat (1289) 10000))⟩,
    ⟨569, true, ((mkRat (7359) 62500))⟩,
    ⟨678, true, ((mkRat (49559) 500000))⟩,
    ⟨46, true, ((mkRat (18599) 125000))⟩,
    ⟨69, true, ((mkRat (24801) 200000))⟩,
    ⟨36, true, ((mkRat (323877) 1000000))⟩,
    ⟨39, true, ((mkRat (306577) 1000000))⟩,
    ⟨48, true, ((mkRat (41849) 125000))⟩,
    ⟨348, true, ((mkRat (336131) 1000000))⟩,
    ⟨368, true, ((mkRat (30547) 100000))⟩,
    ⟨459, true, ((mkRat (4746) 15625))⟩,
    ⟨379, true, ((mkRat (49001) 500000))⟩,
    ⟨78, true, ((mkRat (149319) 1000000))⟩,
    ⟨356, true, ((mkRat (134837) 1000000))⟩,
    ⟨89, true, ((mkRat (183239) 1000000))⟩,
    ⟨479, true, ((mkRat (155053) 1000000))⟩,
    ⟨47, true, ((mkRat (431311) 1000000))⟩,
    ⟨49, true, ((mkRat (92343) 250000))⟩,
    ⟨39, false, ((mkRat (308853) 500000))⟩,
    ⟨345, true, ((mkRat (320837) 1000000))⟩,
    ⟨347, true, ((mkRat (69211) 200000))⟩,
    ⟨359, true, ((mkRat (120629) 1000000))⟩,
    ⟨357, true, ((mkRat (257493) 1000000))⟩,
    ⟨358, false, ((mkRat (69051) 100000))⟩,
    ⟨489, true, ((mkRat (7513) 50000))⟩,
    ⟨689, true, ((mkRat (119753) 1000000))⟩,
    ⟨49, false, ((mkRat (165717) 200000))⟩,
    ⟨45, true, ((mkRat (190227) 1000000))⟩,
    ⟨57, true, ((mkRat (14811) 125000))⟩,
    ⟨58, true, ((mkRat (66037) 500000))⟩,
    ⟨345, false, ((mkRat (338847) 500000))⟩,
    ⟨568, true, ((mkRat (16127) 125000))⟩,
    ⟨569, true, ((mkRat (5889) 50000))⟩,
    ⟨678, true, ((mkRat (99321) 1000000))⟩,
    ⟨46, true, ((mkRat (37201) 250000))⟩,
    ⟨69, true, ((mkRat (24819) 200000))⟩,
    ⟨36, true, ((mkRat (81003) 250000))⟩,
    ⟨39, true, ((mkRat (306629) 1000000))⟩,
    ⟨48, true, ((mkRat (83701) 250000))⟩,
    ⟨348, true, ((mkRat (16813) 50000))⟩,
    ⟨368, true, ((mkRat (305753) 1000000))⟩,
    ⟨459, true, ((mkRat (15189) 50000))⟩,
    ⟨379, true, ((mkRat (98007) 1000000))⟩,
    ⟨78, true, ((mkRat (149467) 1000000))⟩,
    ⟨356, true, ((mkRat (6743) 50000))⟩,
    ⟨89, true, ((mkRat (45819) 250000))⟩,
    ⟨479, true, ((mkRat (38767) 250000))⟩,
    ⟨47, true, ((mkRat (215733) 500000))⟩,
    ⟨49, true, ((mkRat (92353) 250000))⟩,
    ⟨39, false, ((mkRat (617701) 1000000))⟩,
    ⟨345, true, ((mkRat (16043) 50000))⟩,
    ⟨347, true, ((mkRat (13843) 40000))⟩,
    ⟨359, true, ((mkRat (24127) 200000))⟩,
    ⟨357, true, ((mkRat (257511) 1000000))⟩,
    ⟨358, false, ((mkRat (690501) 1000000))⟩,
    ⟨489, true, ((mkRat (75139) 500000))⟩,
    ⟨689, true, ((mkRat (59931) 500000))⟩,
    ⟨49, false, ((mkRat (414287) 500000))⟩,
    ⟨45, true, ((mkRat (38047) 200000))⟩,
    ⟨57, true, ((mkRat (118489) 1000000))⟩,
    ⟨58, true, ((mkRat (132081) 1000000))⟩,
    ⟨345, false, ((mkRat (677691) 1000000))⟩,
    ⟨569, true, ((mkRat (14723) 125000))⟩,
    ⟨679, true, ((mkRat (50149) 500000))⟩,
    ⟨678, true, ((mkRat (99337) 1000000))⟩,
    ⟨46, true, ((mkRat (74403) 500000))⟩,
    ⟨69, true, ((mkRat (124113) 1000000))⟩,
    ⟨39, true, ((mkRat (61327) 200000))⟩,
    ⟨48, true, ((mkRat (167403) 500000))⟩,
    ⟨348, true, ((mkRat (168139) 500000))⟩,
    ⟨368, true, ((mkRat (152931) 500000))⟩,
    ⟨459, true, ((mkRat (37973) 125000))⟩,
    ⟨379, true, ((mkRat (12251) 125000))⟩,
    ⟨78, true, ((mkRat (9343) 62500))⟩,
    ⟨356, true, ((mkRat (134863) 1000000))⟩,
    ⟨89, true, ((mkRat (183281) 1000000))⟩,
    ⟨479, true, ((mkRat (155071) 1000000))⟩,
    ⟨47, true, ((mkRat (215743) 500000))⟩,
    ⟨49, true, ((mkRat (369417) 1000000))⟩,
    ⟨39, false, ((mkRat (6177) 10000))⟩,
    ⟨345, true, ((mkRat (320863) 1000000))⟩,
    ⟨347, true, ((mkRat (346079) 1000000))⟩,
    ⟨367, true, ((mkRat (145653) 500000))⟩,
    ⟨359, true, ((mkRat (30159) 250000))⟩,
    ⟨689, true, ((mkRat (119881) 1000000))⟩,
    ⟨49, false, ((mkRat (828573) 1000000))⟩,
    ⟨45, true, ((mkRat (47559) 250000))⟩,
    ⟨58, true, ((mkRat (66041) 500000))⟩,
    ⟨569, true, ((mkRat (23557) 200000))⟩,
    ⟨678, true, ((mkRat (4967) 50000))⟩,
    ⟨24, true, ((mkRat (400597) 1000000))⟩,
    ⟨39, true, ((mkRat (76659) 250000))⟩,
    ⟨368, true, ((mkRat (305881) 1000000))⟩,
    ⟨459, true, ((mkRat (60757) 200000))⟩,
    ⟨356, true, ((mkRat (8429) 62500))⟩,
    ⟨257, true, ((mkRat (971) 6250))⟩,
    ⟨27, true, ((mkRat (366849) 1000000))⟩,
    ⟨345, true, ((mkRat (10027) 31250))⟩,
    ⟨13, true, ((mkRat (400597) 1000000))⟩,
    ⟨357, true, ((mkRat (128757) 500000))⟩,
    ⟨689, true, ((mkRat (29971) 250000))⟩,
    ⟨368, true, ((mkRat (76471) 250000))⟩,
    ⟨689, true, ((mkRat (23977) 200000))⟩,
    ⟨568, true, ((mkRat (129099) 1000000))⟩,
    ⟨36, true, ((mkRat (81027) 250000))⟩]
theorem bittt_node_rpmpmmpppmmmmStage1Records_eq : bittt_node_rpmpmmpppmmmmStage1Records = bittt_node_rpmpmmpppmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmmStage1Area0_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Area1_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Area2_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Area3_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Area4_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Area5_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Area6_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Area7_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Area8_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Area9_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Area10_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Area11_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Area12_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Area13_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Area14_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Area15_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Area16_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records (192,4) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Area_checked :
    bittt_node_rpmpmmpppmmmmStage1.area.check .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 4)] bittt_node_rpmpmmpppmmmmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmStage1Area0_checked, bittt_node_rpmpmmpppmmmmStage1Area1_checked, bittt_node_rpmpmmpppmmmmStage1Area2_checked, bittt_node_rpmpmmpppmmmmStage1Area3_checked, bittt_node_rpmpmmpppmmmmStage1Area4_checked, bittt_node_rpmpmmpppmmmmStage1Area5_checked, bittt_node_rpmpmmpppmmmmStage1Area6_checked, bittt_node_rpmpmmpppmmmmStage1Area7_checked, bittt_node_rpmpmmpppmmmmStage1Area8_checked, bittt_node_rpmpmmpppmmmmStage1Area9_checked, bittt_node_rpmpmmpppmmmmStage1Area10_checked, bittt_node_rpmpmmpppmmmmStage1Area11_checked, bittt_node_rpmpmmpppmmmmStage1Area12_checked, bittt_node_rpmpmmpppmmmmStage1Area13_checked, bittt_node_rpmpmmpppmmmmStage1Area14_checked, bittt_node_rpmpmmpppmmmmStage1Area15_checked, bittt_node_rpmpmmpppmmmmStage1Area16_checked]

theorem bittt_node_rpmpmmpppmmmmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Factors3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmStage1.coordinate.factors (24,2)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Factors_checked : bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmStage1Factors0_checked, bittt_node_rpmpmmpppmmmmStage1Factors1_checked, bittt_node_rpmpmmpppmmmmStage1Factors2_checked, bittt_node_rpmpmmpppmmmmStage1Factors3_checked]

def bittt_node_rpmpmmpppmmmmStage1CutData1 : List Cut := (bittt_node_rpmpmmpppmmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmmStage1CutBox1 : Box := [((mkRat (400597) 1000000), (mkRat (453607) 500000)), ((mkRat (208283) 500000), (mkRat (453607) 500000)), ((mkRat (102511) 1000000), (mkRat (65791) 250000)), ((mkRat (50717) 500000), (mkRat (396813) 1000000)), ((mkRat (22269) 100000), (mkRat (673081) 1000000)), ((mkRat (115323) 1000000), (mkRat (58801) 100000)), ((mkRat (11109) 50000), (mkRat (314969) 500000)), ((mkRat (336187) 1000000), (mkRat (220169) 250000)), ((mkRat (88657) 125000), 1), ((mkRat (383353) 500000), (mkRat (17613) 20000)), ((mkRat (248913) 500000), (mkRat (440327) 500000)), ((mkRat (442367) 500000), 1), ((mkRat (445131) 1000000), (mkRat (432181) 500000)), ((mkRat (86781) 250000), (mkRat (793321) 1000000))]
theorem bittt_node_rpmpmmpppmmmmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1CutData1 = some bittt_node_rpmpmmpppmmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1CutData2 : List Cut := (bittt_node_rpmpmmpppmmmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmmStage1CutBox2 : Box := [((mkRat (400597) 1000000), (mkRat (56393) 62500)), ((mkRat (208283) 500000), (mkRat (453607) 500000)), ((mkRat (102511) 1000000), (mkRat (65791) 250000)), ((mkRat (102511) 1000000), (mkRat (396813) 1000000)), ((mkRat (22269) 100000), (mkRat (673081) 1000000)), ((mkRat (115323) 1000000), (mkRat (58801) 100000)), ((mkRat (11109) 50000), (mkRat (314969) 500000)), ((mkRat (336187) 1000000), (mkRat (220169) 250000)), ((mkRat (88657) 125000), 1), ((mkRat (383353) 500000), (mkRat (880459) 1000000)), ((mkRat (501149) 1000000), (mkRat (176097) 200000)), ((mkRat (442367) 500000), 1), ((mkRat (445131) 1000000), (mkRat (432181) 500000)), ((mkRat (86781) 250000), (mkRat (793321) 1000000))]
theorem bittt_node_rpmpmmpppmmmmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1CutBox1 bittt_node_rpmpmmpppmmmmStage1CutData2 = some bittt_node_rpmpmmpppmmmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1CutData3 : List Cut := (bittt_node_rpmpmmpppmmmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmmStage1CutBox3 : Box := [((mkRat (400597) 1000000), (mkRat (56393) 62500)), ((mkRat (208283) 500000), (mkRat (453607) 500000)), ((mkRat (102511) 1000000), (mkRat (65791) 250000)), ((mkRat (102511) 1000000), (mkRat (396813) 1000000)), ((mkRat (22269) 100000), (mkRat (83623) 125000)), ((mkRat (115323) 1000000), (mkRat (72287) 125000)), ((mkRat (11109) 50000), (mkRat (312773) 500000)), ((mkRat (336187) 1000000), (mkRat (880459) 1000000)), ((mkRat (88657) 125000), 1), ((mkRat (383353) 500000), (mkRat (880459) 1000000)), ((mkRat (501149) 1000000), (mkRat (176097) 200000)), ((mkRat (442367) 500000), 1), ((mkRat (445131) 1000000), (mkRat (432181) 500000)), ((mkRat (86781) 250000), (mkRat (390791) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1CutBox2 bittt_node_rpmpmmpppmmmmStage1CutData3 = some bittt_node_rpmpmmpppmmmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1CutData4 : List Cut := (bittt_node_rpmpmmpppmmmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmmStage1CutBox4 : Box := [((mkRat (400597) 1000000), (mkRat (56393) 62500)), ((mkRat (208283) 500000), (mkRat (453607) 500000)), ((mkRat (102511) 1000000), (mkRat (65791) 250000)), ((mkRat (102511) 1000000), (mkRat (396813) 1000000)), ((mkRat (227881) 1000000), (mkRat (83623) 125000)), ((mkRat (28957) 250000), (mkRat (72287) 125000)), ((mkRat (223873) 1000000), (mkRat (312773) 500000)), ((mkRat (347057) 1000000), (mkRat (880459) 1000000)), ((mkRat (88657) 125000), 1), ((mkRat (383353) 500000), (mkRat (880459) 1000000)), ((mkRat (501149) 1000000), (mkRat (176097) 200000)), ((mkRat (442367) 500000), 1), ((mkRat (445131) 1000000), (mkRat (215951) 250000)), ((mkRat (86781) 250000), (mkRat (390791) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1CutBox3 bittt_node_rpmpmmpppmmmmStage1CutData4 = some bittt_node_rpmpmmpppmmmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1CutData5 : List Cut := (bittt_node_rpmpmmpppmmmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmmStage1CutBox5 : Box := [((mkRat (208283) 500000), (mkRat (56393) 62500)), ((mkRat (208283) 500000), (mkRat (56393) 62500)), ((mkRat (102511) 1000000), (mkRat (65791) 250000)), ((mkRat (102511) 1000000), (mkRat (396089) 1000000)), ((mkRat (227881) 1000000), (mkRat (83623) 125000)), ((mkRat (28957) 250000), (mkRat (72287) 125000)), ((mkRat (223873) 1000000), (mkRat (312773) 500000)), ((mkRat (347057) 1000000), (mkRat (880459) 1000000)), ((mkRat (88657) 125000), 1), ((mkRat (383353) 500000), (mkRat (880459) 1000000)), ((mkRat (501149) 1000000), (mkRat (176097) 200000)), ((mkRat (442367) 500000), 1), ((mkRat (238531) 500000), (mkRat (215951) 250000)), ((mkRat (176133) 500000), (mkRat (390791) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1CutBox4 bittt_node_rpmpmmpppmmmmStage1CutData5 = some bittt_node_rpmpmmpppmmmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1CutData6 : List Cut := (bittt_node_rpmpmmpppmmmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmmStage1CutBox6 : Box := [((mkRat (208283) 500000), (mkRat (56393) 62500)), ((mkRat (208283) 500000), (mkRat (56393) 62500)), ((mkRat (103071) 1000000), (mkRat (65791) 250000)), ((mkRat (102511) 1000000), (mkRat (396089) 1000000)), ((mkRat (227881) 1000000), (mkRat (167209) 250000)), ((mkRat (28957) 250000), (mkRat (72287) 125000)), ((mkRat (223873) 1000000), (mkRat (312773) 500000)), ((mkRat (347057) 1000000), (mkRat (880459) 1000000)), ((mkRat (3551) 5000), 1), ((mkRat (383353) 500000), (mkRat (880459) 1000000)), ((mkRat (501149) 1000000), (mkRat (176091) 200000)), ((mkRat (886251) 1000000), 1), ((mkRat (238531) 500000), (mkRat (215951) 250000)), ((mkRat (176133) 500000), (mkRat (390791) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1CutBox5 bittt_node_rpmpmmpppmmmmStage1CutData6 = some bittt_node_rpmpmmpppmmmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1CutData7 : List Cut := (bittt_node_rpmpmmpppmmmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmmStage1CutBox7 : Box := [((mkRat (208283) 500000), (mkRat (56393) 62500)), ((mkRat (26041) 62500), (mkRat (56393) 62500)), ((mkRat (103071) 1000000), (mkRat (52509) 200000)), ((mkRat (103071) 1000000), (mkRat (396089) 1000000)), ((mkRat (227881) 1000000), (mkRat (167209) 250000)), ((mkRat (28957) 250000), (mkRat (72287) 125000)), ((mkRat (223873) 1000000), (mkRat (312773) 500000)), ((mkRat (347057) 1000000), (mkRat (880459) 1000000)), ((mkRat (3551) 5000), 1), ((mkRat (767201) 1000000), (mkRat (880459) 1000000)), ((mkRat (501149) 1000000), (mkRat (880369) 1000000)), ((mkRat (886251) 1000000), 1), ((mkRat (238531) 500000), (mkRat (215951) 250000)), ((mkRat (176133) 500000), (mkRat (390791) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1CutBox6 bittt_node_rpmpmmpppmmmmStage1CutData7 = some bittt_node_rpmpmmpppmmmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1CutData8 : List Cut := (bittt_node_rpmpmmpppmmmmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmmmmStage1CutBox8 : Box := [((mkRat (208283) 500000), (mkRat (900997) 1000000)), ((mkRat (26041) 62500), (mkRat (56393) 62500)), ((mkRat (103071) 1000000), (mkRat (52509) 200000)), ((mkRat (103071) 1000000), (mkRat (396089) 1000000)), ((mkRat (227881) 1000000), (mkRat (668701) 1000000)), ((mkRat (28957) 250000), (mkRat (570371) 1000000)), ((mkRat (223873) 1000000), (mkRat (312773) 500000)), ((mkRat (347057) 1000000), (mkRat (880459) 1000000)), ((mkRat (3551) 5000), 1), ((mkRat (767201) 1000000), (mkRat (176071) 200000)), ((mkRat (502557) 1000000), (mkRat (880369) 1000000)), ((mkRat (886251) 1000000), 1), ((mkRat (238531) 500000), (mkRat (215951) 250000)), ((mkRat (176133) 500000), (mkRat (390791) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1CutBox7 bittt_node_rpmpmmpppmmmmStage1CutData8 = some bittt_node_rpmpmmpppmmmmStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1CutData9 : List Cut := (bittt_node_rpmpmmpppmmmmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmmmmStage1CutBox9 : Box := [((mkRat (208283) 500000), (mkRat (900997) 1000000)), ((mkRat (26041) 62500), (mkRat (56393) 62500)), ((mkRat (103071) 1000000), (mkRat (52509) 200000)), ((mkRat (103071) 1000000), (mkRat (396089) 1000000)), ((mkRat (227881) 1000000), (mkRat (668701) 1000000)), ((mkRat (28957) 250000), (mkRat (570371) 1000000)), ((mkRat (225143) 1000000), (mkRat (312613) 500000)), ((mkRat (347057) 1000000), (mkRat (176071) 200000)), ((mkRat (3551) 5000), 1), ((mkRat (767201) 1000000), (mkRat (176071) 200000)), ((mkRat (502557) 1000000), (mkRat (880369) 1000000)), ((mkRat (886251) 1000000), 1), ((mkRat (238531) 500000), (mkRat (215769) 250000)), ((mkRat (176133) 500000), (mkRat (777221) 1000000))]
theorem bittt_node_rpmpmmpppmmmmStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1CutBox8 bittt_node_rpmpmmpppmmmmStage1CutData9 = some bittt_node_rpmpmmpppmmmmStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1CutData10 : List Cut := (bittt_node_rpmpmmpppmmmmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmmmmStage1CutBox10 : Box := [((mkRat (208283) 500000), (mkRat (900997) 1000000)), ((mkRat (26041) 62500), (mkRat (56393) 62500)), ((mkRat (103071) 1000000), (mkRat (52509) 200000)), ((mkRat (103071) 1000000), (mkRat (396089) 1000000)), ((mkRat (57141) 250000), (mkRat (668701) 1000000)), ((mkRat (116487) 1000000), (mkRat (570371) 1000000)), ((mkRat (225143) 1000000), (mkRat (312613) 500000)), ((mkRat (347313) 1000000), (mkRat (176071) 200000)), ((mkRat (3551) 5000), 1), ((mkRat (767201) 1000000), (mkRat (176071) 200000)), ((mkRat (502557) 1000000), (mkRat (880369) 1000000)), ((mkRat (886251) 1000000), 1), ((mkRat (478551) 1000000), (mkRat (215769) 250000)), ((mkRat (355807) 1000000), (mkRat (777221) 1000000))]
theorem bittt_node_rpmpmmpppmmmmStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1CutBox9 bittt_node_rpmpmmpppmmmmStage1CutData10 = some bittt_node_rpmpmmpppmmmmStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1CutData11 : List Cut := (bittt_node_rpmpmmpppmmmmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmmmmStage1CutBox11 : Box := [((mkRat (26041) 62500), (mkRat (900997) 1000000)), ((mkRat (26041) 62500), (mkRat (900997) 1000000)), ((mkRat (103071) 1000000), (mkRat (52509) 200000)), ((mkRat (103071) 1000000), (mkRat (6183) 15625)), ((mkRat (57141) 250000), (mkRat (83443) 125000)), ((mkRat (116487) 1000000), (mkRat (570371) 1000000)), ((mkRat (225143) 1000000), (mkRat (312613) 500000)), ((mkRat (347313) 1000000), (mkRat (176071) 200000)), ((mkRat (3551) 5000), 1), ((mkRat (767201) 1000000), (mkRat (176071) 200000)), ((mkRat (502557) 1000000), (mkRat (880353) 1000000)), ((mkRat (886251) 1000000), 1), ((mkRat (478551) 1000000), (mkRat (215769) 250000)), ((mkRat (355807) 1000000), (mkRat (777221) 1000000))]
theorem bittt_node_rpmpmmpppmmmmStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1CutBox10 bittt_node_rpmpmmpppmmmmStage1CutData11 = some bittt_node_rpmpmmpppmmmmStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1CutData12 : List Cut := (bittt_node_rpmpmmpppmmmmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmmmmStage1CutBox12 : Box := [((mkRat (26041) 62500), (mkRat (900997) 1000000)), ((mkRat (83341) 200000), (mkRat (900997) 1000000)), ((mkRat (51609) 500000), (mkRat (262217) 1000000)), ((mkRat (103071) 1000000), (mkRat (6183) 15625)), ((mkRat (57141) 250000), (mkRat (83443) 125000)), ((mkRat (116487) 1000000), (mkRat (570371) 1000000)), ((mkRat (225143) 1000000), (mkRat (312613) 500000)), ((mkRat (347313) 1000000), (mkRat (176071) 200000)), ((mkRat (710691) 1000000), 1), ((mkRat (767201) 1000000), (mkRat (176071) 200000)), ((mkRat (502557) 1000000), (mkRat (880353) 1000000)), ((mkRat (13857) 15625), 1), ((mkRat (478551) 1000000), (mkRat (215769) 250000)), ((mkRat (355807) 1000000), (mkRat (777221) 1000000))]
theorem bittt_node_rpmpmmpppmmmmStage1Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1CutBox11 bittt_node_rpmpmmpppmmmmStage1CutData12 = some bittt_node_rpmpmmpppmmmmStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1CutData13 : List Cut := (bittt_node_rpmpmmpppmmmmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpppmmmmStage1CutBox13 : Box := [((mkRat (26041) 62500), (mkRat (900997) 1000000)), ((mkRat (83341) 200000), (mkRat (900997) 1000000)), ((mkRat (51609) 500000), (mkRat (262217) 1000000)), ((mkRat (51609) 500000), (mkRat (6183) 15625)), ((mkRat (57141) 250000), (mkRat (83443) 125000)), ((mkRat (116487) 1000000), (mkRat (570371) 1000000)), ((mkRat (225143) 1000000), (mkRat (312613) 500000)), ((mkRat (347313) 1000000), (mkRat (176071) 200000)), ((mkRat (710691) 1000000), 1), ((mkRat (191839) 250000), (mkRat (880327) 1000000)), ((mkRat (50297) 100000), (mkRat (88033) 100000)), ((mkRat (13857) 15625), 1), ((mkRat (478551) 1000000), (mkRat (215769) 250000)), ((mkRat (355807) 1000000), (mkRat (777221) 1000000))]
theorem bittt_node_rpmpmmpppmmmmStage1Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1CutBox12 bittt_node_rpmpmmpppmmmmStage1CutData13 = some bittt_node_rpmpmmpppmmmmStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1CutData14 : List Cut := (bittt_node_rpmpmmpppmmmmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpppmmmmStage1CutBox14 : Box := [((mkRat (26041) 62500), (mkRat (90049) 100000)), ((mkRat (83341) 200000), (mkRat (900997) 1000000)), ((mkRat (51609) 500000), (mkRat (262217) 1000000)), ((mkRat (51609) 500000), (mkRat (6183) 15625)), ((mkRat (57141) 250000), (mkRat (83443) 125000)), ((mkRat (116487) 1000000), (mkRat (142209) 250000)), ((mkRat (225143) 1000000), (mkRat (312571) 500000)), ((mkRat (347313) 1000000), (mkRat (880327) 1000000)), ((mkRat (710691) 1000000), 1), ((mkRat (191839) 250000), (mkRat (880327) 1000000)), ((mkRat (50297) 100000), (mkRat (88033) 100000)), ((mkRat (13857) 15625), 1), ((mkRat (478551) 1000000), (mkRat (215769) 250000)), ((mkRat (355807) 1000000), (mkRat (388497) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage1Cut14_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1CutBox13 bittt_node_rpmpmmpppmmmmStage1CutData14 = some bittt_node_rpmpmmpppmmmmStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1CutData15 : List Cut := (bittt_node_rpmpmmpppmmmmStage1.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpppmmmmStage1CutBox15 : Box := [((mkRat (26041) 62500), (mkRat (90049) 100000)), ((mkRat (83341) 200000), (mkRat (900997) 1000000)), ((mkRat (51609) 500000), (mkRat (262217) 1000000)), ((mkRat (51609) 500000), (mkRat (6183) 15625)), ((mkRat (2859) 12500), (mkRat (83443) 125000)), ((mkRat (116591) 1000000), (mkRat (142209) 250000)), ((mkRat (225457) 1000000), (mkRat (312571) 500000)), ((mkRat (347379) 1000000), (mkRat (880327) 1000000)), ((mkRat (710691) 1000000), 1), ((mkRat (191839) 250000), (mkRat (880327) 1000000)), ((mkRat (50297) 100000), (mkRat (88033) 100000)), ((mkRat (13857) 15625), 1), ((mkRat (478551) 1000000), (mkRat (86259) 100000)), ((mkRat (355807) 1000000), (mkRat (388497) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage1Cut15_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1CutBox14 bittt_node_rpmpmmpppmmmmStage1CutData15 = some bittt_node_rpmpmmpppmmmmStage1CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1CutData16 : List Cut := (bittt_node_rpmpmmpppmmmmStage1.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmpppmmmmStage1CutBox16 : Box := [((mkRat (83341) 200000), (mkRat (90049) 100000)), ((mkRat (83341) 200000), (mkRat (90049) 100000)), ((mkRat (51609) 500000), (mkRat (262217) 1000000)), ((mkRat (51609) 500000), (mkRat (395613) 1000000)), ((mkRat (2859) 12500), (mkRat (83443) 125000)), ((mkRat (116591) 1000000), (mkRat (142209) 250000)), ((mkRat (225457) 1000000), (mkRat (312571) 500000)), ((mkRat (347379) 1000000), (mkRat (880327) 1000000)), ((mkRat (710691) 1000000), 1), ((mkRat (191839) 250000), (mkRat (880327) 1000000)), ((mkRat (50297) 100000), (mkRat (88033) 100000)), ((mkRat (13857) 15625), 1), ((mkRat (478777) 1000000), (mkRat (86259) 100000)), ((mkRat (356031) 1000000), (mkRat (388497) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage1Cut16_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1CutBox15 bittt_node_rpmpmmpppmmmmStage1CutData16 = some bittt_node_rpmpmmpppmmmmStage1CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmStage1CutData17 : List Cut := (bittt_node_rpmpmmpppmmmmStage1.coordinate.updates.drop 80).take 3
def bittt_node_rpmpmmpppmmmmStage1CutBox17 : Box := [((mkRat (83341) 200000), (mkRat (90049) 100000)), ((mkRat (83341) 200000), (mkRat (90049) 100000)), ((mkRat (51609) 500000), (mkRat (262217) 1000000)), ((mkRat (51609) 500000), (mkRat (395613) 1000000)), ((mkRat (2859) 12500), (mkRat (20847) 31250)), ((mkRat (116591) 1000000), (mkRat (142209) 250000)), ((mkRat (225457) 1000000), (mkRat (312571) 500000)), ((mkRat (347379) 1000000), (mkRat (880327) 1000000)), ((mkRat (35541) 50000), 1), ((mkRat (191839) 250000), (mkRat (880327) 1000000)), ((mkRat (50297) 100000), (mkRat (88033) 100000)), ((mkRat (887029) 1000000), 1), ((mkRat (478777) 1000000), (mkRat (86259) 100000)), ((mkRat (356031) 1000000), (mkRat (388497) 500000))]
theorem bittt_node_rpmpmmpppmmmmStage1Cut17_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1CutBox16 bittt_node_rpmpmmpppmmmmStage1CutData17 = some bittt_node_rpmpmmpppmmmmStage1CutBox17 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1.coordinate.updates = some bittt_node_rpmpmmpppmmmmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmmStage1CutData1 ++ (bittt_node_rpmpmmpppmmmmStage1CutData2 ++ (bittt_node_rpmpmmpppmmmmStage1CutData3 ++ (bittt_node_rpmpmmpppmmmmStage1CutData4 ++ (bittt_node_rpmpmmpppmmmmStage1CutData5 ++ (bittt_node_rpmpmmpppmmmmStage1CutData6 ++ (bittt_node_rpmpmmpppmmmmStage1CutData7 ++ (bittt_node_rpmpmmpppmmmmStage1CutData8 ++ (bittt_node_rpmpmmpppmmmmStage1CutData9 ++ (bittt_node_rpmpmmpppmmmmStage1CutData10 ++ (bittt_node_rpmpmmpppmmmmStage1CutData11 ++ (bittt_node_rpmpmmpppmmmmStage1CutData12 ++ (bittt_node_rpmpmmpppmmmmStage1CutData13 ++ (bittt_node_rpmpmmpppmmmmStage1CutData14 ++ (bittt_node_rpmpmmpppmmmmStage1CutData15 ++ (bittt_node_rpmpmmpppmmmmStage1CutData16 ++ (bittt_node_rpmpmmpppmmmmStage1CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmmStage1CutBox17 = bittt_node_rpmpmmpppmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1Input updates = some bittt_node_rpmpmmpppmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage1Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage1Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmStage1Cut16_checked (bittt_node_rpmpmmpppmmmmStage1Cut17_checked))))))))))))))))))

theorem bittt_node_rpmpmmpppmmmmStage1Coordinate_checked :
    bittt_node_rpmpmmpppmmmmStage1.coordinate.check .bittt bittt_node_rpmpmmpppmmmmStage1Input bittt_node_rpmpmmpppmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmmStage1Factors_checked bittt_node_rpmpmmpppmmmmStage1Cuts_checked

theorem bittt_node_rpmpmmpppmmmmStage1_checked : bittt_node_rpmpmmpppmmmmStage1.check .bittt bittt_node_rpmpmmpppmmmmStage1Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmmStage1Signs_checked bittt_node_rpmpmmpppmmmmStage1Area_checked (bittt_node_rpmpmmpppmmmmStage1Records_eq ▸ bittt_node_rpmpmmpppmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
