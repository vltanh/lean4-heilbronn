module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-1910725329) 45350000000)),
    .box (0, 4, 9) false ((mkRat (1742809847) 226750000000)),
    .box (2, 5, 7) false ((mkRat (8475698781) 125000000000)),
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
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
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 8⟩ ((1, 6, 8), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
    ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (166397) 500000))),
    (.floor (0, 2, 8) true, ((mkRat (100394465171) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.floor (0, 3, 8) true, ((mkRat (7039044363) 28343750000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (739824113) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 5, 8) false .box, ((mkRat (587549469507) 1000000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (90828040103) 113375000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (86584961603) 113375000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 1, 8) 6), [44, 28, 17], ⟨areaIndex (0, 1, 6), false, ((mkRat (348077) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [48, 38, 17], ⟨areaIndex (0, 4, 6), false, ((mkRat (160011) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 8⟩), [9, 3, 1, 15, 48], ⟨areaIndex (0, 1, 5), true, ((mkRat (21909) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [5, 15, 6, 9, 48], ⟨areaIndex (0, 2, 5), true, ((mkRat (4219) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [7, 17, 8, 10, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (22279) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [21, 55, 27, 0, 53], ⟨areaIndex (1, 3, 5), true, ((mkRat (53673) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 58, 57, 46], ⟨areaIndex (1, 3, 6), true, ((mkRat (1131) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [30, 7, 31, 4, 51], ⟨areaIndex (0, 3, 7), true, ((mkRat (136029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 1, 25, 7, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [31, 12, 39, 7, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (141037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 12, 39, 8, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (3061) 25000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 7, 59, 9, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (75859) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [18, 15, 22, 6, 19, 12, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (24749) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 5), [61, 15, 22, 8, 64, 12, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (92657) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [64, 17, 34, 3, 27, 8, 49], ⟨areaIndex (1, 3, 6), true, ((mkRat (173173) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [66, 17, 37, 8, 34, 12, 49], ⟨areaIndex (3, 4, 6), true, ((mkRat (178491) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [62, 55, 12, 64, 8, 22, 45], ⟨areaIndex (1, 5, 8), true, ((mkRat (160677) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [62, 2, 12, 67, 8, 23, 45], ⟨areaIndex (1, 6, 8), true, ((mkRat (223913) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [7, 29, 31, 3, 60, 25, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (147607) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [61, 14, 7, 27, 1, 34, 41], ⟨areaIndex (4, 5, 6), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [62, 14, 12, 34, 8, 72, 45], ⟨areaIndex (5, 6, 8), true, ((mkRat (29047) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [27, 55, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (59109) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [70, 44, 17], ⟨areaIndex (0, 1, 6), false, ((mkRat (565241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [65, 56, 9], ⟨areaIndex (0, 2, 4), true, ((mkRat (351753) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [31, 7, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [62, 7, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (36761) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 57, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (45529) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [72, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (71071) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [48, 80, 17], ⟨areaIndex (4, 6, 8), false, ((mkRat (11219) 25000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [14, 17, 73], ⟨areaIndex (0, 5, 8), true, ((mkRat (75547) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [41, 67, 57, 74, 11, 24, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (15753) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [41, 67, 57, 74, 12, 25, 62], ⟨areaIndex (4, 6, 8), true, ((mkRat (63239) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 67, 57, 74, 13, 26, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (12521) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [75, 27, 14, 55, 7, 61, 68], ⟨areaIndex (3, 4, 5), true, ((mkRat (31647) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [75, 27, 14, 55, 11, 24, 83], ⟨areaIndex (4, 5, 7), true, ((mkRat (222707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [75, 27, 14, 55, 12, 25, 84], ⟨areaIndex (4, 5, 8), true, ((mkRat (222883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [75, 27, 14, 55, 13, 26, 85], ⟨areaIndex (4, 5, 9), true, ((mkRat (25969) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [45, 86, 9, 79, 45], ⟨areaIndex (0, 3, 5), false, ((mkRat (25807) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [45, 86, 9, 79, 78, 48], ⟨areaIndex (0, 5, 8), false, ((mkRat (127501) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [45, 86, 9, 79, 63, 35, 39], ⟨areaIndex (5, 7, 8), true, ((mkRat (50259) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 8, true⟩, [90, 34, 14, 57, 3, 71, 69], ⟨areaIndex (1, 6, 8), true, ((mkRat (128473) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [90, 34, 14, 57, 11, 31, 87], ⟨areaIndex (4, 6, 7), true, ((mkRat (74689) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [90, 34, 14, 57, 12, 62, 88], ⟨areaIndex (4, 6, 8), true, ((mkRat (11973) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [90, 34, 14, 57, 63, 35, 92], ⟨areaIndex (6, 7, 8), true, ((mkRat (2483) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 1, true⟩, [48, 88, 82, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (22431) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 2, false⟩, [48, 88, 82, 9, 76, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (75643) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 1, false⟩, [48, 95, 17, 80, 42, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (254243) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, false⟩, [48, 95, 17, 80, 7, 78], ⟨areaIndex (0, 3, 6), true, ((mkRat (195563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [48, 95, 17, 80, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (433719) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [19, 98, 97], ⟨areaIndex (0, 1, 2), true, ((mkRat (356441) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [27, 97, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (59631) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 100, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (381563) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [101, 72, 9], ⟨areaIndex (0, 5, 6), false, ((mkRat (48487) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [89, 9, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (63169) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [62, 1, 25, 7, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (126109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [39, 106, 40, 12, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (97549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [34, 103, 27, 100, 105], ⟨areaIndex (1, 3, 6), true, ((mkRat (94697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [94, 17, 80, 96, 81], ⟨areaIndex (0, 6, 7), true, ((mkRat (124831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 12, 39, 78, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (128383) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 7, 109, 9, 101], ⟨areaIndex (1, 3, 5), true, ((mkRat (60063) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 8), [27, 12, 73, 1, 93, 9, 101], ⟨areaIndex (1, 5, 8), true, ((mkRat (228819) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 5), [107, 82, 22, 78, 112, 12, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (65803) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [114, 17, 72, 78, 34, 12, 91], ⟨areaIndex (3, 4, 6), true, ((mkRat (231223) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [104, 20, 34, 102, 100, 19, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (54187) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [7, 29, 31, 3, 77, 25, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (14849) 50000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [107, 116, 7, 27, 1, 34, 41], ⟨areaIndex (4, 5, 6), true, ((mkRat (20051) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [62, 116, 12, 34, 78, 118, 45], ⟨areaIndex (5, 6, 8), true, ((mkRat (62841) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 100, 116], ⟨areaIndex (0, 3, 5), true, ((mkRat (396937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [118, 9, 116], ⟨areaIndex (0, 4, 6), true, ((mkRat (301629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [94, 121, 110], ⟨areaIndex (0, 4, 7), true, ((mkRat (22663) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [48, 121, 17], ⟨areaIndex (4, 6, 8), false, ((mkRat (86283) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [116, 17, 119], ⟨areaIndex (0, 5, 8), true, ((mkRat (20441) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 36, 108], ⟨areaIndex (3, 4, 8), true, ((mkRat (283549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [41, 112, 120, 97, 122, 24, 31], ⟨areaIndex (4, 5, 7), true, ((mkRat (265751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 112, 120, 97, 12, 25, 125], ⟨areaIndex (4, 5, 8), true, ((mkRat (129381) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [99, 27, 116, 97, 7, 107, 115], ⟨areaIndex (3, 4, 5), true, ((mkRat (139753) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [45, 128, 9, 120, 45], ⟨areaIndex (0, 3, 5), false, ((mkRat (123769) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [45, 128, 9, 120, 111, 35, 39], ⟨areaIndex (5, 7, 8), true, ((mkRat (1609) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 8, true⟩, [129, 34, 116, 100, 3, 117, 113], ⟨areaIndex (1, 6, 8), true, ((mkRat (155331) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [129, 34, 116, 100, 122, 31, 126], ⟨areaIndex (4, 6, 7), true, ((mkRat (337119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [129, 34, 116, 100, 12, 125, 127], ⟨areaIndex (4, 6, 8), true, ((mkRat (32851) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [129, 34, 116, 100, 111, 35, 130], ⟨areaIndex (6, 7, 8), true, ((mkRat (101469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 1, true⟩, [48, 127, 124, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (22991) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 8, true⟩, [48, 127, 124, 9, 48], ⟨areaIndex (0, 5, 8), false, ((mkRat (237141) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 3, false⟩, [48, 127, 124, 9, 41, 107, 117], ⟨areaIndex (1, 3, 5), false, ((mkRat (408119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [48, 127, 124, 9, 45, 125], ⟨areaIndex (3, 4, 5), false, ((mkRat (45531) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 8, false⟩, [48, 127, 124, 9, 48], ⟨areaIndex (4, 5, 8), false, ((mkRat (101497) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 1, false⟩, [48, 133, 17, 121, 42, 44], ⟨areaIndex (0, 1, 6), false, ((mkRat (477319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, false⟩, [48, 133, 17, 121, 7, 78], ⟨areaIndex (0, 3, 6), true, ((mkRat (100869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [48, 133, 17, 121, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (202267) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 7, false⟩, [48, 133, 17, 121, 122, 111], ⟨areaIndex (0, 6, 7), true, ((mkRat (128527) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [112, 120, 135], ⟨areaIndex (0, 1, 3), true, ((mkRat (47009) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [27, 135, 116], ⟨areaIndex (0, 1, 6), true, ((mkRat (316329) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [131, 145, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (719991) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 141, 116], ⟨areaIndex (0, 3, 5), true, ((mkRat (50389) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [142, 118, 9], ⟨areaIndex (0, 5, 6), false, ((mkRat (211279) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [132, 121, 143], ⟨areaIndex (0, 4, 7), true, ((mkRat (30691) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [133, 121, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (723139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [39, 1, 25, 149, 48], ⟨areaIndex (1, 4, 7), true, ((mkRat (96853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [31, 150, 39, 7, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (145259) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [152, 22, 128, 25, 139], ⟨areaIndex (1, 3, 4), true, ((mkRat (5223) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [112, 9, 22, 147, 138], ⟨areaIndex (0, 1, 5), true, ((mkRat (131411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [34, 154, 27, 147, 137], ⟨areaIndex (0, 5, 6), true, ((mkRat (30451) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [34, 145, 27, 141, 148], ⟨areaIndex (1, 3, 6), true, ((mkRat (5701) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [132, 17, 121, 134, 123], ⟨areaIndex (0, 6, 7), true, ((mkRat (28723) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [39, 146, 25, 111, 48], ⟨areaIndex (1, 7, 8), true, ((mkRat (47757) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 150, 39, 78, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (132169) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 7, 156, 9, 142], ⟨areaIndex (1, 3, 5), true, ((mkRat (266469) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 8), [27, 150, 119, 1, 131, 9, 142], ⟨areaIndex (1, 5, 8), true, ((mkRat (133279) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 5), [153, 124, 22, 78, 160, 150, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (5957) 20000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [162, 17, 118, 78, 34, 150, 136], ⟨areaIndex (3, 4, 6), true, ((mkRat (131183) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 3 8), [144, 39, 78, 151, 146, 31, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (77723) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 8), [164, 155, 78, 27, 146, 34, 41], ⟨areaIndex (5, 6, 8), true, ((mkRat (132177) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 8), [1, 165, 25, 155, 150, 27, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (103011) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [152, 155, 150, 34, 78, 166, 45], ⟨areaIndex (5, 6, 8), true, ((mkRat (33523) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [7, 134, 31, 17, 77, 133, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (167933) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [160, 147, 154], ⟨areaIndex (0, 1, 3), true, ((mkRat (25031) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [27, 154, 155], ⟨areaIndex (0, 1, 6), true, ((mkRat (69243) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [131, 170, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (749877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [152, 7, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (75633) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 141, 155], ⟨areaIndex (0, 3, 5), true, ((mkRat (208271) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [166, 9, 155], ⟨areaIndex (0, 4, 6), true, ((mkRat (63563) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [132, 174, 157], ⟨areaIndex (0, 4, 7), true, ((mkRat (798549) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [133, 174, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (29573) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [48, 174, 17], ⟨areaIndex (4, 6, 8), false, ((mkRat (415229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [155, 17, 167], ⟨areaIndex (0, 5, 8), true, ((mkRat (10903) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [41, 160, 173, 154, 175, 151, 31], ⟨areaIndex (4, 5, 7), true, ((mkRat (307769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 160, 173, 154, 176, 25, 152], ⟨areaIndex (4, 5, 8), true, ((mkRat (291181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [140, 27, 155, 154, 7, 153, 163], ⟨areaIndex (3, 4, 5), true, ((mkRat (304703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 0, 3, false⟩, [44, 131, 17, 170, 169, 172], ⟨areaIndex (0, 3, 6), true, ((mkRat (25397) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [45, 181, 9, 173, 45], ⟨areaIndex (0, 3, 5), false, ((mkRat (37103) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [45, 163, 174, 182, 159, 35, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (51683) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 8, true⟩, [183, 34, 155, 182, 171, 164, 161], ⟨areaIndex (1, 6, 8), true, ((mkRat (35137) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [183, 34, 155, 182, 175, 31, 179], ⟨areaIndex (4, 6, 7), true, ((mkRat (370237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [183, 34, 155, 182, 176, 152, 180], ⟨areaIndex (4, 6, 8), true, ((mkRat (180527) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [142, 166, 155, 9, 172, 152, 168], ⟨areaIndex (3, 5, 8), true, ((mkRat (239117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 8, true⟩, [48, 180, 178, 9, 48], ⟨areaIndex (0, 5, 8), false, ((mkRat (441863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 3, false⟩, [48, 180, 178, 9, 41, 153, 164], ⟨areaIndex (1, 3, 5), false, ((mkRat (374893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 8, false⟩, [48, 180, 178, 9, 44, 25], ⟨areaIndex (1, 5, 8), false, ((mkRat (370961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [48, 180, 178, 9, 45, 152], ⟨areaIndex (3, 4, 5), false, ((mkRat (85663) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 8, false⟩, [48, 180, 178, 9, 48], ⟨areaIndex (4, 5, 8), false, ((mkRat (96037) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, false⟩, [48, 187, 17, 174, 7, 172], ⟨areaIndex (0, 3, 6), true, ((mkRat (210749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [48, 187, 17, 174, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (37199) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 1, 7, false⟩, [48, 187, 17, 174, 43, 151, 158], ⟨areaIndex (1, 6, 7), false, ((mkRat (455019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 1, 8, false⟩, [48, 187, 17, 174, 44, 25], ⟨areaIndex (1, 6, 8), false, ((mkRat (108241) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 4, true⟩, [48, 187, 17, 174, 45, 152], ⟨areaIndex (3, 4, 6), false, ((mkRat (386549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [48, 187, 17, 174, 77, 31, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (7037) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 4, 5, true⟩, [48, 187, 17, 174, 9, 193], ⟨areaIndex (4, 5, 6), false, ((mkRat (132343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 4, 7, false⟩, [48, 187, 17, 174, 47, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (448163) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [185, 170, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (158117) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 194, 155], ⟨areaIndex (0, 3, 5), true, ((mkRat (425553) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [195, 166, 9], ⟨areaIndex (0, 5, 6), false, ((mkRat (175979) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [186, 174, 157], ⟨areaIndex (0, 4, 7), true, ((mkRat (831667) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [187, 174, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (771869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [31, 206, 39, 7, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (952) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 8⟩), [166, 206, 187, 9, 195], ⟨areaIndex (4, 5, 8), true, ((mkRat (30401) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [207, 22, 181, 25, 193], ⟨areaIndex (1, 3, 4), true, ((mkRat (73759) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 6, 8⟩), [166, 25, 187, 22, 193], ⟨areaIndex (1, 4, 6), true, ((mkRat (112347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 6, 7, 8⟩), [39, 210, 186, 25, 177], ⟨areaIndex (1, 4, 7), true, ((mkRat (21617) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [160, 9, 22, 203, 192], ⟨areaIndex (0, 1, 5), true, ((mkRat (75129) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [34, 212, 27, 203, 190], ⟨areaIndex (0, 5, 6), true, ((mkRat (142841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 6⟩), [22, 213, 27, 9, 200], ⟨areaIndex (0, 1, 5), true, ((mkRat (16573) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 6, 8⟩), [27, 178, 214, 167, 204], ⟨areaIndex (1, 5, 8), true, ((mkRat (38833) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 6, 8⟩), [27, 178, 214, 167, 191], ⟨areaIndex (0, 5, 6), true, ((mkRat (1179) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 6, 8⟩), [188, 27, 34, 215, 190], ⟨areaIndex (5, 6, 8), true, ((mkRat (2131) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 4, 6, 8⟩), [208, 27, 22, 217, 191], ⟨areaIndex (4, 5, 6), true, ((mkRat (55203) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [34, 170, 27, 194, 204], ⟨areaIndex (1, 3, 6), true, ((mkRat (294339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [34, 174, 218, 194, 204], ⟨areaIndex (3, 4, 6), true, ((mkRat (18761) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [199, 185, 219, 184, 196], ⟨areaIndex (3, 6, 8), true, ((mkRat (35109) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 4, 5, 8⟩), [187, 27, 210, 217, 197], ⟨areaIndex (4, 5, 6), true, ((mkRat (112943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 4, 5, 8⟩), [187, 27, 210, 217, 200], ⟨areaIndex (1, 6, 8), true, ((mkRat (369497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [34, 187, 221, 222, 198], ⟨areaIndex (5, 6, 8), true, ((mkRat (138157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 7, 8⟩), [220, 184, 199, 187, 201], ⟨areaIndex (3, 6, 8), true, ((mkRat (91309) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 7, 219, 9, 195], ⟨areaIndex (1, 3, 5), true, ((mkRat (306357) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 8), [27, 206, 224, 1, 223, 9, 195], ⟨areaIndex (1, 5, 8), true, ((mkRat (319889) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 5), [209, 178, 22, 172, 226, 206, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (71659) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [226, 17, 34, 202, 27, 172, 189], ⟨areaIndex (1, 3, 6), true, ((mkRat (5891) 20000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [228, 17, 222, 172, 34, 206, 198], ⟨areaIndex (0, 5, 8), true, ((mkRat (360301) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [207, 214, 206, 226, 172, 22, 191], ⟨areaIndex (0, 3, 4), true, ((mkRat (84939) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 6 8), [225, 214, 17, 226, 172, 27, 191], ⟨areaIndex (0, 3, 6), true, ((mkRat (117117) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [231, 27, 9, 229, 203, 210, 192], ⟨areaIndex (0, 1, 6), true, ((mkRat (180003) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [207, 233, 206, 229, 172, 210, 45], ⟨areaIndex (1, 6, 8), true, ((mkRat (374251) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 5 8), [9, 234, 230, 210, 206, 27, 193], ⟨areaIndex (0, 1, 6), true, ((mkRat (382841) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 3 6), [229, 205, 232, 211, 235, 31, 201], ⟨areaIndex (0, 1, 3), true, ((mkRat (210357) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 3 8), [236, 39, 172, 211, 202, 31, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (172177) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 8), [237, 216, 172, 27, 202, 34, 41], ⟨areaIndex (5, 6, 8), true, ((mkRat (152409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [227, 44, 214], ⟨areaIndex (0, 5, 8), false, ((mkRat (79307) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 232, 216], ⟨areaIndex (0, 3, 5), true, ((mkRat (474609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [239, 17, 238], ⟨areaIndex (0, 5, 6), false, ((mkRat (75563) 500000))⟩⟩]⟩, .baryZero ⟨(0, 3, 1), 5, 5, 6, false⟩ [41, 226, 240, 214, 241, 27, 34]⟩

def bittt_node_rmpppmmmmmmEndInput : Box := [((mkRat (347) 500), 1), ((mkRat (166397) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (141101) 250000)), ((mkRat (85649) 250000), (mkRat (187859) 250000)), ((mkRat (76067) 250000), (mkRat (840589) 1000000)), ((mkRat (214887) 1000000), (mkRat (130279) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmmmmmEndFacts0 : List SFact := (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmpppmmmmmmEndSignData1 : List SignStep := (bittt_node_rmpppmmmmmmEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmmmEndFacts1 : List SFact := bittt_node_rmpppmmmmmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmmEndFacts0
theorem bittt_node_rmpppmmmmmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts0 bittt_node_rmpppmmmmmmEndSignData1 = some bittt_node_rmpppmmmmmmEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmmmEndSignData2 : List SignStep := (bittt_node_rmpppmmmmmmEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmmmEndFacts2 : List SFact := bittt_node_rmpppmmmmmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmmEndFacts1
theorem bittt_node_rmpppmmmmmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts1 bittt_node_rmpppmmmmmmEndSignData2 = some bittt_node_rmpppmmmmmmEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmmmEndSignData3 : List SignStep := (bittt_node_rmpppmmmmmmEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmmmEndFacts3 : List SFact := bittt_node_rmpppmmmmmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmmEndFacts2
theorem bittt_node_rmpppmmmmmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts2 bittt_node_rmpppmmmmmmEndSignData3 = some bittt_node_rmpppmmmmmmEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmmmEndSignData4 : List SignStep := (bittt_node_rmpppmmmmmmEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmmmmEndFacts4 : List SFact := bittt_node_rmpppmmmmmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmmEndFacts3
theorem bittt_node_rmpppmmmmmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts3 bittt_node_rmpppmmmmmmEndSignData4 = some bittt_node_rmpppmmmmmmEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmmmmEndSignData5 : List SignStep := (bittt_node_rmpppmmmmmmEnd.signs.drop 32).take 3
def bittt_node_rmpppmmmmmmEndFacts5 : List SFact := bittt_node_rmpppmmmmmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmmEndFacts4
theorem bittt_node_rmpppmmmmmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts4 bittt_node_rmpppmmmmmmEndSignData5 = some bittt_node_rmpppmmmmmmEndFacts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts0 bittt_node_rmpppmmmmmmEnd.signs = some bittt_node_rmpppmmmmmmEndFacts5 := by
  let chunks := bittt_node_rmpppmmmmmmEndSignData1 ++ (bittt_node_rmpppmmmmmmEndSignData2 ++ (bittt_node_rmpppmmmmmmEndSignData3 ++ (bittt_node_rmpppmmmmmmEndSignData4 ++ (bittt_node_rmpppmmmmmmEndSignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts0 steps = some bittt_node_rmpppmmmmmmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmmmEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmmmEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmmmEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmmmmEndSigns4_checked (bittt_node_rmpppmmmmmmEndSigns5_checked)))))

theorem bittt_node_rmpppmmmmmmEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmmmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmmmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmmmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndSeeds3_checked :
    (listSlice bittt_node_rmpppmmmmmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndSeeds4_checked :
    (listSlice bittt_node_rmpppmmmmmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndSeeds5_checked :
    (listSlice bittt_node_rmpppmmmmmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndSeeds6_checked :
    (listSlice bittt_node_rmpppmmmmmmEnd.area.seeds (48,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndSeeds_checked : bittt_node_rmpppmmmmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmmEndSeeds0_checked, bittt_node_rmpppmmmmmmEndSeeds1_checked, bittt_node_rmpppmmmmmmEndSeeds2_checked, bittt_node_rmpppmmmmmmEndSeeds3_checked, bittt_node_rmpppmmmmmmEndSeeds4_checked, bittt_node_rmpppmmmmmmEndSeeds5_checked, bittt_node_rmpppmmmmmmEndSeeds6_checked]

def bittt_node_rmpppmmmmmmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (166397) 500000))⟩,
    ⟨28, true, ((mkRat (100394465171) 500000000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨38, true, ((mkRat (7039044363) 28343750000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨17, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (739824113) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨58, false, ((mkRat (587549469507) 1000000000000))⟩,
    ⟨123, false, ((mkRat (90828040103) 113375000000))⟩,
    ⟨234, false, ((mkRat (86584961603) 113375000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨16, false, ((mkRat (348077) 500000))⟩,
    ⟨46, false, ((mkRat (160011) 250000))⟩,
    ⟨15, true, ((mkRat (21909) 200000))⟩,
    ⟨25, true, ((mkRat (4219) 31250))⟩,
    ⟨36, true, ((mkRat (22279) 125000))⟩,
    ⟨135, true, ((mkRat (53673) 500000))⟩,
    ⟨136, true, ((mkRat (1131) 10000))⟩,
    ⟨37, true, ((mkRat (136029) 1000000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨348, true, ((mkRat (141037) 500000))⟩,
    ⟨78, true, ((mkRat (3061) 25000))⟩,
    ⟨135, true, ((mkRat (75859) 500000))⟩,
    ⟨245, true, ((mkRat (24749) 200000))⟩,
    ⟨345, true, ((mkRat (92657) 500000))⟩,
    ⟨136, true, ((mkRat (173173) 1000000))⟩,
    ⟨346, true, ((mkRat (178491) 1000000))⟩,
    ⟨158, true, ((mkRat (160677) 1000000))⟩,
    ⟨168, true, ((mkRat (223913) 1000000))⟩,
    ⟨138, true, ((mkRat (147607) 500000))⟩,
    ⟨456, true, ((mkRat (24571) 250000))⟩,
    ⟨568, true, ((mkRat (29047) 250000))⟩,
    ⟨16, true, ((mkRat (59109) 200000))⟩,
    ⟨16, false, ((mkRat (565241) 1000000))⟩,
    ⟨24, true, ((mkRat (351753) 1000000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨38, true, ((mkRat (36761) 125000))⟩,
    ⟨35, true, ((mkRat (45529) 125000))⟩,
    ⟨46, true, ((mkRat (71071) 250000))⟩,
    ⟨468, false, ((mkRat (11219) 25000))⟩,
    ⟨58, true, ((mkRat (75547) 250000))⟩,
    ⟨467, true, ((mkRat (15753) 62500))⟩,
    ⟨468, true, ((mkRat (63239) 250000))⟩,
    ⟨469, true, ((mkRat (12521) 100000))⟩,
    ⟨345, true, ((mkRat (31647) 125000))⟩,
    ⟨457, true, ((mkRat (222707) 1000000))⟩,
    ⟨458, true, ((mkRat (222883) 1000000))⟩,
    ⟨459, true, ((mkRat (25969) 200000))⟩,
    ⟨35, false, ((mkRat (25807) 40000))⟩,
    ⟨58, false, ((mkRat (127501) 250000))⟩,
    ⟨578, true, ((mkRat (50259) 500000))⟩,
    ⟨168, true, ((mkRat (128473) 500000))⟩,
    ⟨467, true, ((mkRat (74689) 250000))⟩,
    ⟨468, true, ((mkRat (11973) 40000))⟩,
    ⟨678, true, ((mkRat (2483) 25000))⟩,
    ⟨15, true, ((mkRat (22431) 200000))⟩,
    ⟨25, true, ((mkRat (75643) 500000))⟩,
    ⟨16, false, ((mkRat (254243) 500000))⟩,
    ⟨36, true, ((mkRat (195563) 1000000))⟩,
    ⟨46, false, ((mkRat (433719) 1000000))⟩,
    ⟨12, true, ((mkRat (356441) 1000000))⟩,
    ⟨16, true, ((mkRat (59631) 200000))⟩,
    ⟨35, true, ((mkRat (381563) 1000000))⟩,
    ⟨56, false, ((mkRat (48487) 200000))⟩,
    ⟨49, true, ((mkRat (63169) 200000))⟩,
    ⟨134, true, ((mkRat (126109) 1000000))⟩,
    ⟨489, true, ((mkRat (97549) 1000000))⟩,
    ⟨136, true, ((mkRat (94697) 500000))⟩,
    ⟨67, true, ((mkRat (124831) 1000000))⟩,
    ⟨78, true, ((mkRat (128383) 1000000))⟩,
    ⟨135, true, ((mkRat (60063) 250000))⟩,
    ⟨158, true, ((mkRat (228819) 1000000))⟩,
    ⟨345, true, ((mkRat (65803) 250000))⟩,
    ⟨346, true, ((mkRat (231223) 1000000))⟩,
    ⟨56, true, ((mkRat (54187) 500000))⟩,
    ⟨138, true, ((mkRat (14849) 50000))⟩,
    ⟨456, true, ((mkRat (20051) 200000))⟩,
    ⟨568, true, ((mkRat (62841) 500000))⟩,
    ⟨35, true, ((mkRat (396937) 1000000))⟩,
    ⟨46, true, ((mkRat (301629) 1000000))⟩,
    ⟨47, true, ((mkRat (22663) 31250))⟩,
    ⟨468, false, ((mkRat (86283) 200000))⟩,
    ⟨58, true, ((mkRat (20441) 62500))⟩,
    ⟨348, true, ((mkRat (283549) 1000000))⟩,
    ⟨457, true, ((mkRat (265751) 1000000))⟩,
    ⟨458, true, ((mkRat (129381) 500000))⟩,
    ⟨345, true, ((mkRat (139753) 500000))⟩,
    ⟨35, false, ((mkRat (123769) 200000))⟩,
    ⟨578, true, ((mkRat (1609) 15625))⟩,
    ⟨168, true, ((mkRat (155331) 500000))⟩,
    ⟨467, true, ((mkRat (337119) 1000000))⟩,
    ⟨468, true, ((mkRat (32851) 100000))⟩,
    ⟨678, true, ((mkRat (101469) 1000000))⟩,
    ⟨15, true, ((mkRat (22991) 200000))⟩,
    ⟨58, false, ((mkRat (237141) 500000))⟩,
    ⟨135, false, ((mkRat (408119) 1000000))⟩,
    ⟨345, false, ((mkRat (45531) 100000))⟩,
    ⟨458, false, ((mkRat (101497) 250000))⟩,
    ⟨16, false, ((mkRat (477319) 1000000))⟩,
    ⟨36, true, ((mkRat (100869) 500000))⟩,
    ⟨46, false, ((mkRat (202267) 500000))⟩,
    ⟨67, true, ((mkRat (128527) 1000000))⟩,
    ⟨13, true, ((mkRat (47009) 62500))⟩,
    ⟨16, true, ((mkRat (316329) 1000000))⟩,
    ⟨18, true, ((mkRat (719991) 1000000))⟩,
    ⟨35, true, ((mkRat (50389) 125000))⟩,
    ⟨56, false, ((mkRat (211279) 1000000))⟩,
    ⟨47, true, ((mkRat (30691) 40000))⟩,
    ⟨48, true, ((mkRat (723139) 1000000))⟩,
    ⟨147, true, ((mkRat (96853) 1000000))⟩,
    ⟨348, true, ((mkRat (145259) 500000))⟩,
    ⟨134, true, ((mkRat (5223) 40000))⟩,
    ⟨15, true, ((mkRat (131411) 1000000))⟩,
    ⟨56, true, ((mkRat (30451) 250000))⟩,
    ⟨136, true, ((mkRat (5701) 25000))⟩,
    ⟨67, true, ((mkRat (28723) 200000))⟩,
    ⟨178, true, ((mkRat (47757) 500000))⟩,
    ⟨78, true, ((mkRat (132169) 1000000))⟩,
    ⟨135, true, ((mkRat (266469) 1000000))⟩,
    ⟨158, true, ((mkRat (133279) 500000))⟩,
    ⟨345, true, ((mkRat (5957) 20000))⟩,
    ⟨346, true, ((mkRat (131183) 500000))⟩,
    ⟨138, true, ((mkRat (77723) 250000))⟩,
    ⟨568, true, ((mkRat (132177) 1000000))⟩,
    ⟨456, true, ((mkRat (103011) 1000000))⟩,
    ⟨568, true, ((mkRat (33523) 250000))⟩,
    ⟨368, true, ((mkRat (167933) 1000000))⟩,
    ⟨13, true, ((mkRat (25031) 31250))⟩,
    ⟨16, true, ((mkRat (69243) 200000))⟩,
    ⟨18, true, ((mkRat (749877) 1000000))⟩,
    ⟨38, true, ((mkRat (75633) 250000))⟩,
    ⟨35, true, ((mkRat (208271) 500000))⟩,
    ⟨46, true, ((mkRat (63563) 200000))⟩,
    ⟨47, true, ((mkRat (798549) 1000000))⟩,
    ⟨48, true, ((mkRat (29573) 40000))⟩,
    ⟨468, false, ((mkRat (415229) 1000000))⟩,
    ⟨58, true, ((mkRat (10903) 31250))⟩,
    ⟨457, true, ((mkRat (307769) 1000000))⟩,
    ⟨458, true, ((mkRat (291181) 1000000))⟩,
    ⟨345, true, ((mkRat (304703) 1000000))⟩,
    ⟨36, true, ((mkRat (25397) 125000))⟩,
    ⟨35, false, ((mkRat (37103) 62500))⟩,
    ⟨678, true, ((mkRat (51683) 500000))⟩,
    ⟨168, true, ((mkRat (35137) 100000))⟩,
    ⟨467, true, ((mkRat (370237) 1000000))⟩,
    ⟨468, true, ((mkRat (180527) 500000))⟩,
    ⟨358, true, ((mkRat (239117) 1000000))⟩,
    ⟨58, false, ((mkRat (441863) 1000000))⟩,
    ⟨135, false, ((mkRat (374893) 1000000))⟩,
    ⟨158, false, ((mkRat (370961) 1000000))⟩,
    ⟨345, false, ((mkRat (85663) 200000))⟩,
    ⟨458, false, ((mkRat (96037) 250000))⟩,
    ⟨36, true, ((mkRat (210749) 1000000))⟩,
    ⟨46, false, ((mkRat (37199) 100000))⟩,
    ⟨167, false, ((mkRat (455019) 1000000))⟩,
    ⟨168, false, ((mkRat (108241) 250000))⟩,
    ⟨346, false, ((mkRat (386549) 1000000))⟩,
    ⟨367, true, ((mkRat (7037) 50000))⟩,
    ⟨456, false, ((mkRat (132343) 1000000))⟩,
    ⟨467, false, ((mkRat (448163) 1000000))⟩,
    ⟨18, true, ((mkRat (158117) 200000))⟩,
    ⟨35, true, ((mkRat (425553) 1000000))⟩,
    ⟨56, false, ((mkRat (175979) 1000000))⟩,
    ⟨47, true, ((mkRat (831667) 1000000))⟩,
    ⟨48, true, ((mkRat (771869) 1000000))⟩,
    ⟨348, true, ((mkRat (952) 3125))⟩,
    ⟨458, true, ((mkRat (30401) 100000))⟩,
    ⟨134, true, ((mkRat (73759) 500000))⟩,
    ⟨146, true, ((mkRat (112347) 1000000))⟩,
    ⟨147, true, ((mkRat (21617) 200000))⟩,
    ⟨15, true, ((mkRat (75129) 500000))⟩,
    ⟨56, true, ((mkRat (142841) 1000000))⟩,
    ⟨15, true, ((mkRat (16573) 100000))⟩,
    ⟨158, true, ((mkRat (38833) 125000))⟩,
    ⟨56, true, ((mkRat (1179) 8000))⟩,
    ⟨568, true, ((mkRat (2131) 15625))⟩,
    ⟨456, true, ((mkRat (55203) 500000))⟩,
    ⟨136, true, ((mkRat (294339) 1000000))⟩,
    ⟨346, true, ((mkRat (18761) 62500))⟩,
    ⟨368, true, ((mkRat (35109) 200000))⟩,
    ⟨456, true, ((mkRat (112943) 1000000))⟩,
    ⟨168, true, ((mkRat (369497) 1000000))⟩,
    ⟨568, true, ((mkRat (138157) 1000000))⟩,
    ⟨368, true, ((mkRat (91309) 500000))⟩,
    ⟨135, true, ((mkRat (306357) 1000000))⟩,
    ⟨158, true, ((mkRat (319889) 1000000))⟩,
    ⟨345, true, ((mkRat (71659) 200000))⟩,
    ⟨136, true, ((mkRat (5891) 20000))⟩,
    ⟨58, true, ((mkRat (360301) 1000000))⟩,
    ⟨34, true, ((mkRat (84939) 100000))⟩,
    ⟨36, true, ((mkRat (117117) 500000))⟩,
    ⟨16, true, ((mkRat (180003) 500000))⟩,
    ⟨168, true, ((mkRat (374251) 1000000))⟩,
    ⟨16, true, ((mkRat (382841) 1000000))⟩,
    ⟨13, true, ((mkRat (210357) 250000))⟩,
    ⟨138, true, ((mkRat (172177) 500000))⟩,
    ⟨568, true, ((mkRat (152409) 1000000))⟩,
    ⟨58, false, ((mkRat (79307) 200000))⟩,
    ⟨35, true, ((mkRat (474609) 1000000))⟩,
    ⟨56, false, ((mkRat (75563) 500000))⟩]
theorem bittt_node_rmpppmmmmmmEndRecords_eq : bittt_node_rmpppmmmmmmEndRecords = bittt_node_rmpppmmmmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmmmEndArea0_checked :
    bittt_node_rmpppmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 bittt_node_rmpppmmmmmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndArea1_checked :
    bittt_node_rmpppmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 bittt_node_rmpppmmmmmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndArea2_checked :
    bittt_node_rmpppmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 bittt_node_rmpppmmmmmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndArea3_checked :
    bittt_node_rmpppmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 bittt_node_rmpppmmmmmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndArea4_checked :
    bittt_node_rmpppmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 bittt_node_rmpppmmmmmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndArea5_checked :
    bittt_node_rmpppmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 bittt_node_rmpppmmmmmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndArea6_checked :
    bittt_node_rmpppmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 bittt_node_rmpppmmmmmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndArea7_checked :
    bittt_node_rmpppmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 bittt_node_rmpppmmmmmmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndArea8_checked :
    bittt_node_rmpppmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 bittt_node_rmpppmmmmmmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndArea9_checked :
    bittt_node_rmpppmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 bittt_node_rmpppmmmmmmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndArea10_checked :
    bittt_node_rmpppmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 bittt_node_rmpppmmmmmmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndArea11_checked :
    bittt_node_rmpppmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 bittt_node_rmpppmmmmmmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndArea12_checked :
    bittt_node_rmpppmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 bittt_node_rmpppmmmmmmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndArea13_checked :
    bittt_node_rmpppmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 bittt_node_rmpppmmmmmmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndArea14_checked :
    bittt_node_rmpppmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 bittt_node_rmpppmmmmmmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndArea15_checked :
    bittt_node_rmpppmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 bittt_node_rmpppmmmmmmEndRecords (180,9) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmmEndArea_checked :
    bittt_node_rmpppmmmmmmEnd.area.check .bittt bittt_node_rmpppmmmmmmEndInput bittt_node_rmpppmmmmmmEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 9)] bittt_node_rmpppmmmmmmEndRecords_eq (by decide +kernel) bittt_node_rmpppmmmmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmmEndArea0_checked, bittt_node_rmpppmmmmmmEndArea1_checked, bittt_node_rmpppmmmmmmEndArea2_checked, bittt_node_rmpppmmmmmmEndArea3_checked, bittt_node_rmpppmmmmmmEndArea4_checked, bittt_node_rmpppmmmmmmEndArea5_checked, bittt_node_rmpppmmmmmmEndArea6_checked, bittt_node_rmpppmmmmmmEndArea7_checked, bittt_node_rmpppmmmmmmEndArea8_checked, bittt_node_rmpppmmmmmmEndArea9_checked, bittt_node_rmpppmmmmmmEndArea10_checked, bittt_node_rmpppmmmmmmEndArea11_checked, bittt_node_rmpppmmmmmmEndArea12_checked, bittt_node_rmpppmmmmmmEndArea13_checked, bittt_node_rmpppmmmmmmEndArea14_checked, bittt_node_rmpppmmmmmmEndArea15_checked]

theorem bittt_node_rmpppmmmmmmEnd_checked : bittt_node_rmpppmmmmmmEnd.check .bittt bittt_node_rmpppmmmmmmEndInput (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmpppmmmmmmEndSigns_checked bittt_node_rmpppmmmmmmEndArea_checked
  rw [← bittt_node_rmpppmmmmmmEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmmmmm : Branch :=
  .area bittt_node_rmpppmmmmmmEnd

theorem bittt_node_rmpppmmmmmm_checked : bittt_node_rmpppmmmmmm.check .bittt [((mkRat (347) 500), 1), ((mkRat (166397) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (141101) 250000)), ((mkRat (85649) 250000), (mkRat (187859) 250000)), ((mkRat (76067) 250000), (mkRat (840589) 1000000)), ((mkRat (214887) 1000000), (mkRat (130279) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  change bittt_node_rmpppmmmmmmEnd.check .bittt bittt_node_rmpppmmmmmmEndInput (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true
  rw [bittt_node_rmpppmmmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
