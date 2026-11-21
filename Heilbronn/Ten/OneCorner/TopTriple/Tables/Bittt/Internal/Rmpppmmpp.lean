module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppmmpp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmppStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-1028421991) 113375000000)),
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
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 8⟩ ((1, 6, 8), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (139010629) 500000000))),
    (.floor (0, 1, 9) false, ((mkRat (54371777) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 2, 9) true .box, ((mkRat (882153) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (177244031773) 226750000000))),
    (.cap (2, 3, 9) true .box, ((mkRat (614110553769) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000)))], #[⟨.relation (.fan (0, 3, 9) 5), [44, 6, 15], ⟨areaIndex (3, 5, 9), false, ((mkRat (481009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [44, 32, 15], ⟨areaIndex (0, 3, 5), false, ((mkRat (667009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [45, 33, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (73843) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [8, 1, 11, 0, 41], ⟨areaIndex (0, 1, 7), true, ((mkRat (247281) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [6, 2, 0, 14, 43], ⟨areaIndex (0, 1, 5), true, ((mkRat (147609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [17, 53, 18, 0, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (26431) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [20, 6, 54, 5, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (114549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 20, 10, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (13021) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [31, 0, 54, 7, 50], ⟨areaIndex (1, 3, 6), true, ((mkRat (6969) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 9⟩), [56, 6, 54, 10, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (109701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 5, 28, 4, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (66451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [55, 7, 31, 5, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (6641) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [58, 7, 31, 10, 50], ⟨areaIndex (3, 6, 9), true, ((mkRat (56029) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 21, 5, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (5863) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [30, 11, 33, 5, 48], ⟨areaIndex (0, 4, 9), true, ((mkRat (9953) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 15, 27, 6, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (21577) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [30, 3, 21, 10, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (71747) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 16, 33, 10, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (76589) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [17, 15, 23, 3, 18, 10, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (85681) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [62, 64, 5, 18, 1, 23, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (119699) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [28, 64, 11, 23, 59, 68, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (60431) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [30, 64, 63, 23, 10, 68, 41], ⟨areaIndex (2, 5, 9), true, ((mkRat (74969) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [18, 64, 53], ⟨areaIndex (0, 1, 2), true, ((mkRat (174247) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [57, 7, 36], ⟨areaIndex (0, 1, 6), false, ((mkRat (99437) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [28, 5, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 66, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (169589) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 2, false⟩, [36, 67, 6, 53, 71, 4], ⟨areaIndex (0, 2, 5), true, ((mkRat (110957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [72, 22, 12, 53, 5, 62, 60], ⟨areaIndex (3, 4, 5), true, ((mkRat (54219) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [72, 22, 12, 53, 10, 65, 61], ⟨areaIndex (3, 5, 9), true, ((mkRat (91883) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 5, 0, 3, true⟩, [40, 70, 15, 75, 4, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (608293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [78, 31, 12, 7, 0, 67], ⟨areaIndex (1, 3, 6), true, ((mkRat (66151) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [45, 33, 16, 63, 38, 39], ⟨areaIndex (0, 2, 9), false, ((mkRat (879037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [48, 33, 66, 30, 0, 1, 52], ⟨areaIndex (0, 1, 9), true, ((mkRat (223263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [48, 33, 66, 30, 41, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (841067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [48, 33, 66, 30, 23, 68, 69], ⟨areaIndex (2, 5, 9), true, ((mkRat (156251) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [82, 6, 15], ⟨areaIndex (3, 5, 9), false, ((mkRat (469067) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [82, 77, 15], ⟨areaIndex (0, 3, 5), false, ((mkRat (564301) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 19, 79], ⟨areaIndex (1, 2, 3), true, ((mkRat (159151) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [73, 1, 11, 0, 41], ⟨areaIndex (0, 1, 7), true, ((mkRat (250157) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [6, 81, 0, 15, 82], ⟨areaIndex (0, 1, 5), true, ((mkRat (150799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 15, 6, 63, 82], ⟨areaIndex (0, 4, 5), true, ((mkRat (158699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 62, 10, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (33543) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [31, 0, 67, 7, 85], ⟨areaIndex (1, 3, 6), true, ((mkRat (17827) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [76, 7, 31, 5, 85], ⟨areaIndex (3, 4, 6), true, ((mkRat (86929) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [77, 7, 31, 10, 85], ⟨areaIndex (3, 6, 9), true, ((mkRat (7233) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 15, 83, 6, 84], ⟨areaIndex (0, 2, 5), true, ((mkRat (148253) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [86, 15, 23, 81, 18, 10, 80], ⟨areaIndex (1, 3, 5), true, ((mkRat (177961) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [62, 94, 5, 18, 1, 23, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (7851) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [74, 94, 11, 23, 73, 96, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (265591) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 30, 16, 76, 15, 74, 41], ⟨areaIndex (5, 7, 9), true, ((mkRat (101579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [91, 7, 36], ⟨areaIndex (0, 1, 6), false, ((mkRat (23887) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [74, 5, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (214491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 98], ⟨areaIndex (0, 7, 9), true, ((mkRat (287579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [99, 22, 12, 88, 5, 62, 92], ⟨areaIndex (3, 4, 5), true, ((mkRat (236087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [99, 22, 12, 88, 10, 90, 93], ⟨areaIndex (3, 5, 9), true, ((mkRat (214301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [85, 31, 12, 7, 0, 95], ⟨areaIndex (1, 3, 6), true, ((mkRat (17963) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [82, 103, 15, 6, 82], ⟨areaIndex (0, 3, 5), false, ((mkRat (266883) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [45, 33, 101, 63, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (116433) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [48, 33, 66, 30, 0, 1, 87], ⟨areaIndex (0, 1, 9), true, ((mkRat (22401) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [48, 33, 66, 30, 23, 96, 97], ⟨areaIndex (2, 5, 9), true, ((mkRat (40933) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 19, 104], ⟨areaIndex (1, 2, 3), true, ((mkRat (41213) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [100, 1, 11, 0, 41], ⟨areaIndex (0, 1, 7), true, ((mkRat (505959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [6, 107, 0, 15, 82], ⟨areaIndex (0, 1, 5), true, ((mkRat (151047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [31, 0, 95, 7, 105], ⟨areaIndex (1, 3, 6), true, ((mkRat (37981) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [102, 7, 31, 5, 105], ⟨areaIndex (3, 4, 6), true, ((mkRat (11697) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [103, 7, 31, 10, 105], ⟨areaIndex (3, 6, 9), true, ((mkRat (9891) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 21, 5, 106], ⟨areaIndex (1, 3, 4), true, ((mkRat (29747) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 15, 108, 6, 84], ⟨areaIndex (0, 2, 5), true, ((mkRat (152703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 101, 33, 10, 106], ⟨areaIndex (3, 7, 9), true, ((mkRat (31361) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [109, 15, 23, 107, 18, 10, 80], ⟨areaIndex (1, 3, 5), true, ((mkRat (44851) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [115, 116, 5, 18, 1, 23, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (63299) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [74, 116, 11, 23, 100, 119, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (274951) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 30, 101, 102, 15, 74, 41], ⟨areaIndex (5, 7, 9), true, ((mkRat (109029) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [118, 6, 36], ⟨areaIndex (0, 1, 5), false, ((mkRat (135399) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [112, 7, 36], ⟨areaIndex (0, 1, 6), false, ((mkRat (188769) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 121], ⟨areaIndex (0, 7, 9), true, ((mkRat (295029) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 117, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (68561) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [123, 22, 12, 111, 5, 115, 113], ⟨areaIndex (3, 4, 5), true, ((mkRat (241321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [123, 22, 12, 111, 10, 90, 114], ⟨areaIndex (3, 5, 9), true, ((mkRat (112703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [105, 31, 12, 7, 36, 122], ⟨areaIndex (0, 1, 6), false, ((mkRat (745897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [105, 31, 12, 7, 0, 118], ⟨areaIndex (1, 3, 6), true, ((mkRat (9511) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [82, 127, 15, 6, 82], ⟨areaIndex (0, 3, 5), false, ((mkRat (522661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [45, 33, 124, 63, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (114943) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [48, 33, 117, 30, 0, 1, 110], ⟨areaIndex (0, 1, 9), true, ((mkRat (28093) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [48, 33, 117, 30, 23, 119, 120], ⟨areaIndex (2, 5, 9), true, ((mkRat (6627) 40000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 19, 129], ⟨areaIndex (1, 2, 3), true, ((mkRat (5284) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [6, 132, 0, 15, 82], ⟨areaIndex (0, 1, 5), true, ((mkRat (15129) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 115, 10, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (169227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [126, 7, 31, 5, 130], ⟨areaIndex (3, 4, 6), true, ((mkRat (192059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [127, 7, 31, 10, 130], ⟨areaIndex (3, 6, 9), true, ((mkRat (32719) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 21, 5, 131], ⟨areaIndex (1, 3, 4), true, ((mkRat (150663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 15, 133, 6, 84], ⟨areaIndex (0, 2, 5), true, ((mkRat (153859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 124, 33, 10, 131], ⟨areaIndex (3, 7, 9), true, ((mkRat (40011) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [134, 15, 23, 132, 18, 10, 80], ⟨areaIndex (1, 3, 5), true, ((mkRat (180533) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [139, 140, 5, 18, 1, 23, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (127067) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [125, 140, 11, 23, 100, 143, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (276011) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 30, 124, 126, 15, 125, 41], ⟨areaIndex (5, 7, 9), true, ((mkRat (112701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [142, 6, 36], ⟨areaIndex (0, 1, 5), false, ((mkRat (540467) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [125, 5, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (109059) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 145], ⟨areaIndex (0, 7, 9), true, ((mkRat (298701) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 141, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (86511) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [128, 22, 12, 135, 5, 139, 137], ⟨areaIndex (3, 4, 5), true, ((mkRat (48953) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [128, 22, 12, 135, 10, 136, 138], ⟨areaIndex (3, 5, 9), true, ((mkRat (230429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [130, 31, 12, 7, 36, 146], ⟨areaIndex (0, 1, 6), false, ((mkRat (370149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [130, 31, 12, 7, 0, 142], ⟨areaIndex (1, 3, 6), true, ((mkRat (15561) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [82, 151, 15, 6, 82], ⟨areaIndex (0, 3, 5), false, ((mkRat (258819) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [45, 33, 148, 63, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (571043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [48, 33, 141, 30, 23, 143, 144], ⟨areaIndex (2, 5, 9), true, ((mkRat (2077) 12500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 19, 153], ⟨areaIndex (1, 2, 3), true, ((mkRat (34161) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [147, 1, 11, 0, 41], ⟨areaIndex (0, 1, 7), true, ((mkRat (506299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 139, 10, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (170577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [150, 7, 31, 5, 154], ⟨areaIndex (3, 4, 6), true, ((mkRat (97271) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [151, 7, 31, 10, 154], ⟨areaIndex (3, 6, 9), true, ((mkRat (41521) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 21, 5, 155], ⟨areaIndex (1, 3, 4), true, ((mkRat (151631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 15, 156, 6, 84], ⟨areaIndex (0, 2, 5), true, ((mkRat (154147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 148, 33, 10, 155], ⟨areaIndex (3, 7, 9), true, ((mkRat (161671) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [157, 15, 23, 132, 18, 10, 80], ⟨areaIndex (1, 3, 5), true, ((mkRat (180897) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [162, 163, 5, 18, 1, 23, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (127259) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [149, 163, 11, 23, 147, 166, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (277121) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 30, 148, 150, 15, 149, 41], ⟨areaIndex (5, 7, 9), true, ((mkRat (14367) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [165, 6, 36], ⟨areaIndex (0, 1, 5), false, ((mkRat (540103) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [149, 5, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (221357) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 168], ⟨areaIndex (0, 7, 9), true, ((mkRat (37617) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 164, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (347671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [152, 22, 12, 135, 5, 162, 160], ⟨areaIndex (3, 4, 5), true, ((mkRat (30829) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [152, 22, 12, 135, 10, 159, 161], ⟨areaIndex (3, 5, 9), true, ((mkRat (232967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [154, 31, 12, 7, 36, 169], ⟨areaIndex (0, 1, 6), false, ((mkRat (46107) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [154, 31, 12, 7, 0, 165], ⟨areaIndex (1, 3, 6), true, ((mkRat (31437) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [82, 174, 15, 6, 82], ⟨areaIndex (0, 3, 5), false, ((mkRat (5151) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [45, 33, 171, 63, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (71101) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [48, 33, 164, 30, 0, 1, 158], ⟨areaIndex (0, 1, 9), true, ((mkRat (56197) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [48, 33, 164, 30, 23, 166, 167], ⟨areaIndex (2, 5, 9), true, ((mkRat (83223) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 19, 176], ⟨areaIndex (1, 2, 3), true, ((mkRat (68637) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [170, 1, 11, 0, 41], ⟨areaIndex (0, 1, 7), true, ((mkRat (506603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [6, 179, 0, 15, 82], ⟨areaIndex (0, 1, 5), true, ((mkRat (30261) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 162, 10, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (34251) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [173, 7, 31, 5, 177], ⟨areaIndex (3, 4, 6), true, ((mkRat (195837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [174, 7, 31, 10, 177], ⟨areaIndex (3, 6, 9), true, ((mkRat (167361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 21, 5, 178], ⟨areaIndex (1, 3, 4), true, ((mkRat (152227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 15, 180, 6, 84], ⟨areaIndex (0, 2, 5), true, ((mkRat (154317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 171, 33, 10, 178], ⟨areaIndex (3, 7, 9), true, ((mkRat (162671) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [181, 15, 23, 179, 18, 10, 80], ⟨areaIndex (1, 3, 5), true, ((mkRat (181077) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [187, 188, 5, 18, 1, 23, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (127377) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [172, 188, 11, 23, 170, 191, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (69469) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 30, 171, 173, 15, 172, 41], ⟨areaIndex (5, 7, 9), true, ((mkRat (116207) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [190, 6, 36], ⟨areaIndex (0, 1, 5), false, ((mkRat (539923) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [172, 5, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (27873) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 193], ⟨areaIndex (0, 7, 9), true, ((mkRat (302207) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 189, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (348671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [175, 22, 12, 183, 5, 187, 185], ⟨areaIndex (3, 4, 5), true, ((mkRat (24763) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [175, 22, 12, 183, 10, 184, 186], ⟨areaIndex (3, 5, 9), true, ((mkRat (117121) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [177, 31, 12, 7, 36, 194], ⟨areaIndex (0, 1, 6), false, ((mkRat (736387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [177, 31, 12, 7, 0, 190], ⟨areaIndex (1, 3, 6), true, ((mkRat (19749) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [82, 199, 15, 6, 82], ⟨areaIndex (0, 3, 5), false, ((mkRat (20553) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [45, 33, 196, 63, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (567537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [48, 33, 189, 30, 0, 1, 182], ⟨areaIndex (0, 1, 9), true, ((mkRat (224827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [48, 33, 189, 30, 23, 191, 192], ⟨areaIndex (2, 5, 9), true, ((mkRat (166631) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 19, 201], ⟨areaIndex (1, 2, 3), true, ((mkRat (42999) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [195, 1, 11, 0, 41], ⟨areaIndex (0, 1, 7), true, ((mkRat (126689) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [6, 204, 0, 15, 82], ⟨areaIndex (0, 1, 5), true, ((mkRat (75659) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 187, 10, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (21459) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [198, 7, 31, 5, 202], ⟨areaIndex (3, 4, 6), true, ((mkRat (24563) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [199, 7, 31, 10, 202], ⟨areaIndex (3, 6, 9), true, ((mkRat (168007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 21, 5, 203], ⟨areaIndex (1, 3, 4), true, ((mkRat (19071) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 15, 205, 6, 84], ⟨areaIndex (0, 2, 5), true, ((mkRat (154427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 196, 33, 10, 203], ⟨areaIndex (3, 7, 9), true, ((mkRat (40811) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [206, 15, 23, 204, 18, 10, 80], ⟨areaIndex (1, 3, 5), true, ((mkRat (7247) 40000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [212, 213, 5, 18, 1, 23, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (63723) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [197, 213, 11, 23, 195, 216, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (55659) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 30, 196, 198, 15, 197, 41], ⟨areaIndex (5, 7, 9), true, ((mkRat (58461) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [215, 6, 36], ⟨areaIndex (0, 1, 5), false, ((mkRat (21593) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [197, 5, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (13999) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 218], ⟨areaIndex (0, 7, 9), true, ((mkRat (151461) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 214, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (87311) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [200, 22, 12, 208, 5, 212, 210], ⟨areaIndex (3, 4, 5), true, ((mkRat (31021) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [200, 22, 12, 208, 10, 209, 211], ⟨areaIndex (3, 5, 9), true, ((mkRat (117449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [202, 31, 12, 7, 36, 219], ⟨areaIndex (0, 1, 6), false, ((mkRat (147143) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [202, 31, 12, 7, 0, 215], ⟨areaIndex (1, 3, 6), true, ((mkRat (79201) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [82, 224, 15, 6, 82], ⟨areaIndex (0, 3, 5), false, ((mkRat (513169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [45, 33, 221, 63, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (283411) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [48, 33, 214, 30, 0, 1, 207], ⟨areaIndex (0, 1, 9), true, ((mkRat (224847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [48, 33, 214, 30, 23, 216, 217], ⟨areaIndex (2, 5, 9), true, ((mkRat (166737) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 19, 226], ⟨areaIndex (1, 2, 3), true, ((mkRat (172201) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [220, 1, 11, 0, 41], ⟨areaIndex (0, 1, 7), true, ((mkRat (10137) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [6, 229, 0, 15, 82], ⟨areaIndex (0, 1, 5), true, ((mkRat (37831) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 212, 10, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (171911) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [223, 7, 31, 5, 227], ⟨areaIndex (3, 4, 6), true, ((mkRat (196853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [224, 7, 31, 10, 227], ⟨areaIndex (3, 6, 9), true, ((mkRat (168341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 21, 5, 228], ⟨areaIndex (1, 3, 4), true, ((mkRat (152761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 15, 230, 6, 84], ⟨areaIndex (0, 2, 5), true, ((mkRat (15449) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 221, 33, 10, 228], ⟨areaIndex (3, 7, 9), true, ((mkRat (163567) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [231, 15, 23, 229, 18, 10, 80], ⟨areaIndex (1, 3, 5), true, ((mkRat (7249) 40000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [237, 238, 5, 18, 1, 23, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (63743) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [222, 238, 11, 23, 220, 241, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (17409) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 30, 221, 223, 15, 222, 41], ⟨areaIndex (5, 7, 9), true, ((mkRat (58659) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [240, 6, 36], ⟨areaIndex (0, 1, 5), false, ((mkRat (21591) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [222, 5, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (224557) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 243], ⟨areaIndex (0, 7, 9), true, ((mkRat (151659) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 239, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (349567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [225, 22, 12, 233, 5, 237, 235], ⟨areaIndex (3, 4, 5), true, ((mkRat (31057) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [225, 22, 12, 233, 10, 234, 236], ⟨areaIndex (3, 5, 9), true, ((mkRat (235239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [227, 31, 12, 7, 36, 244], ⟨areaIndex (0, 1, 6), false, ((mkRat (735369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [227, 31, 12, 7, 0, 240], ⟨areaIndex (1, 3, 6), true, ((mkRat (79307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [82, 249, 15, 6, 82], ⟨areaIndex (0, 3, 5), false, ((mkRat (128207) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [45, 33, 246, 63, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (283213) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [48, 33, 239, 30, 0, 1, 232], ⟨areaIndex (0, 1, 9), true, ((mkRat (224859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [48, 33, 239, 30, 23, 241, 242], ⟨areaIndex (2, 5, 9), true, ((mkRat (166799) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 19, 251], ⟨areaIndex (1, 2, 3), true, ((mkRat (172307) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [245, 1, 11, 0, 41], ⟨areaIndex (0, 1, 7), true, ((mkRat (63363) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [6, 254, 0, 15, 82], ⟨areaIndex (0, 1, 5), true, ((mkRat (4729) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 237, 10, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (86023) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [248, 7, 31, 5, 252], ⟨areaIndex (3, 4, 6), true, ((mkRat (49259) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [249, 7, 31, 10, 252], ⟨areaIndex (3, 6, 9), true, ((mkRat (33703) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 21, 5, 253], ⟨areaIndex (1, 3, 4), true, ((mkRat (152867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 15, 255, 6, 84], ⟨areaIndex (0, 2, 5), true, ((mkRat (154527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 246, 33, 10, 253], ⟨areaIndex (3, 7, 9), true, ((mkRat (163747) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [256, 15, 23, 254, 18, 10, 80], ⟨areaIndex (1, 3, 5), true, ((mkRat (181251) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [262, 263, 5, 18, 1, 23, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (31877) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [247, 263, 11, 23, 245, 266, 41], ⟨areaIndex (2, 5, 7), true, ((mkRat (139343) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 30, 246, 248, 15, 247, 41], ⟨areaIndex (5, 7, 9), true, ((mkRat (3673) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [265, 6, 36], ⟨areaIndex (0, 1, 5), false, ((mkRat (539749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 268], ⟨areaIndex (0, 7, 9), true, ((mkRat (18971) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 264, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (349747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [36, 265, 6, 258, 63, 21, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (112223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [250, 22, 12, 258, 5, 262, 260], ⟨areaIndex (3, 4, 5), true, ((mkRat (24861) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [250, 22, 12, 258, 10, 259, 261], ⟨areaIndex (3, 5, 9), true, ((mkRat (117709) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [252, 31, 12, 7, 36, 269], ⟨areaIndex (0, 1, 6), false, ((mkRat (183797) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [252, 31, 12, 7, 0, 265], ⟨areaIndex (1, 3, 6), true, ((mkRat (39681) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [82, 274, 15, 6, 82], ⟨areaIndex (0, 3, 5), false, ((mkRat (512649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [45, 33, 270, 63, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (8847) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [48, 33, 264, 30, 0, 1, 257], ⟨areaIndex (0, 1, 9), true, ((mkRat (112433) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [48, 33, 264, 30, 23, 266, 267], ⟨areaIndex (2, 5, 9), true, ((mkRat (83417) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 19, 276], ⟨areaIndex (1, 2, 3), true, ((mkRat (86181) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [6, 279, 0, 15, 82], ⟨areaIndex (0, 1, 5), true, ((mkRat (151331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [29, 0, 262, 9, 41], ⟨areaIndex (1, 3, 8), true, ((mkRat (30233) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 262, 10, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (4303) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [274, 7, 31, 10, 277], ⟨areaIndex (3, 6, 9), true, ((mkRat (84303) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 21, 5, 278], ⟨areaIndex (1, 3, 4), true, ((mkRat (76463) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [23, 15, 280, 6, 84], ⟨areaIndex (0, 2, 5), true, ((mkRat (38637) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 270, 33, 10, 278], ⟨areaIndex (3, 7, 9), true, ((mkRat (32769) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [281, 15, 23, 279, 18, 10, 80], ⟨areaIndex (1, 3, 5), true, ((mkRat (36253) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [286, 287, 5, 18, 1, 23, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (797) 6250))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [283, 287, 9, 18, 2, 23, 36], ⟨areaIndex (2, 5, 8), true, ((mkRat (94417) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 30, 270, 273, 15, 271, 41], ⟨areaIndex (5, 7, 9), true, ((mkRat (23531) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [286, 12, 5, 22, 1, 31, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (10081) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 9), [284, 12, 10, 22, 279, 31, 36], ⟨areaIndex (5, 6, 9), true, ((mkRat (101461) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [22, 282, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (337331) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [290, 287, 89], ⟨areaIndex (0, 2, 4), true, ((mkRat (440767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [291, 287, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (218191) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [280, 287, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (207191) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [293, 89, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (352509) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [15, 12, 294], ⟨areaIndex (0, 6, 9), true, ((mkRat (287461) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 288, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (69969) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [33, 272, 292], ⟨areaIndex (4, 5, 7), true, ((mkRat (161439) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [275, 22, 12, 282, 10, 284, 285], ⟨areaIndex (3, 5, 9), true, ((mkRat (235511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [277, 31, 12, 7, 11, 301, 302], ⟨areaIndex (4, 6, 7), true, ((mkRat (79019) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [82, 303, 15, 6, 82], ⟨areaIndex (0, 3, 5), false, ((mkRat (128139) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 2, 3, true⟩, [82, 303, 15, 6, 37, 47], ⟨areaIndex (2, 3, 5), false, ((mkRat (48693) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [306, 31, 26, 24, 4, 305], ⟨areaIndex (0, 3, 6), false, ((mkRat (59801) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 297 (0, 2, 8) true, [((mkRat (-218191) 500000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 296 (0, 2, 4) true, [((mkRat (-440767) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 9 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 11 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 301 (3, 4, 7) false, [((mkRat (-269969) 200000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 282 (0, 1, 5) false, [((mkRat (-151331) 1000000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 18 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 295 (0, 1, 6) false, [((mkRat (-337331) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 288 (3, 7, 9) true, [((mkRat (-32769) 200000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 30 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 298 (0, 2, 9) true, [((mkRat (-207191) 500000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 6 (0, 3, 5) true, [((mkRat (-279) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 7 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 307 (0, 3, 6) true, [((mkRat (59801) 200000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 89 (0, 4, 5) false, [((mkRat (-158699) 1000000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 14 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 10 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 299 (0, 4, 6) false, [((mkRat (-352509) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 289 (1, 3, 5) false, [((mkRat (-36253) 200000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 302 (4, 5, 7) true, [((mkRat (-161439) 500000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 304 (4, 6, 7) true, [((mkRat (-79019) 200000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 300 (0, 6, 9) true, [((mkRat (-287461) 1000000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 34 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩],
    [⟨0, 1, true, ((mkRat (218191) 500000))⟩,
    ⟨1, 1, true, ((mkRat (440767) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (91407) 125000))⟩,
    ⟨3, 8, true, ((mkRat (91407) 125000))⟩,
    ⟨4, 9, true, ((mkRat (119679) 250000))⟩,
    ⟨5, 4, true, ((mkRat (151331) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (755669) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (337331) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (792381) 1000000))⟩,
    ⟨9, 13, true, ((mkRat (201577) 500000))⟩,
    ⟨10, 1, true, ((mkRat (469739) 1000000))⟩,
    ⟨10, 13, true, ((mkRat (207191) 500000))⟩,
    ⟨11, 5, true, ((mkRat (293073) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (124371) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (664001) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (92977) 500000))⟩,
    ⟨15, 4, true, ((mkRat (210407) 1000000))⟩,
    ⟨16, 13, true, ((mkRat (90393) 125000))⟩,
    ⟨17, 6, true, ((mkRat (14563) 40000))⟩,
    ⟨18, 5, false, ((mkRat (693001) 1000000))⟩,
    ⟨19, 5, false, ((mkRat (314381) 500000))⟩,
    ⟨20, 7, false, ((mkRat (21167) 40000))⟩,
    ⟨21, 6, true, ((mkRat (74009) 200000))⟩,
    ⟨3, 8, true, ((mkRat (18463) 25000))⟩,
    ⟨6, 4, false, ((mkRat (613927) 1000000))⟩,
    ⟨22, 10, true, ((mkRat (214457) 500000))⟩,
    ⟨11, 5, true, ((mkRat (298567) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (63707) 500000))⟩,
    ⟨15, 4, true, ((mkRat (221059) 1000000))⟩,
    ⟨19, 5, false, ((mkRat (313689) 500000))⟩,
    ⟨20, 7, false, ((mkRat (1321) 2500))⟩,
    ⟨21, 6, true, ((mkRat (185563) 500000))⟩,
    ⟨2, 11, true, ((mkRat (733889) 1000000))⟩,
    ⟨6, 4, false, ((mkRat (608433) 1000000))⟩,
    ⟨11, 5, true, ((mkRat (149779) 500000))⟩,
    ⟨12, 7, true, ((mkRat (63757) 500000))⟩,
    ⟨15, 4, true, ((mkRat (55371) 250000))⟩,
    ⟨19, 5, false, ((mkRat (627323) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (528259) 1000000))⟩,
    ⟨21, 6, true, ((mkRat (371161) 1000000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (469739) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (55371) 250000), (mkRat (608433) 1000000)), ((mkRat (149779) 500000), (mkRat (627323) 1000000)), ((mkRat (371161) 1000000), (mkRat (907) 1000)), ((mkRat (63757) 500000), (mkRat (528259) 1000000)), ((mkRat (18463) 25000), 1), ((mkRat (119679) 250000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (792381) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmpppmmppStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-91668928131) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-35957651259) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-18263) 500000)),
    .box (1, 3, 9) true ((mkRat (10156761809) 113375000000)),
    .box (1, 5, 7) true ((mkRat (20435897983) 250000000000)),
    .box (1, 5, 8) true ((mkRat (412866257) 200000000000)),
    .box (1, 5, 9) true ((mkRat (25829031517) 500000000000)),
    .box (1, 6, 8) true ((mkRat (19513178863) 500000000000)),
    .box (2, 5, 7) false ((mkRat (20917400121) 500000000000)),
    .box (3, 5, 8) false ((mkRat (10838680343) 200000000000)),
    .box (4, 5, 7) true ((mkRat (7029129733) 250000000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (266229447) 1000000000)),
    .capacity ⟨(1, 4, 9), [], 6, ((1, 6, 9), true)⟩ false ((mkRat (119879097) 500000000)),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (19213737) 125000000))),
    (.floor (0, 1, 7) false, ((mkRat (6406661) 12500000))),
    (.floor (0, 1, 8) false, ((mkRat (74416579) 250000000))),
    (.floor (0, 1, 9) false, ((mkRat (54371777) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (469739) 1000000))),
    (.floor (0, 2, 5) true, ((mkRat (70357037681) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 2, 9) true .box, ((mkRat (882153) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (151681247) 250000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (20336941) 25000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (480055499) 500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (238869853) 250000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (163099895761) 226750000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (418087277) 500000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (154613738761) 226750000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (392321025601821) 907000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [22, 8, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (387423) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [51, 38, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (14587) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [10, 4, 0, 18, 49], ⟨areaIndex (0, 1, 5), true, ((mkRat (76861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [6, 14, 7, 10, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (5637) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 16, 50], ⟨areaIndex (0, 4, 5), true, ((mkRat (30447) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [21, 59, 22, 0, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (10743) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [24, 1, 25, 0, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (102577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [63, 10, 62, 9, 40], ⟨areaIndex (3, 4, 5), true, ((mkRat (118651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 63, 13, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (68457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [36, 0, 62, 11, 47], ⟨areaIndex (1, 3, 6), true, ((mkRat (30711) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 9⟩), [65, 10, 62, 13, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (22551) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [31, 9, 33, 6, 54], ⟨areaIndex (0, 3, 7), true, ((mkRat (30471) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [64, 11, 36, 9, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (73323) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [67, 11, 36, 13, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (6183) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 26, 9, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (148399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [35, 5, 26, 13, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (454) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 20, 38, 13, 58], ⟨areaIndex (3, 7, 9), true, ((mkRat (31017) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [21, 18, 29, 4, 22, 12, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (173537) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [10, 23, 36, 57, 11, 22, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (24547) 250000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [9, 28, 35, 4, 13, 25, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (203503) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [71, 60, 9, 22, 1, 29, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (124799) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [33, 60, 15, 29, 68, 77, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (63539) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [35, 60, 76, 29, 13, 77, 46], ⟨areaIndex (2, 5, 9), true, ((mkRat (157859) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [66, 11, 40], ⟨areaIndex (0, 1, 6), false, ((mkRat (196039) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 11, 75], ⟨areaIndex (0, 3, 5), true, ((mkRat (71047) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 73, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (68217) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [80, 27, 75, 59, 9, 71, 69], ⟨areaIndex (3, 4, 5), true, ((mkRat (114433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [80, 27, 75, 59, 13, 72, 70], ⟨areaIndex (3, 5, 9), true, ((mkRat (24251) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 5, 0, 3, true⟩, [45, 79, 19, 60, 6, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (600633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [46, 83, 61, 81, 6, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (146083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 8, false⟩, [46, 83, 61, 81, 12, 34], ⟨areaIndex (3, 5, 8), true, ((mkRat (120099) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [85, 36, 75, 11, 0, 74], ⟨areaIndex (1, 3, 6), true, ((mkRat (67163) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [49, 87, 18, 81, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (155331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [51, 38, 20, 76, 42, 43], ⟨areaIndex (0, 2, 9), false, ((mkRat (877569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [56, 38, 73, 35, 0, 1, 3], ⟨areaIndex (0, 1, 9), true, ((mkRat (112799) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [56, 38, 73, 35, 46, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (419717) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [56, 38, 73, 35, 29, 77, 78], ⟨areaIndex (2, 5, 9), true, ((mkRat (161641) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 86, 89], ⟨areaIndex (0, 1, 2), true, ((mkRat (197207) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [92, 81, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (231123) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [92, 84, 19], ⟨areaIndex (0, 3, 5), false, ((mkRat (276213) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 88], ⟨areaIndex (1, 2, 3), true, ((mkRat (160163) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 71, 13, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (5281) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [36, 0, 74, 11, 96], ⟨areaIndex (1, 3, 6), true, ((mkRat (2282) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [83, 11, 36, 9, 96], ⟨areaIndex (3, 4, 6), true, ((mkRat (89807) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [87, 11, 36, 12, 96], ⟨areaIndex (3, 6, 8), true, ((mkRat (15727) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [84, 11, 36, 13, 96], ⟨areaIndex (3, 6, 9), true, ((mkRat (74747) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 93, 81, 95], ⟨areaIndex (0, 2, 5), true, ((mkRat (155509) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [97, 19, 29, 91, 22, 13, 90], ⟨areaIndex (1, 3, 5), true, ((mkRat (35843) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [81, 23, 36, 94, 11, 22, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (99763) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [71, 103, 9, 22, 1, 29, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (126963) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 35, 20, 83, 19, 82, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (26283) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [71, 105, 9, 27, 1, 36, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (101393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [99, 11, 40], ⟨areaIndex (0, 1, 6), false, ((mkRat (95119) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [100, 46, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (718737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [82, 9, 51], ⟨areaIndex (0, 3, 7), true, ((mkRat (111831) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 11, 105], ⟨areaIndex (0, 3, 5), true, ((mkRat (285763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 107], ⟨areaIndex (0, 7, 9), true, ((mkRat (72783) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 98, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (22187) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [109, 27, 105, 89, 9, 71, 100], ⟨areaIndex (3, 4, 5), true, ((mkRat (239057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [109, 27, 105, 89, 12, 114, 101], ⟨areaIndex (3, 5, 8), true, ((mkRat (62197) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [109, 27, 105, 89, 13, 98, 102], ⟨areaIndex (3, 5, 9), true, ((mkRat (218597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [96, 36, 105, 11, 0, 104], ⟨areaIndex (1, 3, 6), true, ((mkRat (36751) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [96, 36, 105, 11, 12, 116], ⟨areaIndex (3, 6, 8), true, ((mkRat (39679) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [49, 116, 18, 112, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (155819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [92, 117, 19, 112, 92], ⟨areaIndex (0, 3, 5), false, ((mkRat (527837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [92, 117, 19, 112, 9, 76], ⟨areaIndex (0, 4, 5), true, ((mkRat (40531) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [92, 117, 19, 112, 46, 35], ⟨areaIndex (3, 4, 5), false, ((mkRat (256191) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [110, 108, 105, 122, 12, 34, 119], ⟨areaIndex (3, 5, 8), true, ((mkRat (62731) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [51, 38, 113, 76, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (142837) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 103, 120], ⟨areaIndex (0, 1, 2), true, ((mkRat (50541) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 118], ⟨areaIndex (1, 2, 3), true, ((mkRat (83251) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [36, 0, 104, 11, 121], ⟨areaIndex (1, 3, 6), true, ((mkRat (38463) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [115, 11, 36, 9, 121], ⟨areaIndex (3, 4, 6), true, ((mkRat (189777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [124, 11, 36, 12, 121], ⟨areaIndex (3, 6, 8), true, ((mkRat (83243) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [117, 11, 36, 13, 121], ⟨areaIndex (3, 6, 9), true, ((mkRat (160791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 26, 9, 125], ⟨areaIndex (1, 3, 4), true, ((mkRat (3031) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 122, 106, 112, 123], ⟨areaIndex (0, 2, 5), true, ((mkRat (9943) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 113, 38, 13, 125], ⟨areaIndex (3, 7, 9), true, ((mkRat (5011) 31250))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [127, 19, 29, 91, 22, 13, 90], ⟨areaIndex (1, 3, 5), true, ((mkRat (180559) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [112, 23, 36, 126, 11, 22, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (1582) 15625))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [132, 133, 9, 22, 1, 29, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (31999) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [82, 133, 15, 29, 111, 137, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (17433) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 35, 113, 115, 19, 82, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (55463) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [132, 136, 9, 27, 1, 36, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (25483) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [128, 11, 40], ⟨areaIndex (0, 1, 6), false, ((mkRat (188287) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [129, 46, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (354287) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 11, 136], ⟨areaIndex (0, 3, 5), true, ((mkRat (17953) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [92, 143, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (229593) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 139], ⟨areaIndex (0, 7, 9), true, ((mkRat (148463) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 134, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (21647) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [40, 135, 143, 120, 40], ⟨areaIndex (0, 1, 5), false, ((mkRat (532193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [141, 27, 136, 120, 9, 132, 129], ⟨areaIndex (3, 4, 5), true, ((mkRat (244229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [141, 27, 136, 120, 12, 114, 130], ⟨areaIndex (3, 5, 8), true, ((mkRat (51393) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [141, 27, 136, 120, 13, 98, 131], ⟨areaIndex (3, 5, 9), true, ((mkRat (45547) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [121, 36, 136, 11, 40, 147], ⟨areaIndex (0, 1, 6), false, ((mkRat (370693) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [121, 36, 136, 11, 0, 135], ⟨areaIndex (1, 3, 6), true, ((mkRat (154089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [121, 36, 136, 11, 12, 149], ⟨areaIndex (3, 6, 8), true, ((mkRat (167551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [49, 149, 18, 143, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (156279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [92, 150, 19, 143, 92], ⟨areaIndex (0, 3, 5), false, ((mkRat (518699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [92, 150, 19, 143, 9, 76], ⟨areaIndex (0, 4, 5), true, ((mkRat (40621) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [142, 140, 136, 156, 12, 34, 153], ⟨areaIndex (3, 5, 8), true, ((mkRat (32401) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [51, 38, 145, 76, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (282777) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [56, 38, 134, 35, 29, 137, 138], ⟨areaIndex (2, 5, 9), true, ((mkRat (83613) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 133, 154], ⟨areaIndex (0, 1, 2), true, ((mkRat (408367) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 152], ⟨areaIndex (1, 2, 3), true, ((mkRat (340089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 132, 13, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (85599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [148, 11, 36, 9, 155], ⟨areaIndex (3, 4, 6), true, ((mkRat (3032) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [157, 11, 36, 12, 155], ⟨areaIndex (3, 6, 8), true, ((mkRat (34181) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [150, 11, 36, 13, 155], ⟨areaIndex (3, 6, 9), true, ((mkRat (82631) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 26, 9, 158], ⟨areaIndex (1, 3, 4), true, ((mkRat (153103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 159, 143, 144], ⟨areaIndex (0, 2, 5), true, ((mkRat (40279) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 145, 38, 13, 158], ⟨areaIndex (3, 7, 9), true, ((mkRat (40737) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [161, 19, 29, 91, 22, 13, 90], ⟨areaIndex (1, 3, 5), true, ((mkRat (18131) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [143, 23, 36, 160, 11, 22, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (50981) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [166, 167, 9, 22, 1, 29, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (128553) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [146, 167, 15, 29, 111, 171, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (8769) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 35, 145, 148, 19, 146, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (57183) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [166, 170, 9, 27, 1, 36, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (102199) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [163, 46, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (704303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [146, 9, 51], ⟨areaIndex (0, 3, 7), true, ((mkRat (228929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 11, 170], ⟨areaIndex (0, 3, 5), true, ((mkRat (143981) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [92, 177, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (57309) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 173], ⟨areaIndex (0, 7, 9), true, ((mkRat (150183) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 162, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (178599) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 168, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (87237) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [40, 169, 177, 154, 40], ⟨areaIndex (0, 1, 5), false, ((mkRat (66341) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [151, 27, 170, 154, 9, 166, 163], ⟨areaIndex (3, 4, 5), true, ((mkRat (49531) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [151, 27, 170, 154, 12, 180, 164], ⟨areaIndex (3, 5, 8), true, ((mkRat (262143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [151, 27, 170, 154, 13, 162, 165], ⟨areaIndex (3, 5, 9), true, ((mkRat (232403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [155, 36, 170, 11, 40, 182], ⟨areaIndex (0, 1, 6), false, ((mkRat (92071) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [155, 36, 170, 11, 0, 169], ⟨areaIndex (1, 3, 6), true, ((mkRat (78469) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [155, 36, 170, 11, 12, 184], ⟨areaIndex (3, 6, 8), true, ((mkRat (171431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [49, 184, 18, 177, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (156501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [92, 185, 19, 177, 92], ⟨areaIndex (0, 3, 5), false, ((mkRat (514031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [92, 185, 19, 177, 9, 76], ⟨areaIndex (0, 4, 5), true, ((mkRat (162657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [175, 174, 170, 191, 12, 34, 188], ⟨areaIndex (3, 5, 8), true, ((mkRat (262831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [51, 38, 179, 76, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (281057) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [56, 38, 168, 35, 29, 171, 172], ⟨areaIndex (2, 5, 9), true, ((mkRat (167857) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 167, 189], ⟨areaIndex (0, 1, 2), true, ((mkRat (410617) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 187], ⟨areaIndex (1, 2, 3), true, ((mkRat (171469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 166, 13, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (34457) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [183, 11, 36, 9, 190], ⟨areaIndex (3, 4, 6), true, ((mkRat (19643) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [192, 11, 36, 12, 190], ⟨areaIndex (3, 6, 8), true, ((mkRat (21639) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [185, 11, 36, 13, 190], ⟨areaIndex (3, 6, 9), true, ((mkRat (167607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 26, 9, 193], ⟨areaIndex (1, 3, 4), true, ((mkRat (3851) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 194, 177, 178], ⟨areaIndex (0, 2, 5), true, ((mkRat (162023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 179, 38, 13, 193], ⟨areaIndex (3, 7, 9), true, ((mkRat (82257) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [196, 19, 29, 91, 22, 13, 90], ⟨areaIndex (1, 3, 5), true, ((mkRat (45403) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [177, 23, 36, 195, 11, 22, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (20469) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [201, 202, 9, 22, 1, 29, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (32211) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [181, 202, 15, 29, 176, 206, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (282099) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 35, 179, 183, 19, 181, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (23299) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [201, 205, 9, 27, 1, 36, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (102353) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [198, 46, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (701921) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [181, 9, 51], ⟨areaIndex (0, 3, 7), true, ((mkRat (9261) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 11, 205], ⟨areaIndex (0, 3, 5), true, ((mkRat (57669) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [92, 212, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (458089) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 208], ⟨areaIndex (0, 7, 9), true, ((mkRat (60499) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 197, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (71657) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 203, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (175257) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [40, 204, 212, 189, 40], ⟨areaIndex (0, 1, 5), false, ((mkRat (530043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [186, 27, 205, 189, 9, 201, 198], ⟨areaIndex (3, 4, 5), true, ((mkRat (249411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [186, 27, 205, 189, 12, 215, 199], ⟨areaIndex (3, 5, 8), true, ((mkRat (264609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [186, 27, 205, 189, 13, 197, 200], ⟨areaIndex (3, 5, 9), true, ((mkRat (1467) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [190, 36, 205, 11, 40, 217], ⟨areaIndex (0, 1, 6), false, ((mkRat (183513) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [190, 36, 205, 11, 0, 204], ⟨areaIndex (1, 3, 6), true, ((mkRat (79209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [190, 36, 205, 11, 12, 219], ⟨areaIndex (3, 6, 8), true, ((mkRat (86717) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [49, 219, 18, 212, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (7831) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [92, 220, 19, 212, 92], ⟨areaIndex (0, 3, 5), false, ((mkRat (255857) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [92, 220, 19, 212, 9, 76], ⟨areaIndex (0, 4, 5), true, ((mkRat (651) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [210, 209, 205, 226, 12, 34, 223], ⟨areaIndex (3, 5, 8), true, ((mkRat (132367) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [51, 38, 214, 76, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (111997) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [56, 38, 203, 35, 29, 206, 207], ⟨areaIndex (2, 5, 9), true, ((mkRat (84133) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 202, 224], ⟨areaIndex (0, 1, 2), true, ((mkRat (411643) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 222], ⟨areaIndex (1, 2, 3), true, ((mkRat (172209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 201, 13, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (172941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [218, 11, 36, 9, 225], ⟨areaIndex (3, 4, 6), true, ((mkRat (98819) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [227, 11, 36, 12, 225], ⟨areaIndex (3, 6, 8), true, ((mkRat (87121) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [220, 11, 36, 13, 225], ⟨areaIndex (3, 6, 9), true, ((mkRat (168787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 26, 9, 228], ⟨areaIndex (1, 3, 4), true, ((mkRat (77313) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 229, 212, 213], ⟨areaIndex (0, 2, 5), true, ((mkRat (162557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 214, 38, 13, 228], ⟨areaIndex (3, 7, 9), true, ((mkRat (165493) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [231, 19, 29, 91, 22, 13, 90], ⟨areaIndex (1, 3, 5), true, ((mkRat (22721) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [212, 23, 36, 230, 11, 22, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (1602) 15625))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [236, 237, 9, 22, 1, 29, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (129021) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [216, 237, 15, 29, 211, 241, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (282923) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 35, 214, 218, 19, 216, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (11771) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [216, 9, 51], ⟨areaIndex (0, 3, 7), true, ((mkRat (233091) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 11, 240], ⟨areaIndex (0, 3, 5), true, ((mkRat (18033) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [92, 245, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (228953) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 243], ⟨areaIndex (0, 7, 9), true, ((mkRat (30371) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 232, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (358941) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 238, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (351493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [40, 239, 245, 224, 40], ⟨areaIndex (0, 1, 5), false, ((mkRat (66213) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [221, 27, 240, 224, 9, 236, 233], ⟨areaIndex (3, 4, 5), true, ((mkRat (250389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [221, 27, 240, 224, 12, 248, 234], ⟨areaIndex (3, 5, 8), true, ((mkRat (265889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [221, 27, 240, 224, 13, 232, 235], ⟨areaIndex (3, 5, 9), true, ((mkRat (58977) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [225, 36, 240, 11, 40, 250], ⟨areaIndex (0, 1, 6), false, ((mkRat (366393) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [225, 36, 240, 11, 0, 239], ⟨areaIndex (1, 3, 6), true, ((mkRat (159163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [49, 252, 18, 245, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (39169) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [92, 253, 19, 245, 92], ⟨areaIndex (0, 3, 5), false, ((mkRat (255263) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [51, 38, 247, 76, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (55877) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [56, 38, 238, 35, 29, 241, 242], ⟨areaIndex (2, 5, 9), true, ((mkRat (21063) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 237, 256], ⟨areaIndex (0, 1, 2), true, ((mkRat (412233) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 255], ⟨areaIndex (1, 2, 3), true, ((mkRat (345163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 236, 13, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (173351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [251, 11, 36, 9, 257], ⟨areaIndex (3, 4, 6), true, ((mkRat (49569) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [252, 11, 36, 12, 257], ⟨areaIndex (3, 6, 8), true, ((mkRat (87429) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [253, 11, 36, 13, 257], ⟨areaIndex (3, 6, 9), true, ((mkRat (42349) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 26, 9, 258], ⟨areaIndex (1, 3, 4), true, ((mkRat (77481) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 259, 245, 246], ⟨areaIndex (0, 2, 5), true, ((mkRat (162839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 247, 38, 13, 258], ⟨areaIndex (3, 7, 9), true, ((mkRat (33211) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [261, 19, 29, 91, 22, 13, 90], ⟨areaIndex (1, 3, 5), true, ((mkRat (181847) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [245, 23, 36, 260, 11, 22, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (25657) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [266, 267, 9, 22, 1, 29, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (807) 6250))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [249, 267, 15, 29, 244, 271, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (28341) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 35, 247, 251, 19, 249, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (118407) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [249, 9, 51], ⟨areaIndex (0, 3, 7), true, ((mkRat (23407) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 11, 270], ⟨areaIndex (0, 3, 5), true, ((mkRat (72157) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [92, 275, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (228903) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 273], ⟨areaIndex (0, 7, 9), true, ((mkRat (304407) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 262, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (359351) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 268, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (70411) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [40, 269, 275, 256, 40], ⟨areaIndex (0, 1, 5), false, ((mkRat (21181) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [254, 27, 270, 256, 9, 266, 263], ⟨areaIndex (3, 4, 5), true, ((mkRat (62729) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [254, 27, 270, 256, 12, 278, 264], ⟨areaIndex (3, 5, 8), true, ((mkRat (133291) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [254, 27, 270, 256, 13, 262, 265], ⟨areaIndex (3, 5, 9), true, ((mkRat (14783) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [257, 36, 270, 11, 40, 280], ⟨areaIndex (0, 1, 6), false, ((mkRat (732131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [257, 36, 270, 11, 0, 269], ⟨areaIndex (1, 3, 6), true, ((mkRat (39887) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [49, 282, 18, 275, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (156707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [92, 283, 19, 275, 92], ⟨areaIndex (0, 3, 5), false, ((mkRat (254953) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [51, 38, 277, 76, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (558073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [56, 38, 268, 35, 29, 271, 272], ⟨areaIndex (2, 5, 9), true, ((mkRat (527) 3125))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 267, 286], ⟨areaIndex (0, 1, 2), true, ((mkRat (206273) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 285], ⟨areaIndex (1, 2, 3), true, ((mkRat (86387) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 266, 13, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (86793) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [281, 11, 36, 9, 287], ⟨areaIndex (3, 4, 6), true, ((mkRat (99307) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [282, 11, 36, 12, 287], ⟨areaIndex (3, 6, 8), true, ((mkRat (175197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [283, 11, 36, 13, 287], ⟨areaIndex (3, 6, 9), true, ((mkRat (33943) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 26, 9, 288], ⟨areaIndex (1, 3, 4), true, ((mkRat (31031) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 289, 275, 276], ⟨areaIndex (0, 2, 5), true, ((mkRat (162997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 277, 38, 13, 288], ⟨areaIndex (3, 7, 9), true, ((mkRat (166379) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [291, 19, 29, 91, 22, 13, 90], ⟨areaIndex (1, 3, 5), true, ((mkRat (2842) 15625))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [275, 23, 36, 290, 11, 22, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (102681) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [296, 297, 9, 22, 1, 29, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (16147) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [279, 297, 15, 29, 274, 301, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (283699) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 35, 277, 281, 19, 279, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (59399) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [279, 9, 51], ⟨areaIndex (0, 3, 7), true, ((mkRat (29329) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 11, 300], ⟨areaIndex (0, 3, 5), true, ((mkRat (288681) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [92, 305, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (457753) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 303], ⟨areaIndex (0, 7, 9), true, ((mkRat (152399) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 292, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (179793) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 298, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (352379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [40, 299, 305, 286, 40], ⟨areaIndex (0, 1, 5), false, ((mkRat (529431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [284, 27, 300, 286, 9, 296, 293], ⟨areaIndex (3, 4, 5), true, ((mkRat (251203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [284, 27, 300, 286, 12, 308, 294], ⟨areaIndex (3, 5, 8), true, ((mkRat (266959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [284, 27, 300, 286, 13, 292, 295], ⟨areaIndex (3, 5, 9), true, ((mkRat (47371) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [287, 36, 300, 11, 40, 310], ⟨areaIndex (0, 1, 6), false, ((mkRat (182947) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [287, 36, 300, 11, 0, 299], ⟨areaIndex (1, 3, 6), true, ((mkRat (639) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [49, 312, 18, 305, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (39181) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [92, 313, 19, 305, 92], ⟨areaIndex (0, 3, 5), false, ((mkRat (509579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [51, 38, 307, 76, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (278841) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [56, 38, 298, 35, 29, 301, 302], ⟨areaIndex (2, 5, 9), true, ((mkRat (168719) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 297, 316], ⟨areaIndex (0, 1, 2), true, ((mkRat (412721) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 315], ⟨areaIndex (1, 2, 3), true, ((mkRat (1383) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 296, 13, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (86861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [311, 11, 36, 9, 317], ⟨areaIndex (3, 4, 6), true, ((mkRat (198793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [312, 11, 36, 12, 317], ⟨areaIndex (3, 6, 8), true, ((mkRat (87689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [313, 11, 36, 13, 317], ⟨areaIndex (3, 6, 9), true, ((mkRat (42471) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 1, 26, 9, 318], ⟨areaIndex (1, 3, 4), true, ((mkRat (2426) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 319, 305, 306], ⟨areaIndex (0, 2, 5), true, ((mkRat (32617) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 307, 38, 13, 318], ⟨areaIndex (3, 7, 9), true, ((mkRat (166561) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [321, 19, 29, 91, 22, 13, 90], ⟨areaIndex (1, 3, 5), true, ((mkRat (18191) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [305, 23, 36, 320, 11, 22, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (10271) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [326, 327, 9, 22, 1, 29, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (129207) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [309, 327, 15, 29, 304, 331, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (35483) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 35, 307, 311, 19, 309, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (23803) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 11, 330], ⟨areaIndex (0, 3, 5), true, ((mkRat (28871) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [92, 334, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (114431) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 333], ⟨areaIndex (0, 7, 9), true, ((mkRat (61003) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 322, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (179861) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 328, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (352561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [40, 329, 334, 316, 40], ⟨areaIndex (0, 1, 5), false, ((mkRat (26469) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [40, 329, 334, 316, 76, 26, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (113101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [314, 27, 330, 316, 9, 326, 323], ⟨areaIndex (3, 4, 5), true, ((mkRat (251359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [314, 27, 330, 316, 12, 337, 324], ⟨areaIndex (3, 5, 8), true, ((mkRat (267161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [314, 27, 330, 316, 13, 322, 325], ⟨areaIndex (3, 5, 9), true, ((mkRat (23703) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [317, 36, 330, 11, 40, 339], ⟨areaIndex (0, 1, 6), false, ((mkRat (731607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [49, 342, 18, 334, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (156733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [92, 343, 19, 334, 92], ⟨areaIndex (0, 3, 5), false, ((mkRat (127351) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [51, 38, 336, 76, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (111493) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [56, 38, 328, 35, 29, 331, 332], ⟨areaIndex (2, 5, 9), true, ((mkRat (42191) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 327, 345], ⟨areaIndex (0, 1, 2), true, ((mkRat (206409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 326, 13, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (86899) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [343, 11, 36, 13, 346], ⟨areaIndex (3, 6, 9), true, ((mkRat (84987) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 348, 334, 335], ⟨areaIndex (0, 2, 5), true, ((mkRat (32627) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [35, 336, 38, 13, 347], ⟨areaIndex (3, 7, 9), true, ((mkRat (83331) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [334, 23, 36, 349, 11, 22, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (102727) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 35, 336, 341, 19, 338, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (23827) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [348, 352, 19], ⟨areaIndex (0, 2, 9), true, ((mkRat (424899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 11, 354], ⟨areaIndex (0, 3, 5), true, ((mkRat (288727) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 353, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (176331) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [38, 340, 355], ⟨areaIndex (4, 5, 7), true, ((mkRat (81309) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [344, 27, 354, 345, 13, 350, 351], ⟨areaIndex (3, 5, 9), true, ((mkRat (237123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [346, 36, 354, 11, 15, 358, 359], ⟨areaIndex (4, 6, 7), true, ((mkRat (39809) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [92, 360, 19, 357, 9, 76], ⟨areaIndex (0, 4, 5), true, ((mkRat (162843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [55, 36, 32, 30, 7, 9, 362], ⟨areaIndex (0, 4, 6), true, ((mkRat (374001) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 358 (3, 4, 7) false, [((mkRat (-676331) 500000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 22 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 353 (3, 7, 9) true, [((mkRat (-83331) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 356 (0, 2, 9) true, [((mkRat (-424899) 1000000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 357 (0, 3, 5) true, [((mkRat (-288727) 1000000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 18 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 363 (0, 4, 6) false, [((mkRat (-374001) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 359 (4, 5, 7) true, [((mkRat (-81309) 250000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 361 (4, 6, 7) true, [((mkRat (-39809) 100000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 15 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 11 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩],
    [⟨0, 9, true, ((mkRat (240911) 500000))⟩,
    ⟨1, 4, false, ((mkRat (303721) 500000))⟩,
    ⟨2, 12, false, ((mkRat (788811) 1000000))⟩,
    ⟨3, 1, true, ((mkRat (481661) 1000000))⟩,
    ⟨4, 5, true, ((mkRat (12373) 40000))⟩,
    ⟨5, 4, true, ((mkRat (225673) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (385859) 1000000))⟩,
    ⟨7, 5, false, ((mkRat (624179) 1000000))⟩,
    ⟨8, 7, false, ((mkRat (523043) 1000000))⟩,
    ⟨9, 8, true, ((mkRat (738809) 1000000))⟩,
    ⟨1, 4, false, ((mkRat (23907) 40000))⟩,
    ⟨4, 5, true, ((mkRat (154857) 500000))⟩,
    ⟨10, 7, true, ((mkRat (32221) 250000))⟩,
    ⟨5, 4, true, ((mkRat (2823) 12500))⟩,
    ⟨6, 6, true, ((mkRat (385987) 1000000))⟩,
    ⟨7, 5, false, ((mkRat (624157) 1000000))⟩,
    ⟨8, 7, false, ((mkRat (261513) 500000))⟩,
    ⟨1, 4, false, ((mkRat (298643) 500000))⟩,
    ⟨4, 5, true, ((mkRat (30973) 100000))⟩,
    ⟨10, 7, true, ((mkRat (2014) 15625))⟩],
    [((mkRat (347) 500), 1), ((mkRat (481661) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2823) 12500), (mkRat (298643) 500000)), ((mkRat (30973) 100000), (mkRat (624157) 1000000)), ((mkRat (385987) 1000000), (mkRat (907) 1000)), ((mkRat (2014) 15625), (mkRat (261513) 500000)), ((mkRat (738809) 1000000), 1), ((mkRat (240911) 500000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (788811) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmpppmmppStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmppStage0Facts0 : List SFact := (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmpppmmppStage0SignData1 : List SignStep := (bittt_node_rmpppmmppStage0.signs.drop 0).take 8
def bittt_node_rmpppmmppStage0Facts1 : List SFact := bittt_node_rmpppmmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppStage0Facts0
theorem bittt_node_rmpppmmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts0 bittt_node_rmpppmmppStage0SignData1 = some bittt_node_rmpppmmppStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmppStage0SignData2 : List SignStep := (bittt_node_rmpppmmppStage0.signs.drop 8).take 8
def bittt_node_rmpppmmppStage0Facts2 : List SFact := bittt_node_rmpppmmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppStage0Facts1
theorem bittt_node_rmpppmmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts1 bittt_node_rmpppmmppStage0SignData2 = some bittt_node_rmpppmmppStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmppStage0SignData3 : List SignStep := (bittt_node_rmpppmmppStage0.signs.drop 16).take 8
def bittt_node_rmpppmmppStage0Facts3 : List SFact := bittt_node_rmpppmmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppStage0Facts2
theorem bittt_node_rmpppmmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts2 bittt_node_rmpppmmppStage0SignData3 = some bittt_node_rmpppmmppStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmppStage0SignData4 : List SignStep := (bittt_node_rmpppmmppStage0.signs.drop 24).take 8
def bittt_node_rmpppmmppStage0Facts4 : List SFact := bittt_node_rmpppmmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppStage0Facts3
theorem bittt_node_rmpppmmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts3 bittt_node_rmpppmmppStage0SignData4 = some bittt_node_rmpppmmppStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmppStage0SignData5 : List SignStep := (bittt_node_rmpppmmppStage0.signs.drop 32).take 7
def bittt_node_rmpppmmppStage0Facts5 : List SFact := bittt_node_rmpppmmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppStage0Facts4
theorem bittt_node_rmpppmmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts4 bittt_node_rmpppmmppStage0SignData5 = some bittt_node_rmpppmmppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts0 bittt_node_rmpppmmppStage0.signs = some bittt_node_rmpppmmppStage0Facts5 := by
  let chunks := bittt_node_rmpppmmppStage0SignData1 ++ (bittt_node_rmpppmmppStage0SignData2 ++ (bittt_node_rmpppmmppStage0SignData3 ++ (bittt_node_rmpppmmppStage0SignData4 ++ (bittt_node_rmpppmmppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts0 steps = some bittt_node_rmpppmmppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmppStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmppStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmppStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmppStage0Signs4_checked (bittt_node_rmpppmmppStage0Signs5_checked)))))

theorem bittt_node_rmpppmmppStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmppStage0.area.seeds (48,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Seeds_checked : bittt_node_rmpppmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmppStage0Seeds0_checked, bittt_node_rmpppmmppStage0Seeds1_checked, bittt_node_rmpppmmppStage0Seeds2_checked, bittt_node_rmpppmmppStage0Seeds3_checked, bittt_node_rmpppmmppStage0Seeds4_checked, bittt_node_rmpppmmppStage0Seeds5_checked, bittt_node_rmpppmmppStage0Seeds6_checked]

def bittt_node_rmpppmmppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (139010629) 500000000))⟩,
    ⟨19, true, ((mkRat (54371777) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨259, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨29, false, ((mkRat (882153) 1000000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨234, false, ((mkRat (177244031773) 226750000000))⟩,
    ⟨239, false, ((mkRat (614110553769) 1000000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨359, false, ((mkRat (481009) 1000000))⟩,
    ⟨35, false, ((mkRat (667009) 1000000))⟩,
    ⟨49, false, ((mkRat (73843) 125000))⟩,
    ⟨17, true, ((mkRat (247281) 500000))⟩,
    ⟨15, true, ((mkRat (147609) 1000000))⟩,
    ⟨135, true, ((mkRat (26431) 250000))⟩,
    ⟨345, true, ((mkRat (114549) 1000000))⟩,
    ⟨139, true, ((mkRat (13021) 100000))⟩,
    ⟨136, true, ((mkRat (6969) 62500))⟩,
    ⟨359, true, ((mkRat (109701) 1000000))⟩,
    ⟨37, true, ((mkRat (66451) 500000))⟩,
    ⟨346, true, ((mkRat (6641) 50000))⟩,
    ⟨369, true, ((mkRat (56029) 500000))⟩,
    ⟨134, true, ((mkRat (5863) 40000))⟩,
    ⟨49, true, ((mkRat (9953) 50000))⟩,
    ⟨25, true, ((mkRat (21577) 200000))⟩,
    ⟨139, true, ((mkRat (71747) 500000))⟩,
    ⟨379, true, ((mkRat (76589) 500000))⟩,
    ⟨135, true, ((mkRat (85681) 500000))⟩,
    ⟨245, true, ((mkRat (119699) 1000000))⟩,
    ⟨257, true, ((mkRat (60431) 250000))⟩,
    ⟨259, true, ((mkRat (74969) 500000))⟩,
    ⟨12, true, ((mkRat (174247) 500000))⟩,
    ⟨16, false, ((mkRat (99437) 125000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨347, true, ((mkRat (169589) 500000))⟩,
    ⟨25, true, ((mkRat (110957) 1000000))⟩,
    ⟨345, true, ((mkRat (54219) 250000))⟩,
    ⟨359, true, ((mkRat (91883) 500000))⟩,
    ⟨35, false, ((mkRat (608293) 1000000))⟩,
    ⟨136, true, ((mkRat (66151) 500000))⟩,
    ⟨29, false, ((mkRat (879037) 1000000))⟩,
    ⟨19, true, ((mkRat (223263) 1000000))⟩,
    ⟨39, false, ((mkRat (841067) 1000000))⟩,
    ⟨259, true, ((mkRat (156251) 1000000))⟩,
    ⟨359, false, ((mkRat (469067) 1000000))⟩,
    ⟨35, false, ((mkRat (564301) 1000000))⟩,
    ⟨123, true, ((mkRat (159151) 500000))⟩,
    ⟨17, true, ((mkRat (250157) 500000))⟩,
    ⟨15, true, ((mkRat (150799) 1000000))⟩,
    ⟨45, true, ((mkRat (158699) 1000000))⟩,
    ⟨139, true, ((mkRat (33543) 200000))⟩,
    ⟨136, true, ((mkRat (17827) 125000))⟩,
    ⟨346, true, ((mkRat (86929) 500000))⟩,
    ⟨369, true, ((mkRat (7233) 50000))⟩,
    ⟨25, true, ((mkRat (148253) 1000000))⟩,
    ⟨135, true, ((mkRat (177961) 1000000))⟩,
    ⟨245, true, ((mkRat (7851) 62500))⟩,
    ⟨257, true, ((mkRat (265591) 1000000))⟩,
    ⟨579, true, ((mkRat (101579) 1000000))⟩,
    ⟨16, false, ((mkRat (23887) 31250))⟩,
    ⟨37, true, ((mkRat (214491) 1000000))⟩,
    ⟨79, true, ((mkRat (287579) 1000000))⟩,
    ⟨345, true, ((mkRat (236087) 1000000))⟩,
    ⟨359, true, ((mkRat (214301) 1000000))⟩,
    ⟨136, true, ((mkRat (17963) 125000))⟩,
    ⟨35, false, ((mkRat (266883) 500000))⟩,
    ⟨49, false, ((mkRat (116433) 200000))⟩,
    ⟨19, true, ((mkRat (22401) 100000))⟩,
    ⟨259, true, ((mkRat (40933) 250000))⟩,
    ⟨123, true, ((mkRat (41213) 125000))⟩,
    ⟨17, true, ((mkRat (505959) 1000000))⟩,
    ⟨15, true, ((mkRat (151047) 1000000))⟩,
    ⟨136, true, ((mkRat (37981) 250000))⟩,
    ⟨346, true, ((mkRat (11697) 62500))⟩,
    ⟨369, true, ((mkRat (9891) 62500))⟩,
    ⟨134, true, ((mkRat (29747) 200000))⟩,
    ⟨25, true, ((mkRat (152703) 1000000))⟩,
    ⟨379, true, ((mkRat (31361) 200000))⟩,
    ⟨135, true, ((mkRat (44851) 250000))⟩,
    ⟨245, true, ((mkRat (63299) 500000))⟩,
    ⟨257, true, ((mkRat (274951) 1000000))⟩,
    ⟨579, true, ((mkRat (109029) 1000000))⟩,
    ⟨15, false, ((mkRat (135399) 250000))⟩,
    ⟨16, false, ((mkRat (188769) 250000))⟩,
    ⟨79, true, ((mkRat (295029) 1000000))⟩,
    ⟨347, true, ((mkRat (68561) 200000))⟩,
    ⟨345, true, ((mkRat (241321) 1000000))⟩,
    ⟨359, true, ((mkRat (112703) 500000))⟩,
    ⟨16, false, ((mkRat (745897) 1000000))⟩,
    ⟨136, true, ((mkRat (9511) 62500))⟩,
    ⟨35, false, ((mkRat (522661) 1000000))⟩,
    ⟨49, false, ((mkRat (114943) 200000))⟩,
    ⟨19, true, ((mkRat (28093) 125000))⟩,
    ⟨259, true, ((mkRat (6627) 40000))⟩,
    ⟨123, true, ((mkRat (5284) 15625))⟩,
    ⟨15, true, ((mkRat (15129) 100000))⟩,
    ⟨139, true, ((mkRat (169227) 1000000))⟩,
    ⟨346, true, ((mkRat (192059) 1000000))⟩,
    ⟨369, true, ((mkRat (32719) 200000))⟩,
    ⟨134, true, ((mkRat (150663) 1000000))⟩,
    ⟨25, true, ((mkRat (153859) 1000000))⟩,
    ⟨379, true, ((mkRat (40011) 250000))⟩,
    ⟨135, true, ((mkRat (180533) 1000000))⟩,
    ⟨245, true, ((mkRat (127067) 1000000))⟩,
    ⟨257, true, ((mkRat (276011) 1000000))⟩,
    ⟨579, true, ((mkRat (112701) 1000000))⟩,
    ⟨15, false, ((mkRat (540467) 1000000))⟩,
    ⟨37, true, ((mkRat (109059) 500000))⟩,
    ⟨79, true, ((mkRat (298701) 1000000))⟩,
    ⟨347, true, ((mkRat (86511) 250000))⟩,
    ⟨345, true, ((mkRat (48953) 200000))⟩,
    ⟨359, true, ((mkRat (230429) 1000000))⟩,
    ⟨16, false, ((mkRat (370149) 500000))⟩,
    ⟨136, true, ((mkRat (15561) 100000))⟩,
    ⟨35, false, ((mkRat (258819) 500000))⟩,
    ⟨49, false, ((mkRat (571043) 1000000))⟩,
    ⟨259, true, ((mkRat (2077) 12500))⟩,
    ⟨123, true, ((mkRat (34161) 100000))⟩,
    ⟨17, true, ((mkRat (506299) 1000000))⟩,
    ⟨139, true, ((mkRat (170577) 1000000))⟩,
    ⟨346, true, ((mkRat (97271) 500000))⟩,
    ⟨369, true, ((mkRat (41521) 250000))⟩,
    ⟨134, true, ((mkRat (151631) 1000000))⟩,
    ⟨25, true, ((mkRat (154147) 1000000))⟩,
    ⟨379, true, ((mkRat (161671) 1000000))⟩,
    ⟨135, true, ((mkRat (180897) 1000000))⟩,
    ⟨245, true, ((mkRat (127259) 1000000))⟩,
    ⟨257, true, ((mkRat (277121) 1000000))⟩,
    ⟨579, true, ((mkRat (14367) 125000))⟩,
    ⟨15, false, ((mkRat (540103) 1000000))⟩,
    ⟨37, true, ((mkRat (221357) 1000000))⟩,
    ⟨79, true, ((mkRat (37617) 125000))⟩,
    ⟨347, true, ((mkRat (347671) 1000000))⟩,
    ⟨345, true, ((mkRat (30829) 125000))⟩,
    ⟨359, true, ((mkRat (232967) 1000000))⟩,
    ⟨16, false, ((mkRat (46107) 62500))⟩,
    ⟨136, true, ((mkRat (31437) 200000))⟩,
    ⟨35, false, ((mkRat (5151) 10000))⟩,
    ⟨49, false, ((mkRat (71101) 125000))⟩,
    ⟨19, true, ((mkRat (56197) 250000))⟩,
    ⟨259, true, ((mkRat (83223) 500000))⟩,
    ⟨123, true, ((mkRat (68637) 200000))⟩,
    ⟨17, true, ((mkRat (506603) 1000000))⟩,
    ⟨15, true, ((mkRat (30261) 200000))⟩,
    ⟨139, true, ((mkRat (34251) 200000))⟩,
    ⟨346, true, ((mkRat (195837) 1000000))⟩,
    ⟨369, true, ((mkRat (167361) 1000000))⟩,
    ⟨134, true, ((mkRat (152227) 1000000))⟩,
    ⟨25, true, ((mkRat (154317) 1000000))⟩,
    ⟨379, true, ((mkRat (162671) 1000000))⟩,
    ⟨135, true, ((mkRat (181077) 1000000))⟩,
    ⟨245, true, ((mkRat (127377) 1000000))⟩,
    ⟨257, true, ((mkRat (69469) 250000))⟩,
    ⟨579, true, ((mkRat (116207) 1000000))⟩,
    ⟨15, false, ((mkRat (539923) 1000000))⟩,
    ⟨37, true, ((mkRat (27873) 125000))⟩,
    ⟨79, true, ((mkRat (302207) 1000000))⟩,
    ⟨347, true, ((mkRat (348671) 1000000))⟩,
    ⟨345, true, ((mkRat (24763) 100000))⟩,
    ⟨359, true, ((mkRat (117121) 500000))⟩,
    ⟨16, false, ((mkRat (736387) 1000000))⟩,
    ⟨136, true, ((mkRat (19749) 125000))⟩,
    ⟨35, false, ((mkRat (20553) 40000))⟩,
    ⟨49, false, ((mkRat (567537) 1000000))⟩,
    ⟨19, true, ((mkRat (224827) 1000000))⟩,
    ⟨259, true, ((mkRat (166631) 1000000))⟩,
    ⟨123, true, ((mkRat (42999) 125000))⟩,
    ⟨17, true, ((mkRat (126689) 250000))⟩,
    ⟨15, true, ((mkRat (75659) 500000))⟩,
    ⟨139, true, ((mkRat (21459) 125000))⟩,
    ⟨346, true, ((mkRat (24563) 125000))⟩,
    ⟨369, true, ((mkRat (168007) 1000000))⟩,
    ⟨134, true, ((mkRat (19071) 125000))⟩,
    ⟨25, true, ((mkRat (154427) 1000000))⟩,
    ⟨379, true, ((mkRat (40811) 250000))⟩,
    ⟨135, true, ((mkRat (7247) 40000))⟩,
    ⟨245, true, ((mkRat (63723) 500000))⟩,
    ⟨257, true, ((mkRat (55659) 200000))⟩,
    ⟨579, true, ((mkRat (58461) 500000))⟩,
    ⟨15, false, ((mkRat (21593) 40000))⟩,
    ⟨37, true, ((mkRat (13999) 62500))⟩,
    ⟨79, true, ((mkRat (151461) 500000))⟩,
    ⟨347, true, ((mkRat (87311) 250000))⟩,
    ⟨345, true, ((mkRat (31021) 125000))⟩,
    ⟨359, true, ((mkRat (117449) 500000))⟩,
    ⟨16, false, ((mkRat (147143) 200000))⟩,
    ⟨136, true, ((mkRat (79201) 500000))⟩,
    ⟨35, false, ((mkRat (513169) 1000000))⟩,
    ⟨49, false, ((mkRat (283411) 500000))⟩,
    ⟨19, true, ((mkRat (224847) 1000000))⟩,
    ⟨259, true, ((mkRat (166737) 1000000))⟩,
    ⟨123, true, ((mkRat (172201) 500000))⟩,
    ⟨17, true, ((mkRat (10137) 20000))⟩,
    ⟨15, true, ((mkRat (37831) 250000))⟩,
    ⟨139, true, ((mkRat (171911) 1000000))⟩,
    ⟨346, true, ((mkRat (196853) 1000000))⟩,
    ⟨369, true, ((mkRat (168341) 1000000))⟩,
    ⟨134, true, ((mkRat (152761) 1000000))⟩,
    ⟨25, true, ((mkRat (15449) 100000))⟩,
    ⟨379, true, ((mkRat (163567) 1000000))⟩,
    ⟨135, true, ((mkRat (7249) 40000))⟩,
    ⟨245, true, ((mkRat (63743) 500000))⟩,
    ⟨257, true, ((mkRat (17409) 62500))⟩,
    ⟨579, true, ((mkRat (58659) 500000))⟩,
    ⟨15, false, ((mkRat (21591) 40000))⟩,
    ⟨37, true, ((mkRat (224557) 1000000))⟩,
    ⟨79, true, ((mkRat (151659) 500000))⟩,
    ⟨347, true, ((mkRat (349567) 1000000))⟩,
    ⟨345, true, ((mkRat (31057) 125000))⟩,
    ⟨359, true, ((mkRat (235239) 1000000))⟩,
    ⟨16, false, ((mkRat (735369) 1000000))⟩,
    ⟨136, true, ((mkRat (79307) 500000))⟩,
    ⟨35, false, ((mkRat (128207) 250000))⟩,
    ⟨49, false, ((mkRat (283213) 500000))⟩,
    ⟨19, true, ((mkRat (224859) 1000000))⟩,
    ⟨259, true, ((mkRat (166799) 1000000))⟩,
    ⟨123, true, ((mkRat (172307) 500000))⟩,
    ⟨17, true, ((mkRat (63363) 125000))⟩,
    ⟨15, true, ((mkRat (4729) 31250))⟩,
    ⟨139, true, ((mkRat (86023) 500000))⟩,
    ⟨346, true, ((mkRat (49259) 250000))⟩,
    ⟨369, true, ((mkRat (33703) 200000))⟩,
    ⟨134, true, ((mkRat (152867) 1000000))⟩,
    ⟨25, true, ((mkRat (154527) 1000000))⟩,
    ⟨379, true, ((mkRat (163747) 1000000))⟩,
    ⟨135, true, ((mkRat (181251) 1000000))⟩,
    ⟨245, true, ((mkRat (31877) 250000))⟩,
    ⟨257, true, ((mkRat (139343) 500000))⟩,
    ⟨579, true, ((mkRat (3673) 31250))⟩,
    ⟨15, false, ((mkRat (539749) 1000000))⟩,
    ⟨79, true, ((mkRat (18971) 62500))⟩,
    ⟨347, true, ((mkRat (349747) 1000000))⟩,
    ⟨459, true, ((mkRat (112223) 1000000))⟩,
    ⟨345, true, ((mkRat (24861) 100000))⟩,
    ⟨359, true, ((mkRat (117709) 500000))⟩,
    ⟨16, false, ((mkRat (183797) 250000))⟩,
    ⟨136, true, ((mkRat (39681) 250000))⟩,
    ⟨35, false, ((mkRat (512649) 1000000))⟩,
    ⟨49, false, ((mkRat (8847) 15625))⟩,
    ⟨19, true, ((mkRat (112433) 500000))⟩,
    ⟨259, true, ((mkRat (83417) 500000))⟩,
    ⟨123, true, ((mkRat (86181) 250000))⟩,
    ⟨15, true, ((mkRat (151331) 1000000))⟩,
    ⟨138, true, ((mkRat (30233) 100000))⟩,
    ⟨139, true, ((mkRat (4303) 25000))⟩,
    ⟨369, true, ((mkRat (84303) 500000))⟩,
    ⟨134, true, ((mkRat (76463) 500000))⟩,
    ⟨25, true, ((mkRat (38637) 250000))⟩,
    ⟨379, true, ((mkRat (32769) 200000))⟩,
    ⟨135, true, ((mkRat (36253) 200000))⟩,
    ⟨245, true, ((mkRat (797) 6250))⟩,
    ⟨258, true, ((mkRat (94417) 500000))⟩,
    ⟨579, true, ((mkRat (23531) 200000))⟩,
    ⟨456, true, ((mkRat (10081) 100000))⟩,
    ⟨569, true, ((mkRat (101461) 1000000))⟩,
    ⟨16, true, ((mkRat (337331) 1000000))⟩,
    ⟨24, true, ((mkRat (440767) 1000000))⟩,
    ⟨28, true, ((mkRat (218191) 500000))⟩,
    ⟨29, true, ((mkRat (207191) 500000))⟩,
    ⟨46, true, ((mkRat (352509) 1000000))⟩,
    ⟨69, true, ((mkRat (287461) 1000000))⟩,
    ⟨347, true, ((mkRat (69969) 200000))⟩,
    ⟨457, true, ((mkRat (161439) 500000))⟩,
    ⟨359, true, ((mkRat (235511) 1000000))⟩,
    ⟨467, true, ((mkRat (79019) 200000))⟩,
    ⟨35, false, ((mkRat (128139) 250000))⟩,
    ⟨235, false, ((mkRat (48693) 100000))⟩,
    ⟨36, false, ((mkRat (59801) 200000))⟩]
theorem bittt_node_rmpppmmppStage0Records_eq : bittt_node_rmpppmmppStage0Records = bittt_node_rmpppmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmppStage0Area0_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area1_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area2_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area3_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area4_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area5_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area6_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area7_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area8_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area9_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area10_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area11_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area12_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area13_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area14_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area15_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area16_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area17_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area18_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area19_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area20_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area21_checked :
    bittt_node_rmpppmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records (252,7) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Area_checked :
    bittt_node_rmpppmmppStage0.area.check .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 7)] bittt_node_rmpppmmppStage0Records_eq (by decide +kernel) bittt_node_rmpppmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmppStage0Area0_checked, bittt_node_rmpppmmppStage0Area1_checked, bittt_node_rmpppmmppStage0Area2_checked, bittt_node_rmpppmmppStage0Area3_checked, bittt_node_rmpppmmppStage0Area4_checked, bittt_node_rmpppmmppStage0Area5_checked, bittt_node_rmpppmmppStage0Area6_checked, bittt_node_rmpppmmppStage0Area7_checked, bittt_node_rmpppmmppStage0Area8_checked, bittt_node_rmpppmmppStage0Area9_checked, bittt_node_rmpppmmppStage0Area10_checked, bittt_node_rmpppmmppStage0Area11_checked, bittt_node_rmpppmmppStage0Area12_checked, bittt_node_rmpppmmppStage0Area13_checked, bittt_node_rmpppmmppStage0Area14_checked, bittt_node_rmpppmmppStage0Area15_checked, bittt_node_rmpppmmppStage0Area16_checked, bittt_node_rmpppmmppStage0Area17_checked, bittt_node_rmpppmmppStage0Area18_checked, bittt_node_rmpppmmppStage0Area19_checked, bittt_node_rmpppmmppStage0Area20_checked, bittt_node_rmpppmmppStage0Area21_checked]

theorem bittt_node_rmpppmmppStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmppStage0.coordinate.factors (16,7)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Factors_checked : bittt_node_rmpppmmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmppStage0Factors0_checked, bittt_node_rmpppmmppStage0Factors1_checked, bittt_node_rmpppmmppStage0Factors2_checked]

def bittt_node_rmpppmmppStage0CutData1 : List Cut := (bittt_node_rmpppmmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmppStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (440767) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (91407) 125000), 1), ((mkRat (119679) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0CutData1 = some bittt_node_rmpppmmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmppStage0CutData2 : List Cut := (bittt_node_rmpppmmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmppStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (440767) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (151331) 1000000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (755669) 1000000)), ((mkRat (337331) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (91407) 125000), 1), ((mkRat (119679) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (792381) 1000000)), ((mkRat (201577) 500000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage0CutBox1 bittt_node_rmpppmmppStage0CutData2 = some bittt_node_rmpppmmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmppStage0CutData3 : List Cut := (bittt_node_rmpppmmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmppStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (469739) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (151331) 1000000), (mkRat (308421) 500000)), ((mkRat (293073) 1000000), (mkRat (755669) 1000000)), ((mkRat (337331) 1000000), (mkRat (907) 1000)), ((mkRat (124371) 1000000), (mkRat (664001) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (119679) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (792381) 1000000)), ((mkRat (207191) 500000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage0CutBox2 bittt_node_rmpppmmppStage0CutData3 = some bittt_node_rmpppmmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmppStage0CutData4 : List Cut := (bittt_node_rmpppmmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmppStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (469739) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (210407) 1000000), (mkRat (308421) 500000)), ((mkRat (293073) 1000000), (mkRat (693001) 1000000)), ((mkRat (14563) 40000), (mkRat (907) 1000)), ((mkRat (124371) 1000000), (mkRat (664001) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (119679) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (792381) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage0CutBox3 bittt_node_rmpppmmppStage0CutData4 = some bittt_node_rmpppmmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmppStage0CutData5 : List Cut := (bittt_node_rmpppmmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmppStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (469739) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (210407) 1000000), (mkRat (613927) 1000000)), ((mkRat (293073) 1000000), (mkRat (314381) 500000)), ((mkRat (74009) 200000), (mkRat (907) 1000)), ((mkRat (124371) 1000000), (mkRat (21167) 40000)), ((mkRat (18463) 25000), 1), ((mkRat (119679) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (792381) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage0CutBox4 bittt_node_rmpppmmppStage0CutData5 = some bittt_node_rmpppmmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmppStage0CutData6 : List Cut := (bittt_node_rmpppmmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmppStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (469739) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (221059) 1000000), (mkRat (613927) 1000000)), ((mkRat (298567) 1000000), (mkRat (313689) 500000)), ((mkRat (74009) 200000), (mkRat (907) 1000)), ((mkRat (63707) 500000), (mkRat (21167) 40000)), ((mkRat (18463) 25000), 1), ((mkRat (119679) 250000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (792381) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage0CutBox5 bittt_node_rmpppmmppStage0CutData6 = some bittt_node_rmpppmmppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmppStage0CutData7 : List Cut := (bittt_node_rmpppmmppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmppStage0CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (469739) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (221059) 1000000), (mkRat (608433) 1000000)), ((mkRat (149779) 500000), (mkRat (313689) 500000)), ((mkRat (185563) 500000), (mkRat (907) 1000)), ((mkRat (63707) 500000), (mkRat (1321) 2500)), ((mkRat (18463) 25000), 1), ((mkRat (119679) 250000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (792381) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage0CutBox6 bittt_node_rmpppmmppStage0CutData7 = some bittt_node_rmpppmmppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmppStage0CutData8 : List Cut := (bittt_node_rmpppmmppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmppStage0CutBox8 : Box := [((mkRat (347) 500), 1), ((mkRat (469739) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (55371) 250000), (mkRat (608433) 1000000)), ((mkRat (149779) 500000), (mkRat (627323) 1000000)), ((mkRat (371161) 1000000), (mkRat (907) 1000)), ((mkRat (63757) 500000), (mkRat (528259) 1000000)), ((mkRat (18463) 25000), 1), ((mkRat (119679) 250000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (792381) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage0CutBox7 bittt_node_rmpppmmppStage0CutData8 = some bittt_node_rmpppmmppStage0CutBox8 := by
  decide +kernel

theorem bittt_node_rmpppmmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0.coordinate.updates = some bittt_node_rmpppmmppStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmppStage0CutData1 ++ (bittt_node_rmpppmmppStage0CutData2 ++ (bittt_node_rmpppmmppStage0CutData3 ++ (bittt_node_rmpppmmppStage0CutData4 ++ (bittt_node_rmpppmmppStage0CutData5 ++ (bittt_node_rmpppmmppStage0CutData6 ++ (bittt_node_rmpppmmppStage0CutData7 ++ (bittt_node_rmpppmmppStage0CutData8)))))))
  have hUpdates : chunks = bittt_node_rmpppmmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmppStage0CutBox8 = bittt_node_rmpppmmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage0Input updates = some bittt_node_rmpppmmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmppStage0Cut7_checked (bittt_node_rmpppmmppStage0Cut8_checked)))))))))

theorem bittt_node_rmpppmmppStage0Coordinate_checked :
    bittt_node_rmpppmmppStage0.coordinate.check .bittt bittt_node_rmpppmmppStage0Input bittt_node_rmpppmmppStage0Facts5 bittt_node_rmpppmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmppStage0Factors_checked bittt_node_rmpppmmppStage0Cuts_checked

theorem bittt_node_rmpppmmppStage0_checked : bittt_node_rmpppmmppStage0.check .bittt bittt_node_rmpppmmppStage0Input (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmppStage0Signs_checked bittt_node_rmpppmmppStage0Area_checked (bittt_node_rmpppmmppStage0Records_eq ▸ bittt_node_rmpppmmppStage0Coordinate_checked)

def bittt_node_rmpppmmppStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (469739) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (55371) 250000), (mkRat (608433) 1000000)), ((mkRat (149779) 500000), (mkRat (627323) 1000000)), ((mkRat (371161) 1000000), (mkRat (907) 1000)), ((mkRat (63757) 500000), (mkRat (528259) 1000000)), ((mkRat (18463) 25000), 1), ((mkRat (119679) 250000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (792381) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmppStage1Facts0 : List SFact := (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmpppmmppStage1SignData1 : List SignStep := (bittt_node_rmpppmmppStage1.signs.drop 0).take 8
def bittt_node_rmpppmmppStage1Facts1 : List SFact := bittt_node_rmpppmmppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppStage1Facts0
theorem bittt_node_rmpppmmppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts0 bittt_node_rmpppmmppStage1SignData1 = some bittt_node_rmpppmmppStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmppStage1SignData2 : List SignStep := (bittt_node_rmpppmmppStage1.signs.drop 8).take 8
def bittt_node_rmpppmmppStage1Facts2 : List SFact := bittt_node_rmpppmmppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppStage1Facts1
theorem bittt_node_rmpppmmppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts1 bittt_node_rmpppmmppStage1SignData2 = some bittt_node_rmpppmmppStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmppStage1SignData3 : List SignStep := (bittt_node_rmpppmmppStage1.signs.drop 16).take 8
def bittt_node_rmpppmmppStage1Facts3 : List SFact := bittt_node_rmpppmmppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppStage1Facts2
theorem bittt_node_rmpppmmppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts2 bittt_node_rmpppmmppStage1SignData3 = some bittt_node_rmpppmmppStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmppStage1SignData4 : List SignStep := (bittt_node_rmpppmmppStage1.signs.drop 24).take 8
def bittt_node_rmpppmmppStage1Facts4 : List SFact := bittt_node_rmpppmmppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppStage1Facts3
theorem bittt_node_rmpppmmppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts3 bittt_node_rmpppmmppStage1SignData4 = some bittt_node_rmpppmmppStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmppStage1SignData5 : List SignStep := (bittt_node_rmpppmmppStage1.signs.drop 32).take 8
def bittt_node_rmpppmmppStage1Facts5 : List SFact := bittt_node_rmpppmmppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppStage1Facts4
theorem bittt_node_rmpppmmppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts4 bittt_node_rmpppmmppStage1SignData5 = some bittt_node_rmpppmmppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts0 bittt_node_rmpppmmppStage1.signs = some bittt_node_rmpppmmppStage1Facts5 := by
  let chunks := bittt_node_rmpppmmppStage1SignData1 ++ (bittt_node_rmpppmmppStage1SignData2 ++ (bittt_node_rmpppmmppStage1SignData3 ++ (bittt_node_rmpppmmppStage1SignData4 ++ (bittt_node_rmpppmmppStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts0 steps = some bittt_node_rmpppmmppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmppStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmppStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmppStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmppStage1Signs4_checked (bittt_node_rmpppmmppStage1Signs5_checked)))))

theorem bittt_node_rmpppmmppStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Seeds6_checked :
    (listSlice bittt_node_rmpppmmppStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Seeds7_checked :
    (listSlice bittt_node_rmpppmmppStage1.area.seeds (56,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Seeds_checked : bittt_node_rmpppmmppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmppStage1Seeds0_checked, bittt_node_rmpppmmppStage1Seeds1_checked, bittt_node_rmpppmmppStage1Seeds2_checked, bittt_node_rmpppmmppStage1Seeds3_checked, bittt_node_rmpppmmppStage1Seeds4_checked, bittt_node_rmpppmmppStage1Seeds5_checked, bittt_node_rmpppmmppStage1Seeds6_checked, bittt_node_rmpppmmppStage1Seeds7_checked]

def bittt_node_rmpppmmppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (19213737) 125000000))⟩,
    ⟨17, true, ((mkRat (6406661) 12500000))⟩,
    ⟨18, true, ((mkRat (74416579) 250000000))⟩,
    ⟨19, true, ((mkRat (54371777) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (469739) 1000000))⟩,
    ⟨25, true, ((mkRat (70357037681) 500000000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨28, false, (1)⟩,
    ⟨29, false, ((mkRat (882153) 1000000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (151681247) 250000000))⟩,
    ⟨37, false, ((mkRat (20336941) 25000000))⟩,
    ⟨38, false, ((mkRat (480055499) 500000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (238869853) 250000000))⟩,
    ⟨123, false, ((mkRat (163099895761) 226750000000))⟩,
    ⟨138, false, ((mkRat (418087277) 500000000))⟩,
    ⟨234, false, ((mkRat (154613738761) 226750000000))⟩,
    ⟨235, false, ((mkRat (392321025601821) 907000000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨12, true, ((mkRat (387423) 1000000))⟩,
    ⟨49, false, ((mkRat (14587) 25000))⟩,
    ⟨15, true, ((mkRat (76861) 500000))⟩,
    ⟨25, true, ((mkRat (5637) 40000))⟩,
    ⟨45, true, ((mkRat (30447) 250000))⟩,
    ⟨135, true, ((mkRat (10743) 100000))⟩,
    ⟨134, true, ((mkRat (102577) 1000000))⟩,
    ⟨345, true, ((mkRat (118651) 1000000))⟩,
    ⟨139, true, ((mkRat (68457) 500000))⟩,
    ⟨136, true, ((mkRat (30711) 250000))⟩,
    ⟨359, true, ((mkRat (22551) 200000))⟩,
    ⟨37, true, ((mkRat (30471) 200000))⟩,
    ⟨346, true, ((mkRat (73323) 500000))⟩,
    ⟨369, true, ((mkRat (6183) 50000))⟩,
    ⟨134, true, ((mkRat (148399) 1000000))⟩,
    ⟨139, true, ((mkRat (454) 3125))⟩,
    ⟨379, true, ((mkRat (31017) 200000))⟩,
    ⟨135, true, ((mkRat (173537) 1000000))⟩,
    ⟨56, true, ((mkRat (24547) 250000))⟩,
    ⟨49, true, ((mkRat (203503) 1000000))⟩,
    ⟨245, true, ((mkRat (124799) 1000000))⟩,
    ⟨257, true, ((mkRat (63539) 250000))⟩,
    ⟨259, true, ((mkRat (157859) 1000000))⟩,
    ⟨16, false, ((mkRat (196039) 250000))⟩,
    ⟨35, true, ((mkRat (71047) 250000))⟩,
    ⟨347, true, ((mkRat (68217) 200000))⟩,
    ⟨345, true, ((mkRat (114433) 500000))⟩,
    ⟨359, true, ((mkRat (24251) 125000))⟩,
    ⟨35, false, ((mkRat (600633) 1000000))⟩,
    ⟨25, true, ((mkRat (146083) 1000000))⟩,
    ⟨358, true, ((mkRat (120099) 500000))⟩,
    ⟨136, true, ((mkRat (67163) 500000))⟩,
    ⟨15, true, ((mkRat (155331) 1000000))⟩,
    ⟨29, false, ((mkRat (877569) 1000000))⟩,
    ⟨19, true, ((mkRat (112799) 500000))⟩,
    ⟨39, false, ((mkRat (419717) 500000))⟩,
    ⟨259, true, ((mkRat (161641) 1000000))⟩,
    ⟨12, true, ((mkRat (197207) 500000))⟩,
    ⟨359, false, ((mkRat (231123) 500000))⟩,
    ⟨35, false, ((mkRat (276213) 500000))⟩,
    ⟨123, true, ((mkRat (160163) 500000))⟩,
    ⟨139, true, ((mkRat (5281) 31250))⟩,
    ⟨136, true, ((mkRat (2282) 15625))⟩,
    ⟨346, true, ((mkRat (89807) 500000))⟩,
    ⟨368, true, ((mkRat (15727) 100000))⟩,
    ⟨369, true, ((mkRat (74747) 500000))⟩,
    ⟨25, true, ((mkRat (155509) 1000000))⟩,
    ⟨135, true, ((mkRat (35843) 200000))⟩,
    ⟨56, true, ((mkRat (99763) 1000000))⟩,
    ⟨245, true, ((mkRat (126963) 1000000))⟩,
    ⟨579, true, ((mkRat (26283) 250000))⟩,
    ⟨456, true, ((mkRat (101393) 1000000))⟩,
    ⟨16, false, ((mkRat (95119) 125000))⟩,
    ⟨46, false, ((mkRat (718737) 1000000))⟩,
    ⟨37, true, ((mkRat (111831) 500000))⟩,
    ⟨35, true, ((mkRat (285763) 1000000))⟩,
    ⟨79, true, ((mkRat (72783) 250000))⟩,
    ⟨138, true, ((mkRat (22187) 62500))⟩,
    ⟨345, true, ((mkRat (239057) 1000000))⟩,
    ⟨358, true, ((mkRat (62197) 250000))⟩,
    ⟨359, true, ((mkRat (218597) 1000000))⟩,
    ⟨136, true, ((mkRat (36751) 250000))⟩,
    ⟨368, true, ((mkRat (39679) 250000))⟩,
    ⟨15, true, ((mkRat (155819) 1000000))⟩,
    ⟨35, false, ((mkRat (527837) 1000000))⟩,
    ⟨45, true, ((mkRat (40531) 250000))⟩,
    ⟨345, false, ((mkRat (256191) 500000))⟩,
    ⟨358, true, ((mkRat (62731) 250000))⟩,
    ⟨49, false, ((mkRat (142837) 250000))⟩,
    ⟨12, true, ((mkRat (50541) 125000))⟩,
    ⟨123, true, ((mkRat (83251) 250000))⟩,
    ⟨136, true, ((mkRat (38463) 250000))⟩,
    ⟨346, true, ((mkRat (189777) 1000000))⟩,
    ⟨368, true, ((mkRat (83243) 500000))⟩,
    ⟨369, true, ((mkRat (160791) 1000000))⟩,
    ⟨134, true, ((mkRat (3031) 20000))⟩,
    ⟨25, true, ((mkRat (9943) 62500))⟩,
    ⟨379, true, ((mkRat (5011) 31250))⟩,
    ⟨135, true, ((mkRat (180559) 1000000))⟩,
    ⟨56, true, ((mkRat (1582) 15625))⟩,
    ⟨245, true, ((mkRat (31999) 250000))⟩,
    ⟨257, true, ((mkRat (17433) 62500))⟩,
    ⟨579, true, ((mkRat (55463) 500000))⟩,
    ⟨456, true, ((mkRat (25483) 250000))⟩,
    ⟨16, false, ((mkRat (188287) 250000))⟩,
    ⟨46, false, ((mkRat (354287) 500000))⟩,
    ⟨35, true, ((mkRat (17953) 62500))⟩,
    ⟨359, false, ((mkRat (229593) 500000))⟩,
    ⟨79, true, ((mkRat (148463) 500000))⟩,
    ⟨347, true, ((mkRat (21647) 62500))⟩,
    ⟨15, false, ((mkRat (532193) 1000000))⟩,
    ⟨345, true, ((mkRat (244229) 1000000))⟩,
    ⟨358, true, ((mkRat (51393) 200000))⟩,
    ⟨359, true, ((mkRat (45547) 200000))⟩,
    ⟨16, false, ((mkRat (370693) 500000))⟩,
    ⟨136, true, ((mkRat (154089) 1000000))⟩,
    ⟨368, true, ((mkRat (167551) 1000000))⟩,
    ⟨15, true, ((mkRat (156279) 1000000))⟩,
    ⟨35, false, ((mkRat (518699) 1000000))⟩,
    ⟨45, true, ((mkRat (40621) 250000))⟩,
    ⟨358, true, ((mkRat (32401) 125000))⟩,
    ⟨49, false, ((mkRat (282777) 500000))⟩,
    ⟨259, true, ((mkRat (83613) 500000))⟩,
    ⟨12, true, ((mkRat (408367) 1000000))⟩,
    ⟨123, true, ((mkRat (340089) 1000000))⟩,
    ⟨139, true, ((mkRat (85599) 500000))⟩,
    ⟨346, true, ((mkRat (3032) 15625))⟩,
    ⟨368, true, ((mkRat (34181) 200000))⟩,
    ⟨369, true, ((mkRat (82631) 500000))⟩,
    ⟨134, true, ((mkRat (153103) 1000000))⟩,
    ⟨25, true, ((mkRat (40279) 250000))⟩,
    ⟨379, true, ((mkRat (40737) 250000))⟩,
    ⟨135, true, ((mkRat (18131) 100000))⟩,
    ⟨56, true, ((mkRat (50981) 500000))⟩,
    ⟨245, true, ((mkRat (128553) 1000000))⟩,
    ⟨257, true, ((mkRat (8769) 31250))⟩,
    ⟨579, true, ((mkRat (57183) 500000))⟩,
    ⟨456, true, ((mkRat (102199) 1000000))⟩,
    ⟨46, false, ((mkRat (704303) 1000000))⟩,
    ⟨37, true, ((mkRat (228929) 1000000))⟩,
    ⟨35, true, ((mkRat (143981) 500000))⟩,
    ⟨359, false, ((mkRat (57309) 125000))⟩,
    ⟨79, true, ((mkRat (150183) 500000))⟩,
    ⟨138, true, ((mkRat (178599) 500000))⟩,
    ⟨347, true, ((mkRat (87237) 250000))⟩,
    ⟨15, false, ((mkRat (66341) 125000))⟩,
    ⟨345, true, ((mkRat (49531) 200000))⟩,
    ⟨358, true, ((mkRat (262143) 1000000))⟩,
    ⟨359, true, ((mkRat (232403) 1000000))⟩,
    ⟨16, false, ((mkRat (92071) 125000))⟩,
    ⟨136, true, ((mkRat (78469) 500000))⟩,
    ⟨368, true, ((mkRat (171431) 1000000))⟩,
    ⟨15, true, ((mkRat (156501) 1000000))⟩,
    ⟨35, false, ((mkRat (514031) 1000000))⟩,
    ⟨45, true, ((mkRat (162657) 1000000))⟩,
    ⟨358, true, ((mkRat (262831) 1000000))⟩,
    ⟨49, false, ((mkRat (281057) 500000))⟩,
    ⟨259, true, ((mkRat (167857) 1000000))⟩,
    ⟨12, true, ((mkRat (410617) 1000000))⟩,
    ⟨123, true, ((mkRat (171469) 500000))⟩,
    ⟨139, true, ((mkRat (34457) 200000))⟩,
    ⟨346, true, ((mkRat (19643) 100000))⟩,
    ⟨368, true, ((mkRat (21639) 125000))⟩,
    ⟨369, true, ((mkRat (167607) 1000000))⟩,
    ⟨134, true, ((mkRat (3851) 25000))⟩,
    ⟨25, true, ((mkRat (162023) 1000000))⟩,
    ⟨379, true, ((mkRat (82257) 500000))⟩,
    ⟨135, true, ((mkRat (45403) 250000))⟩,
    ⟨56, true, ((mkRat (20469) 200000))⟩,
    ⟨245, true, ((mkRat (32211) 250000))⟩,
    ⟨257, true, ((mkRat (282099) 1000000))⟩,
    ⟨579, true, ((mkRat (23299) 200000))⟩,
    ⟨456, true, ((mkRat (102353) 1000000))⟩,
    ⟨46, false, ((mkRat (701921) 1000000))⟩,
    ⟨37, true, ((mkRat (9261) 40000))⟩,
    ⟨35, true, ((mkRat (57669) 200000))⟩,
    ⟨359, false, ((mkRat (458089) 1000000))⟩,
    ⟨79, true, ((mkRat (60499) 200000))⟩,
    ⟨138, true, ((mkRat (71657) 200000))⟩,
    ⟨347, true, ((mkRat (175257) 500000))⟩,
    ⟨15, false, ((mkRat (530043) 1000000))⟩,
    ⟨345, true, ((mkRat (249411) 1000000))⟩,
    ⟨358, true, ((mkRat (264609) 1000000))⟩,
    ⟨359, true, ((mkRat (1467) 6250))⟩,
    ⟨16, false, ((mkRat (183513) 250000))⟩,
    ⟨136, true, ((mkRat (79209) 500000))⟩,
    ⟨368, true, ((mkRat (86717) 500000))⟩,
    ⟨15, true, ((mkRat (7831) 50000))⟩,
    ⟨35, false, ((mkRat (255857) 500000))⟩,
    ⟨45, true, ((mkRat (651) 4000))⟩,
    ⟨358, true, ((mkRat (132367) 500000))⟩,
    ⟨49, false, ((mkRat (111997) 200000))⟩,
    ⟨259, true, ((mkRat (84133) 500000))⟩,
    ⟨12, true, ((mkRat (411643) 1000000))⟩,
    ⟨123, true, ((mkRat (172209) 500000))⟩,
    ⟨139, true, ((mkRat (172941) 1000000))⟩,
    ⟨346, true, ((mkRat (98819) 500000))⟩,
    ⟨368, true, ((mkRat (87121) 500000))⟩,
    ⟨369, true, ((mkRat (168787) 1000000))⟩,
    ⟨134, true, ((mkRat (77313) 500000))⟩,
    ⟨25, true, ((mkRat (162557) 1000000))⟩,
    ⟨379, true, ((mkRat (165493) 1000000))⟩,
    ⟨135, true, ((mkRat (22721) 125000))⟩,
    ⟨56, true, ((mkRat (1602) 15625))⟩,
    ⟨245, true, ((mkRat (129021) 1000000))⟩,
    ⟨257, true, ((mkRat (282923) 1000000))⟩,
    ⟨579, true, ((mkRat (11771) 100000))⟩,
    ⟨37, true, ((mkRat (233091) 1000000))⟩,
    ⟨35, true, ((mkRat (18033) 62500))⟩,
    ⟨359, false, ((mkRat (228953) 500000))⟩,
    ⟨79, true, ((mkRat (30371) 100000))⟩,
    ⟨138, true, ((mkRat (358941) 1000000))⟩,
    ⟨347, true, ((mkRat (351493) 1000000))⟩,
    ⟨15, false, ((mkRat (66213) 125000))⟩,
    ⟨345, true, ((mkRat (250389) 1000000))⟩,
    ⟨358, true, ((mkRat (265889) 1000000))⟩,
    ⟨359, true, ((mkRat (58977) 250000))⟩,
    ⟨16, false, ((mkRat (366393) 500000))⟩,
    ⟨136, true, ((mkRat (159163) 1000000))⟩,
    ⟨15, true, ((mkRat (39169) 250000))⟩,
    ⟨35, false, ((mkRat (255263) 500000))⟩,
    ⟨49, false, ((mkRat (55877) 100000))⟩,
    ⟨259, true, ((mkRat (21063) 125000))⟩,
    ⟨12, true, ((mkRat (412233) 1000000))⟩,
    ⟨123, true, ((mkRat (345163) 1000000))⟩,
    ⟨139, true, ((mkRat (173351) 1000000))⟩,
    ⟨346, true, ((mkRat (49569) 250000))⟩,
    ⟨368, true, ((mkRat (87429) 500000))⟩,
    ⟨369, true, ((mkRat (42349) 250000))⟩,
    ⟨134, true, ((mkRat (77481) 500000))⟩,
    ⟨25, true, ((mkRat (162839) 1000000))⟩,
    ⟨379, true, ((mkRat (33211) 200000))⟩,
    ⟨135, true, ((mkRat (181847) 1000000))⟩,
    ⟨56, true, ((mkRat (25657) 250000))⟩,
    ⟨245, true, ((mkRat (807) 6250))⟩,
    ⟨257, true, ((mkRat (28341) 100000))⟩,
    ⟨579, true, ((mkRat (118407) 1000000))⟩,
    ⟨37, true, ((mkRat (23407) 100000))⟩,
    ⟨35, true, ((mkRat (72157) 250000))⟩,
    ⟨359, false, ((mkRat (228903) 500000))⟩,
    ⟨79, true, ((mkRat (304407) 1000000))⟩,
    ⟨138, true, ((mkRat (359351) 1000000))⟩,
    ⟨347, true, ((mkRat (70411) 200000))⟩,
    ⟨15, false, ((mkRat (21181) 40000))⟩,
    ⟨345, true, ((mkRat (62729) 250000))⟩,
    ⟨358, true, ((mkRat (133291) 500000))⟩,
    ⟨359, true, ((mkRat (14783) 62500))⟩,
    ⟨16, false, ((mkRat (732131) 1000000))⟩,
    ⟨136, true, ((mkRat (39887) 250000))⟩,
    ⟨15, true, ((mkRat (156707) 1000000))⟩,
    ⟨35, false, ((mkRat (254953) 500000))⟩,
    ⟨49, false, ((mkRat (558073) 1000000))⟩,
    ⟨259, true, ((mkRat (527) 3125))⟩,
    ⟨12, true, ((mkRat (206273) 500000))⟩,
    ⟨123, true, ((mkRat (86387) 250000))⟩,
    ⟨139, true, ((mkRat (86793) 500000))⟩,
    ⟨346, true, ((mkRat (99307) 500000))⟩,
    ⟨368, true, ((mkRat (175197) 1000000))⟩,
    ⟨369, true, ((mkRat (33943) 200000))⟩,
    ⟨134, true, ((mkRat (31031) 200000))⟩,
    ⟨25, true, ((mkRat (162997) 1000000))⟩,
    ⟨379, true, ((mkRat (166379) 1000000))⟩,
    ⟨135, true, ((mkRat (2842) 15625))⟩,
    ⟨56, true, ((mkRat (102681) 1000000))⟩,
    ⟨245, true, ((mkRat (16147) 125000))⟩,
    ⟨257, true, ((mkRat (283699) 1000000))⟩,
    ⟨579, true, ((mkRat (59399) 500000))⟩,
    ⟨37, true, ((mkRat (29329) 125000))⟩,
    ⟨35, true, ((mkRat (288681) 1000000))⟩,
    ⟨359, false, ((mkRat (457753) 1000000))⟩,
    ⟨79, true, ((mkRat (152399) 500000))⟩,
    ⟨138, true, ((mkRat (179793) 500000))⟩,
    ⟨347, true, ((mkRat (352379) 1000000))⟩,
    ⟨15, false, ((mkRat (529431) 1000000))⟩,
    ⟨345, true, ((mkRat (251203) 1000000))⟩,
    ⟨358, true, ((mkRat (266959) 1000000))⟩,
    ⟨359, true, ((mkRat (47371) 200000))⟩,
    ⟨16, false, ((mkRat (182947) 250000))⟩,
    ⟨136, true, ((mkRat (639) 4000))⟩,
    ⟨15, true, ((mkRat (39181) 250000))⟩,
    ⟨35, false, ((mkRat (509579) 1000000))⟩,
    ⟨49, false, ((mkRat (278841) 500000))⟩,
    ⟨259, true, ((mkRat (168719) 1000000))⟩,
    ⟨12, true, ((mkRat (412721) 1000000))⟩,
    ⟨123, true, ((mkRat (1383) 4000))⟩,
    ⟨139, true, ((mkRat (86861) 500000))⟩,
    ⟨346, true, ((mkRat (198793) 1000000))⟩,
    ⟨368, true, ((mkRat (87689) 500000))⟩,
    ⟨369, true, ((mkRat (42471) 250000))⟩,
    ⟨134, true, ((mkRat (2426) 15625))⟩,
    ⟨25, true, ((mkRat (32617) 200000))⟩,
    ⟨379, true, ((mkRat (166561) 1000000))⟩,
    ⟨135, true, ((mkRat (18191) 100000))⟩,
    ⟨56, true, ((mkRat (10271) 100000))⟩,
    ⟨245, true, ((mkRat (129207) 1000000))⟩,
    ⟨257, true, ((mkRat (35483) 125000))⟩,
    ⟨579, true, ((mkRat (23803) 200000))⟩,
    ⟨35, true, ((mkRat (28871) 100000))⟩,
    ⟨359, false, ((mkRat (114431) 250000))⟩,
    ⟨79, true, ((mkRat (61003) 200000))⟩,
    ⟨138, true, ((mkRat (179861) 500000))⟩,
    ⟨347, true, ((mkRat (352561) 1000000))⟩,
    ⟨15, false, ((mkRat (26469) 50000))⟩,
    ⟨459, true, ((mkRat (113101) 1000000))⟩,
    ⟨345, true, ((mkRat (251359) 1000000))⟩,
    ⟨358, true, ((mkRat (267161) 1000000))⟩,
    ⟨359, true, ((mkRat (23703) 100000))⟩,
    ⟨16, false, ((mkRat (731607) 1000000))⟩,
    ⟨15, true, ((mkRat (156733) 1000000))⟩,
    ⟨35, false, ((mkRat (127351) 250000))⟩,
    ⟨49, false, ((mkRat (111493) 200000))⟩,
    ⟨259, true, ((mkRat (42191) 250000))⟩,
    ⟨12, true, ((mkRat (206409) 500000))⟩,
    ⟨139, true, ((mkRat (86899) 500000))⟩,
    ⟨369, true, ((mkRat (84987) 500000))⟩,
    ⟨25, true, ((mkRat (32627) 200000))⟩,
    ⟨379, true, ((mkRat (83331) 500000))⟩,
    ⟨56, true, ((mkRat (102727) 1000000))⟩,
    ⟨579, true, ((mkRat (23827) 200000))⟩,
    ⟨29, true, ((mkRat (424899) 1000000))⟩,
    ⟨35, true, ((mkRat (288727) 1000000))⟩,
    ⟨347, true, ((mkRat (176331) 500000))⟩,
    ⟨457, true, ((mkRat (81309) 250000))⟩,
    ⟨359, true, ((mkRat (237123) 1000000))⟩,
    ⟨467, true, ((mkRat (39809) 100000))⟩,
    ⟨45, true, ((mkRat (162843) 1000000))⟩,
    ⟨46, true, ((mkRat (374001) 1000000))⟩]
theorem bittt_node_rmpppmmppStage1Records_eq : bittt_node_rmpppmmppStage1Records = bittt_node_rmpppmmppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmppStage1Area0_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area1_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area2_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area3_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area4_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area5_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area6_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area7_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area8_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area9_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area10_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area11_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area12_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area13_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area14_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area15_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area16_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area17_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area18_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area19_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area20_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area21_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area22_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area23_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area24_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area25_checked :
    bittt_node_rmpppmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records (300,7) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Area_checked :
    bittt_node_rmpppmmppStage1.area.check .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 7)] bittt_node_rmpppmmppStage1Records_eq (by decide +kernel) bittt_node_rmpppmmppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmppStage1Area0_checked, bittt_node_rmpppmmppStage1Area1_checked, bittt_node_rmpppmmppStage1Area2_checked, bittt_node_rmpppmmppStage1Area3_checked, bittt_node_rmpppmmppStage1Area4_checked, bittt_node_rmpppmmppStage1Area5_checked, bittt_node_rmpppmmppStage1Area6_checked, bittt_node_rmpppmmppStage1Area7_checked, bittt_node_rmpppmmppStage1Area8_checked, bittt_node_rmpppmmppStage1Area9_checked, bittt_node_rmpppmmppStage1Area10_checked, bittt_node_rmpppmmppStage1Area11_checked, bittt_node_rmpppmmppStage1Area12_checked, bittt_node_rmpppmmppStage1Area13_checked, bittt_node_rmpppmmppStage1Area14_checked, bittt_node_rmpppmmppStage1Area15_checked, bittt_node_rmpppmmppStage1Area16_checked, bittt_node_rmpppmmppStage1Area17_checked, bittt_node_rmpppmmppStage1Area18_checked, bittt_node_rmpppmmppStage1Area19_checked, bittt_node_rmpppmmppStage1Area20_checked, bittt_node_rmpppmmppStage1Area21_checked, bittt_node_rmpppmmppStage1Area22_checked, bittt_node_rmpppmmppStage1Area23_checked, bittt_node_rmpppmmppStage1Area24_checked, bittt_node_rmpppmmppStage1Area25_checked]

theorem bittt_node_rmpppmmppStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmppStage1.coordinate.factors (8,3)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Factors_checked : bittt_node_rmpppmmppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmppStage1Factors0_checked, bittt_node_rmpppmmppStage1Factors1_checked]

def bittt_node_rmpppmmppStage1CutData1 : List Cut := (bittt_node_rmpppmmppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmppStage1CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (481661) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (55371) 250000), (mkRat (303721) 500000)), ((mkRat (12373) 40000), (mkRat (627323) 1000000)), ((mkRat (371161) 1000000), (mkRat (907) 1000)), ((mkRat (63757) 500000), (mkRat (528259) 1000000)), ((mkRat (18463) 25000), 1), ((mkRat (240911) 500000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (788811) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1CutData1 = some bittt_node_rmpppmmppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmppStage1CutData2 : List Cut := (bittt_node_rmpppmmppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmppStage1CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (481661) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (225673) 1000000), (mkRat (303721) 500000)), ((mkRat (12373) 40000), (mkRat (624179) 1000000)), ((mkRat (385859) 1000000), (mkRat (907) 1000)), ((mkRat (63757) 500000), (mkRat (523043) 1000000)), ((mkRat (738809) 1000000), 1), ((mkRat (240911) 500000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (788811) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage1CutBox1 bittt_node_rmpppmmppStage1CutData2 = some bittt_node_rmpppmmppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmppStage1CutData3 : List Cut := (bittt_node_rmpppmmppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmppStage1CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (481661) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2823) 12500), (mkRat (23907) 40000)), ((mkRat (154857) 500000), (mkRat (624179) 1000000)), ((mkRat (385987) 1000000), (mkRat (907) 1000)), ((mkRat (32221) 250000), (mkRat (523043) 1000000)), ((mkRat (738809) 1000000), 1), ((mkRat (240911) 500000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (788811) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage1CutBox2 bittt_node_rmpppmmppStage1CutData3 = some bittt_node_rmpppmmppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmppStage1CutData4 : List Cut := (bittt_node_rmpppmmppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmppStage1CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (481661) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2823) 12500), (mkRat (298643) 500000)), ((mkRat (30973) 100000), (mkRat (624157) 1000000)), ((mkRat (385987) 1000000), (mkRat (907) 1000)), ((mkRat (2014) 15625), (mkRat (261513) 500000)), ((mkRat (738809) 1000000), 1), ((mkRat (240911) 500000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (788811) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmppStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage1CutBox3 bittt_node_rmpppmmppStage1CutData4 = some bittt_node_rmpppmmppStage1CutBox4 := by
  decide +kernel

theorem bittt_node_rmpppmmppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1.coordinate.updates = some bittt_node_rmpppmmppStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmppStage1CutData1 ++ (bittt_node_rmpppmmppStage1CutData2 ++ (bittt_node_rmpppmmppStage1CutData3 ++ (bittt_node_rmpppmmppStage1CutData4)))
  have hUpdates : chunks = bittt_node_rmpppmmppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmppStage1CutBox4 = bittt_node_rmpppmmppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage1Input updates = some bittt_node_rmpppmmppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmppStage1Cut3_checked (bittt_node_rmpppmmppStage1Cut4_checked)))))

theorem bittt_node_rmpppmmppStage1Coordinate_checked :
    bittt_node_rmpppmmppStage1.coordinate.check .bittt bittt_node_rmpppmmppStage1Input bittt_node_rmpppmmppStage1Facts5 bittt_node_rmpppmmppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmppStage1Factors_checked bittt_node_rmpppmmppStage1Cuts_checked

theorem bittt_node_rmpppmmppStage1_checked : bittt_node_rmpppmmppStage1.check .bittt bittt_node_rmpppmmppStage1Input (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmppStage1Signs_checked bittt_node_rmpppmmppStage1Area_checked (bittt_node_rmpppmmppStage1Records_eq ▸ bittt_node_rmpppmmppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
