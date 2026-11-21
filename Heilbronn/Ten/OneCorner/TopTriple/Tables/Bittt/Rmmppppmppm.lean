module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmppmStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-1024763563) 62500000000)),
    .box (0, 3, 6) true ((mkRat (-620058059) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-66846049693) 125000000000)),
    .box (0, 4, 6) false ((mkRat (-35148751179) 125000000000)),
    .box (0, 4, 9) false ((mkRat (104508181) 12500000000)),
    .box (0, 6, 8) true ((mkRat (12572781723) 250000000000)),
    .box (0, 6, 9) true ((mkRat (1074233659) 50000000000)),
    .box (1, 2, 9) true ((mkRat (-142414173769) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-6411239871) 200000000000)),
    .box (1, 5, 7) true ((mkRat (24475865551) 500000000000)),
    .box (1, 5, 8) true ((mkRat (1298160777) 250000000000)),
    .box (1, 5, 9) true ((mkRat (2204054609) 125000000000)),
    .box (1, 6, 7) true ((mkRat (-39948742691) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-14155403733) 125000000000)),
    .box (1, 6, 9) true ((mkRat (8033869233) 250000000000)),
    .box (2, 7, 9) true ((mkRat (14575240827) 250000000000)),
    .box (3, 4, 5) true ((mkRat (24066163269) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-100084496431) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (10190233731) 200000000000)),
    .box (3, 6, 8) false ((mkRat (84746642703) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-2890557819) 40000000000)),
    .box (4, 6, 7) true ((mkRat (-16147947613) 1000000000000)),
    .box (5, 7, 9) true ((mkRat (82334752929) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (20747419659) 500000000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(1, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .capacity ⟨(3, 5, 8), [6], 9, ((5, 8, 9), true)⟩ false ((mkRat (83638680753) 125000000000)),
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 5, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (52752446283) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (432507) 1000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (13897558957) 15625000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (9988955751) 31250000000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (132873663403) 1000000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (26988004293) 62500000000))),
    (.floor (1, 3, 4) true, ((mkRat (15669638037) 100000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (907669) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247378867191) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (406014699789) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (472745942611) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (417595077253) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (115241493421) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (395268208791) 500000000000))),
    (.cap (0, 6, 7) true .box, ((mkRat (572422593723) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (389041) 500000))),
    (.cap (2, 3, 8) true .box, ((mkRat (27863550349) 50000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (158008544631) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (174602767923) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (69841376451) 100000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (147069558271) 250000000000))),
    (.cap (4, 6, 7) true .box, ((mkRat (63187208113) 100000000000))),
    (.cap (4, 6, 8) true .box, ((mkRat (117835215421) 200000000000)))], #[⟨.relation (.fan (0, 1, 3) 6), [46, 24, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (721669) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [48, 35, 14], ⟨areaIndex (0, 3, 6), false, ((mkRat (44003) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [57, 33, 40], ⟨areaIndex (3, 7, 9), false, ((mkRat (128103) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [8, 1, 11, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (289411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 6⟩), [7, 2, 0, 12, 62], ⟨areaIndex (0, 3, 5), true, ((mkRat (10303) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [66, 65, 0, 13, 48], ⟨areaIndex (0, 1, 5), true, ((mkRat (58101) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 14, 7, 11, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (171103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [8, 12, 7, 13, 53], ⟨areaIndex (0, 3, 5), true, ((mkRat (127861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 13, 69, 16, 48], ⟨areaIndex (0, 5, 9), true, ((mkRat (753) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 7, 8, 9⟩), [8, 17, 10, 15, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (5461) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [22, 7, 24, 6, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (107187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 22, 10, 47], ⟨areaIndex (1, 3, 9), true, ((mkRat (1401) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [72, 69, 34, 6, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (1907) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [31, 74, 72, 8, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (118191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [32, 8, 36, 6, 49], ⟨areaIndex (3, 4, 7), true, ((mkRat (11691) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [36, 10, 37, 8, 49], ⟨areaIndex (3, 7, 9), true, ((mkRat (5461) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [72, 12, 34, 68, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (47489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [36, 71, 8, 45, 64], ⟨areaIndex (0, 7, 8), true, ((mkRat (30147) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [79, 33, 45, 6, 17, 76, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (44357) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [9, 40, 17, 76, 10, 39, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (169497) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 8, 26, 65, 33, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (50123) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [18, 40, 29, 26, 21, 33, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (48037) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 8 9), [81, 14, 17, 75, 10, 44, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (8119) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 45, 76, 17, 8, 41, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (189213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [27, 67, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (151101) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 82, 80], ⟨areaIndex (0, 4, 7), true, ((mkRat (11773) 25000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [70, 12, 43], ⟨areaIndex (0, 6, 9), true, ((mkRat (2241) 8000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 77, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (12901) 40000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 75, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (304191) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 84], ⟨areaIndex (4, 6, 7), true, ((mkRat (4936) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [46, 24, 74, 86, 1, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (353091) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 24, 74, 86, 6, 22], ⟨areaIndex (3, 4, 6), true, ((mkRat (117469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 9, false⟩, [46, 24, 74, 86, 10, 73], ⟨areaIndex (3, 6, 9), true, ((mkRat (50271) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 24, 74, 86, 82, 26, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (104013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, false⟩, [47, 93, 68, 74, 48, 87], ⟨areaIndex (0, 6, 7), false, ((mkRat (51783) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [47, 93, 68, 74, 8, 89], ⟨areaIndex (3, 6, 7), true, ((mkRat (132113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [48, 90, 13, 69, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (414839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [48, 90, 13, 69, 6, 87], ⟨areaIndex (0, 4, 5), true, ((mkRat (11001) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [48, 97, 14, 74, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (400917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [50, 94, 88, 74, 79, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (1999) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [92, 78, 12, 99, 6, 74], ⟨areaIndex (0, 3, 5), true, ((mkRat (3879) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [92, 78, 12, 99, 52, 61], ⟨areaIndex (4, 5, 8), false, ((mkRat (636239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [52, 41, 17, 82, 8, 89, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (11919) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [52, 41, 17, 82, 14, 91, 101], ⟨areaIndex (6, 7, 9), true, ((mkRat (73209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [96, 42, 13, 12, 51, 60], ⟨areaIndex (4, 5, 7), false, ((mkRat (88033) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [56, 78, 34, 93, 3, 4, 5], ⟨areaIndex (0, 2, 6), true, ((mkRat (35739) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [56, 78, 34, 93, 6, 102], ⟨areaIndex (0, 3, 6), true, ((mkRat (79857) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [56, 78, 34, 93, 58, 103], ⟨areaIndex (4, 6, 8), false, ((mkRat (584091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [57, 40, 104, 33, 47, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (834119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [59, 42, 97, 34, 57, 106], ⟨areaIndex (4, 6, 7), false, ((mkRat (592003) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 104, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (5886) 15625))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 95, 105], ⟨areaIndex (4, 6, 7), true, ((mkRat (343431) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [8, 1, 87, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (395507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [102, 114, 0, 13, 48], ⟨areaIndex (0, 1, 5), true, ((mkRat (77527) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 12, 108, 99, 92], ⟨areaIndex (0, 3, 5), true, ((mkRat (156943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 116, 87, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (96441) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 14, 108, 87, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (398221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 13, 116, 80, 48], ⟨areaIndex (0, 5, 9), true, ((mkRat (56887) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 7, 8, 9⟩), [8, 17, 10, 79, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (178903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [22, 108, 24, 6, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (23741) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [121, 116, 34, 6, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (5011) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [112, 122, 121, 8, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (144299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [36, 10, 85, 8, 49], ⟨areaIndex (3, 7, 9), true, ((mkRat (207147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [34, 115, 23, 12, 98], ⟨areaIndex (1, 5, 6), true, ((mkRat (97307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [121, 12, 34, 118, 100], ⟨areaIndex (4, 5, 6), true, ((mkRat (11991) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [34, 14, 123, 12, 100], ⟨areaIndex (5, 6, 7), true, ((mkRat (98191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [36, 120, 8, 45, 64], ⟨areaIndex (0, 7, 8), true, ((mkRat (158427) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [128, 33, 45, 6, 17, 112, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (94847) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 8, 26, 114, 33, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (213173) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 45, 112, 17, 8, 41, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (19773) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [125, 115, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (345361) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [48, 116, 13], ⟨areaIndex (3, 5, 7), false, ((mkRat (562087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [126, 117, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (12681) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 130, 129], ⟨areaIndex (0, 4, 7), true, ((mkRat (495867) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 12, 127], ⟨areaIndex (0, 6, 7), true, ((mkRat (284191) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [119, 12, 43], ⟨areaIndex (0, 6, 9), true, ((mkRat (149887) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 24, 125], ⟨areaIndex (1, 3, 5), true, ((mkRat (283307) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 124, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (393147) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 123, 127], ⟨areaIndex (3, 5, 7), true, ((mkRat (33549) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [46, 24, 122, 132, 1, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (696889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 24, 122, 132, 6, 22], ⟨areaIndex (3, 4, 6), true, ((mkRat (23763) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 9, false⟩, [46, 24, 122, 132, 10, 73], ⟨areaIndex (3, 6, 9), true, ((mkRat (20409) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 24, 122, 132, 130, 26, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (3291) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, false⟩, [47, 142, 134, 122, 48, 135], ⟨areaIndex (0, 6, 7), false, ((mkRat (25129) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [47, 142, 134, 122, 8, 139], ⟨areaIndex (3, 6, 7), true, ((mkRat (147041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [48, 140, 13, 116, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (19177) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [48, 140, 13, 116, 6, 135], ⟨areaIndex (0, 4, 5), true, ((mkRat (197703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [48, 140, 13, 116, 10, 129], ⟨areaIndex (0, 5, 9), true, ((mkRat (7259) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [48, 140, 13, 116, 47, 139], ⟨areaIndex (3, 4, 5), false, ((mkRat (304479) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [48, 146, 136, 122, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (190399) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [110, 143, 137, 122, 128, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (25251) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, false⟩, [141, 126, 12, 148, 4, 107], ⟨areaIndex (0, 2, 5), true, ((mkRat (98273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [141, 126, 12, 148, 6, 122], ⟨areaIndex (0, 3, 5), true, ((mkRat (164187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [141, 126, 12, 148, 52, 109], ⟨areaIndex (4, 5, 8), false, ((mkRat (78309) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [52, 41, 17, 130, 136, 113, 152], ⟨areaIndex (6, 7, 9), true, ((mkRat (151073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [145, 127, 13, 12, 51, 111], ⟨areaIndex (4, 5, 7), false, ((mkRat (345141) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [150, 126, 34, 142, 3, 4, 153], ⟨areaIndex (0, 2, 6), true, ((mkRat (72939) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [150, 126, 34, 142, 6, 154], ⟨areaIndex (0, 3, 6), true, ((mkRat (16787) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [150, 126, 34, 142, 58, 155], ⟨areaIndex (4, 6, 8), false, ((mkRat (144429) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [133, 127, 146, 34, 57, 157], ⟨areaIndex (4, 6, 7), false, ((mkRat (58073) 100000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [149, 12, 43], ⟨areaIndex (0, 6, 9), true, ((mkRat (4721) 15625))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 144, 156], ⟨areaIndex (4, 6, 7), true, ((mkRat (69877) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [8, 1, 135, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (413003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [154, 164, 0, 13, 48], ⟨areaIndex (0, 1, 5), true, ((mkRat (40747) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 12, 159, 148, 141], ⟨areaIndex (0, 3, 5), true, ((mkRat (2079) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 166, 135, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (203429) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 136, 159, 135, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (206897) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 13, 166, 129, 48], ⟨areaIndex (0, 5, 9), true, ((mkRat (23667) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [22, 159, 24, 6, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (120113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 9⟩), [73, 159, 24, 10, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (12937) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [170, 166, 34, 6, 150], ⟨areaIndex (0, 3, 6), true, ((mkRat (168641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [139, 172, 170, 8, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (37811) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [36, 10, 131, 8, 49], ⟨areaIndex (3, 7, 9), true, ((mkRat (106699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [34, 165, 138, 12, 147], ⟨areaIndex (1, 5, 6), true, ((mkRat (13527) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [170, 12, 34, 168, 151], ⟨areaIndex (4, 5, 6), true, ((mkRat (16299) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [34, 136, 173, 12, 151], ⟨areaIndex (5, 6, 7), true, ((mkRat (106343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 9⟩), [34, 162, 171, 12, 151], ⟨areaIndex (5, 6, 9), true, ((mkRat (99067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [36, 129, 8, 45, 64], ⟨areaIndex (0, 7, 8), true, ((mkRat (32077) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [179, 33, 45, 6, 17, 139, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (38429) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 8, 26, 164, 33, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (6727) 31250))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 45, 139, 17, 8, 41, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (49847) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [175, 165, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (91051) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [48, 166, 13], ⟨areaIndex (3, 5, 7), false, ((mkRat (55271) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [176, 167, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (426821) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 181, 180], ⟨areaIndex (0, 4, 7), true, ((mkRat (500409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 12, 177], ⟨areaIndex (0, 6, 7), true, ((mkRat (292343) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [169, 12, 178], ⟨areaIndex (0, 6, 9), true, ((mkRat (155201) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 24, 175], ⟨areaIndex (1, 3, 5), true, ((mkRat (36777) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 174, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (199699) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 173, 177], ⟨areaIndex (3, 5, 7), true, ((mkRat (350587) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [34, 171, 178], ⟨areaIndex (3, 5, 9), true, ((mkRat (295563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [46, 24, 172, 183, 1, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (687003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 24, 172, 183, 6, 22], ⟨areaIndex (3, 4, 6), true, ((mkRat (60123) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 9, false⟩, [46, 24, 172, 183, 10, 73], ⟨areaIndex (3, 6, 9), true, ((mkRat (25911) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 24, 172, 183, 181, 26, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (105527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, false⟩, [47, 194, 185, 172, 48, 186], ⟨areaIndex (0, 6, 7), false, ((mkRat (122419) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [47, 194, 185, 172, 8, 190], ⟨areaIndex (3, 6, 7), true, ((mkRat (152403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [48, 191, 13, 166, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (368443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [48, 191, 13, 166, 6, 186], ⟨areaIndex (0, 4, 5), true, ((mkRat (204359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [48, 191, 13, 166, 10, 180], ⟨areaIndex (0, 5, 9), true, ((mkRat (118837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [48, 191, 13, 166, 47, 190], ⟨areaIndex (3, 4, 5), false, ((mkRat (591711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [48, 198, 187, 172, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (91821) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [110, 192, 201, 166, 1, 22, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (51037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [110, 195, 188, 172, 179, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (25343) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, false⟩, [193, 176, 12, 200, 4, 158], ⟨areaIndex (0, 2, 5), true, ((mkRat (50971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [193, 176, 12, 200, 6, 172], ⟨areaIndex (0, 3, 5), true, ((mkRat (170569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [193, 176, 12, 200, 52, 160], ⟨areaIndex (4, 5, 8), false, ((mkRat (124043) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [52, 41, 17, 181, 187, 163, 205], ⟨areaIndex (6, 7, 9), true, ((mkRat (76507) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [197, 177, 13, 12, 51, 161], ⟨areaIndex (4, 5, 7), false, ((mkRat (170509) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [202, 176, 34, 194, 3, 4, 206], ⟨areaIndex (0, 2, 6), true, ((mkRat (148177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [202, 176, 34, 194, 6, 207], ⟨areaIndex (0, 3, 6), true, ((mkRat (174457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [202, 176, 34, 194, 58, 208], ⟨areaIndex (4, 6, 8), false, ((mkRat (35797) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [184, 177, 198, 34, 57, 210], ⟨areaIndex (4, 6, 7), false, ((mkRat (28819) 50000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [201, 12, 178], ⟨areaIndex (0, 6, 9), true, ((mkRat (38863) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [194, 34, 176], ⟨areaIndex (3, 4, 5), true, ((mkRat (171819) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 196, 209], ⟨areaIndex (4, 6, 7), true, ((mkRat (351541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [8, 1, 186, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (416189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [207, 218, 0, 13, 48], ⟨areaIndex (0, 1, 5), true, ((mkRat (166903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 6⟩), [4, 12, 211, 200, 193], ⟨areaIndex (0, 2, 5), true, ((mkRat (51313) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 12, 212, 200, 193], ⟨areaIndex (0, 3, 5), true, ((mkRat (172299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 221, 186, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (52011) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 13, 221, 180, 48], ⟨areaIndex (0, 5, 9), true, ((mkRat (30063) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [22, 212, 24, 6, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (97) 800))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 9⟩), [73, 212, 24, 10, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (104767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [224, 221, 34, 6, 202], ⟨areaIndex (0, 3, 6), true, ((mkRat (175101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [190, 226, 224, 8, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (31143) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [36, 10, 182, 8, 49], ⟨areaIndex (3, 7, 9), true, ((mkRat (42923) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [34, 219, 189, 12, 199], ⟨areaIndex (1, 5, 6), true, ((mkRat (14549) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [216, 12, 34, 222, 199], ⟨areaIndex (4, 5, 6), true, ((mkRat (34813) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [34, 187, 227, 12, 203], ⟨areaIndex (5, 6, 7), true, ((mkRat (28363) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 9⟩), [34, 215, 225, 12, 203], ⟨areaIndex (5, 6, 9), true, ((mkRat (26313) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [36, 180, 8, 45, 64], ⟨areaIndex (0, 7, 8), true, ((mkRat (16083) 100000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [19, 221, 204, 3, 20, 6, 46], ⟨areaIndex (2, 4, 5), true, ((mkRat (63407) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [233, 33, 45, 6, 17, 190, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (48259) 250000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 8, 26, 218, 33, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (43129) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 45, 190, 17, 8, 41, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (200019) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [24, 226, 46], ⟨areaIndex (0, 1, 6), false, ((mkRat (39973) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [229, 219, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (75259) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [234, 220, 222], ⟨areaIndex (0, 2, 4), true, ((mkRat (109371) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [48, 221, 13], ⟨areaIndex (3, 5, 7), false, ((mkRat (546731) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [230, 222, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (55037) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 236, 235], ⟨areaIndex (0, 4, 7), true, ((mkRat (501681) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 12, 231], ⟨areaIndex (0, 6, 7), true, ((mkRat (74863) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [223, 12, 232], ⟨areaIndex (0, 6, 9), true, ((mkRat (39813) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 24, 229], ⟨areaIndex (1, 3, 5), true, ((mkRat (37799) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 228, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (80123) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 227, 231], ⟨areaIndex (3, 5, 7), true, ((mkRat (362167) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [34, 225, 232], ⟨areaIndex (3, 5, 9), true, ((mkRat (303019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [46, 24, 226, 239, 1, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (679299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 24, 226, 239, 6, 22], ⟨areaIndex (3, 4, 6), true, ((mkRat (121361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 9, false⟩, [46, 24, 226, 239, 10, 73], ⟨areaIndex (3, 6, 9), true, ((mkRat (104891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 24, 226, 239, 236, 26, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (52783) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 2, 3, false⟩, [238, 229, 12, 219, 3, 18, 28], ⟨areaIndex (2, 3, 5), true, ((mkRat (60023) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, false⟩, [47, 251, 242, 226, 48, 243], ⟨areaIndex (0, 6, 7), false, ((mkRat (14999) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [47, 251, 242, 226, 8, 247], ⟨areaIndex (3, 6, 7), true, ((mkRat (19501) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [48, 248, 13, 221, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (356863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [48, 248, 13, 221, 6, 243], ⟨areaIndex (0, 4, 5), true, ((mkRat (104157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [48, 248, 13, 221, 10, 235], ⟨areaIndex (0, 5, 9), true, ((mkRat (120441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [48, 248, 13, 221, 47, 247], ⟨areaIndex (3, 4, 5), false, ((mkRat (581227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [48, 256, 244, 226, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (35657) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 7, true⟩, [48, 256, 244, 226, 48], ⟨areaIndex (3, 6, 7), false, ((mkRat (337477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [110, 249, 259, 221, 1, 22, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (102197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [110, 252, 245, 226, 233, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (101529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, false⟩, [250, 230, 12, 258, 240, 211], ⟨areaIndex (0, 2, 5), true, ((mkRat (52667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [250, 230, 12, 258, 6, 226], ⟨areaIndex (0, 3, 5), true, ((mkRat (87733) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [250, 230, 12, 258, 52, 213], ⟨areaIndex (4, 5, 8), false, ((mkRat (307761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [52, 41, 17, 236, 244, 217, 264], ⟨areaIndex (6, 7, 9), true, ((mkRat (9639) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [255, 231, 13, 12, 51, 214], ⟨areaIndex (4, 5, 7), false, ((mkRat (676341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [260, 230, 34, 251, 3, 240, 265], ⟨areaIndex (0, 2, 6), true, ((mkRat (75347) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [260, 230, 34, 251, 6, 266], ⟨areaIndex (0, 3, 6), true, ((mkRat (89477) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [260, 230, 34, 251, 58, 267], ⟨areaIndex (4, 6, 8), false, ((mkRat (142339) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [241, 231, 256, 34, 57, 269], ⟨areaIndex (4, 6, 7), false, ((mkRat (573313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 3, 7, true⟩, [273, 268, 40, 253, 57, 262], ⟨areaIndex (3, 7, 9), false, ((mkRat (255631) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (561) 1000), (mkRat (38) 125)), ⟨.seed (.cost (0, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 9) true), ((mkRat (315046316433) 1000000000000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 8, 9) true .box), ((mkRat (55171228739) 100000000000))⟩, ⟨.seed (.cost (2, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (260193539257) 500000000000))⟩⟩) ⟨areaIndex (3, 8, 9), areaIndex (2, 3, 8), areaIndex (2, 8, 9), (mkRat (1366561) 1000000)⟩, [237, 55], ⟨areaIndex (2, 8, 9), true, ((mkRat (118453) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [234, 265, 258], ⟨areaIndex (0, 2, 4), true, ((mkRat (220231) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [259, 12, 232], ⟨areaIndex (0, 6, 9), true, ((mkRat (318693) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [251, 34, 230], ⟨areaIndex (3, 4, 5), true, ((mkRat (353613) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 253, 268], ⟨areaIndex (4, 6, 7), true, ((mkRat (35279) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [8, 1, 243, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (417081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [266, 280, 0, 13, 48], ⟨areaIndex (0, 1, 5), true, ((mkRat (84803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 6⟩), [276, 12, 270, 258, 250], ⟨areaIndex (0, 2, 5), true, ((mkRat (106513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 12, 271, 258, 250], ⟨areaIndex (0, 3, 5), true, ((mkRat (22081) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 283, 243, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (211001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 13, 283, 235, 48], ⟨areaIndex (0, 5, 9), true, ((mkRat (4859) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [22, 271, 24, 6, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (61013) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 9⟩), [73, 271, 24, 10, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (52817) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [286, 283, 34, 6, 260], ⟨areaIndex (0, 3, 6), true, ((mkRat (179403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [247, 288, 286, 8, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (19777) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [36, 10, 237, 8, 49], ⟨areaIndex (3, 7, 9), true, ((mkRat (107539) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [34, 281, 246, 12, 257], ⟨areaIndex (1, 5, 6), true, ((mkRat (30751) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [278, 12, 34, 284, 257], ⟨areaIndex (4, 5, 6), true, ((mkRat (7357) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [34, 244, 289, 12, 261], ⟨areaIndex (5, 6, 7), true, ((mkRat (14921) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 9⟩), [34, 277, 287, 12, 261], ⟨areaIndex (5, 6, 9), true, ((mkRat (6917) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [36, 235, 8, 45, 274], ⟨areaIndex (0, 7, 8), true, ((mkRat (80677) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [19, 283, 263, 3, 20, 6, 46], ⟨areaIndex (2, 4, 5), true, ((mkRat (127463) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 7 8 9), [30, 10, 45, 3, 275, 8, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (41089) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [247, 282, 243, 254, 8, 296, 47], ⟨areaIndex (2, 5, 7), true, ((mkRat (96691) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [295, 33, 45, 6, 17, 247, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (48317) 250000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 8, 26, 280, 33, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (215751) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 45, 247, 17, 8, 41, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (100071) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [291, 281, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (38561) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [296, 282, 284], ⟨areaIndex (0, 2, 4), true, ((mkRat (444977) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [48, 283, 13], ⟨areaIndex (3, 5, 7), false, ((mkRat (271191) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [292, 284, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (451141) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 300, 299], ⟨areaIndex (0, 4, 7), true, ((mkRat (502019) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 12, 293], ⟨areaIndex (0, 6, 7), true, ((mkRat (38171) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [285, 12, 294], ⟨areaIndex (0, 6, 9), true, ((mkRat (325147) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 24, 291], ⟨areaIndex (1, 3, 5), true, ((mkRat (77251) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [83, 297, 40], ⟨areaIndex (2, 4, 7), true, ((mkRat (35343) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 290, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (200539) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 289, 293], ⟨areaIndex (3, 5, 7), true, ((mkRat (46323) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [34, 287, 294], ⟨areaIndex (3, 5, 9), true, ((mkRat (154653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [46, 24, 288, 302, 1, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (84271) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 24, 288, 302, 6, 22], ⟨areaIndex (3, 4, 6), true, ((mkRat (15263) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 9, false⟩, [46, 24, 288, 302, 10, 73], ⟨areaIndex (3, 6, 9), true, ((mkRat (105721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 24, 288, 302, 300, 26, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (105577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, false⟩, [47, 315, 305, 288, 48, 306], ⟨areaIndex (0, 6, 7), false, ((mkRat (94717) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [47, 315, 305, 288, 8, 311], ⟨areaIndex (3, 6, 7), true, ((mkRat (31671) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [48, 312, 13, 283, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (174223) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [48, 312, 13, 283, 6, 306], ⟨areaIndex (0, 4, 5), true, ((mkRat (105537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [48, 312, 13, 283, 10, 299], ⟨areaIndex (0, 5, 9), true, ((mkRat (4861) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [48, 312, 13, 283, 47, 311], ⟨areaIndex (3, 4, 5), false, ((mkRat (573681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [48, 319, 307, 288, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (348307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 7, true⟩, [48, 319, 307, 288, 48], ⟨areaIndex (3, 6, 7), false, ((mkRat (327259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [110, 313, 322, 283, 1, 22, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (2557) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [110, 316, 308, 288, 295, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (101663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, false⟩, [314, 292, 12, 321, 303, 270], ⟨areaIndex (0, 2, 5), true, ((mkRat (27141) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [314, 292, 12, 321, 6, 288], ⟨areaIndex (0, 3, 5), true, ((mkRat (35773) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [314, 292, 12, 321, 52, 272], ⟨areaIndex (4, 5, 8), false, ((mkRat (122447) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [52, 41, 17, 300, 307, 279, 327], ⟨areaIndex (6, 7, 9), true, ((mkRat (15517) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [318, 293, 13, 12, 51, 273], ⟨areaIndex (4, 5, 7), false, ((mkRat (672429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [323, 292, 34, 315, 3, 303, 328], ⟨areaIndex (0, 2, 6), true, ((mkRat (38343) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [323, 292, 34, 315, 6, 329], ⟨areaIndex (0, 3, 6), true, ((mkRat (91129) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [323, 292, 34, 315, 58, 330], ⟨areaIndex (4, 6, 8), false, ((mkRat (566851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [304, 293, 319, 34, 57, 332], ⟨areaIndex (4, 6, 7), false, ((mkRat (8923) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 3, 7, true⟩, [336, 331, 40, 317, 57, 325], ⟨areaIndex (3, 7, 9), false, ((mkRat (10177) 20000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [296, 328, 321], ⟨areaIndex (0, 2, 4), true, ((mkRat (447101) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [298, 328, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (197473) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [315, 34, 292], ⟨areaIndex (3, 4, 5), true, ((mkRat (90561) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 316, 294], ⟨areaIndex (3, 5, 9), true, ((mkRat (309393) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 317, 331], ⟨areaIndex (4, 6, 7), true, ((mkRat (353747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [8, 1, 306, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (208659) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [329, 343, 0, 13, 48], ⟨areaIndex (0, 1, 5), true, ((mkRat (42851) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 6⟩), [338, 12, 333, 321, 314], ⟨areaIndex (0, 2, 5), true, ((mkRat (21939) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 12, 334, 321, 314], ⟨areaIndex (0, 3, 5), true, ((mkRat (179759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 346, 306, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (106499) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 13, 346, 299, 48], ⟨areaIndex (0, 5, 9), true, ((mkRat (61133) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [22, 334, 24, 6, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (30649) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 9⟩), [73, 334, 24, 10, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (3321) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [349, 346, 34, 6, 323], ⟨areaIndex (0, 3, 6), true, ((mkRat (182603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [311, 351, 349, 8, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (159997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [36, 10, 301, 8, 49], ⟨areaIndex (3, 7, 9), true, ((mkRat (215169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [34, 344, 309, 12, 320], ⟨areaIndex (1, 5, 6), true, ((mkRat (6411) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [340, 12, 34, 347, 320], ⟨areaIndex (4, 5, 6), true, ((mkRat (153531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [341, 12, 34, 348, 320], ⟨areaIndex (5, 6, 9), true, ((mkRat (115209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [34, 307, 352, 12, 324], ⟨areaIndex (5, 6, 7), true, ((mkRat (24851) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [36, 299, 8, 45, 337], ⟨areaIndex (0, 7, 8), true, ((mkRat (162161) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [19, 346, 326, 3, 20, 6, 46], ⟨areaIndex (2, 4, 5), true, ((mkRat (127927) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [358, 33, 45, 6, 17, 311, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (193437) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 8, 26, 343, 33, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (10789) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [338, 45, 310, 17, 339, 41, 51], ⟨areaIndex (2, 8, 9), true, ((mkRat (120593) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 45, 311, 17, 8, 41, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (50047) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [24, 351, 46], ⟨areaIndex (0, 1, 6), false, ((mkRat (316033) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [354, 344, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (24539) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [359, 345, 347], ⟨areaIndex (0, 2, 4), true, ((mkRat (22531) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [48, 346, 13], ⟨areaIndex (3, 5, 7), false, ((mkRat (539271) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [355, 347, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (459529) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 361, 360], ⟨areaIndex (0, 4, 7), true, ((mkRat (502217) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 12, 357], ⟨areaIndex (0, 6, 7), true, ((mkRat (62051) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [348, 12, 356], ⟨areaIndex (0, 6, 9), true, ((mkRat (13219) 40000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 24, 354], ⟨areaIndex (1, 3, 5), true, ((mkRat (15711) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 353, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (401169) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 352, 357], ⟨areaIndex (3, 5, 7), true, ((mkRat (94313) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [34, 350, 356], ⟨areaIndex (3, 5, 9), true, ((mkRat (314481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [46, 24, 351, 365, 1, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (41897) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 24, 351, 365, 6, 22], ⟨areaIndex (3, 4, 6), true, ((mkRat (3833) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 9, false⟩, [46, 24, 351, 365, 10, 73], ⟨areaIndex (3, 6, 9), true, ((mkRat (53169) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 24, 351, 365, 361, 26, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (5279) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 2, 3, false⟩, [364, 354, 12, 344, 3, 18, 28], ⟨areaIndex (2, 3, 5), true, ((mkRat (120367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, false⟩, [47, 377, 368, 351, 48, 369], ⟨areaIndex (0, 6, 7), false, ((mkRat (234423) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [47, 377, 368, 351, 8, 373], ⟨areaIndex (3, 6, 7), true, ((mkRat (20007) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [48, 374, 13, 346, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (170889) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [48, 374, 13, 346, 6, 369], ⟨areaIndex (0, 4, 5), true, ((mkRat (213041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [48, 374, 13, 346, 10, 360], ⟨areaIndex (0, 5, 9), true, ((mkRat (122303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [48, 374, 13, 346, 47, 373], ⟨areaIndex (3, 4, 5), false, ((mkRat (568333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [48, 382, 370, 351, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (341719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 7, true⟩, [48, 382, 370, 351, 48], ⟨areaIndex (3, 6, 7), false, ((mkRat (79793) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [110, 375, 385, 346, 1, 22, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (102339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [110, 378, 371, 351, 358, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (101817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, false⟩, [376, 355, 12, 384, 366, 333], ⟨areaIndex (0, 2, 5), true, ((mkRat (55629) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [376, 355, 12, 384, 6, 351], ⟨areaIndex (0, 3, 5), true, ((mkRat (181427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [376, 355, 12, 384, 52, 335], ⟨areaIndex (4, 5, 8), false, ((mkRat (24391) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [52, 41, 17, 361, 370, 342, 390], ⟨areaIndex (6, 7, 9), true, ((mkRat (6239) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [381, 357, 13, 12, 51, 336], ⟨areaIndex (4, 5, 7), false, ((mkRat (334731) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [386, 355, 34, 377, 3, 366, 391], ⟨areaIndex (0, 2, 6), true, ((mkRat (7773) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [386, 355, 34, 377, 6, 392], ⟨areaIndex (0, 3, 6), true, ((mkRat (1847) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [386, 355, 34, 377, 58, 393], ⟨areaIndex (4, 6, 8), false, ((mkRat (564999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [367, 357, 382, 34, 57, 395], ⟨areaIndex (4, 6, 7), false, ((mkRat (911) 1600))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 3, 7, true⟩, [399, 394, 40, 379, 57, 388], ⟨areaIndex (3, 7, 9), false, ((mkRat (6337) 12500))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [359, 391, 384], ⟨areaIndex (0, 2, 4), true, ((mkRat (226113) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [377, 34, 355], ⟨areaIndex (3, 4, 5), true, ((mkRat (369187) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 378, 356], ⟨areaIndex (3, 5, 9), true, ((mkRat (314547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [8, 1, 369, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (417457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [392, 404, 0, 13, 48], ⟨areaIndex (0, 1, 5), true, ((mkRat (10797) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 6⟩), [401, 12, 396, 384, 376], ⟨areaIndex (0, 2, 5), true, ((mkRat (7009) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 12, 397, 384, 376], ⟨areaIndex (0, 3, 5), true, ((mkRat (182093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 407, 369, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (42897) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 13, 407, 360, 48], ⟨areaIndex (0, 5, 9), true, ((mkRat (122859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [22, 397, 24, 6, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (61509) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 9⟩), [73, 397, 24, 10, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (106743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [410, 407, 34, 6, 386], ⟨areaIndex (0, 3, 6), true, ((mkRat (578) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [373, 412, 410, 8, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (32253) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [36, 10, 363, 8, 49], ⟨areaIndex (3, 7, 9), true, ((mkRat (107601) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [34, 405, 372, 12, 383], ⟨areaIndex (1, 5, 6), true, ((mkRat (33127) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [402, 12, 34, 408, 383], ⟨areaIndex (4, 5, 6), true, ((mkRat (7941) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [403, 12, 34, 409, 383], ⟨areaIndex (5, 6, 9), true, ((mkRat (5951) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [34, 370, 413, 12, 387], ⟨areaIndex (5, 6, 7), true, ((mkRat (5133) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [36, 360, 8, 45, 400], ⟨areaIndex (0, 7, 8), true, ((mkRat (162797) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [19, 407, 389, 3, 20, 6, 46], ⟨areaIndex (2, 4, 5), true, ((mkRat (64137) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 7 8 9), [30, 10, 45, 3, 362, 8, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (82963) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [373, 406, 369, 380, 8, 420, 47], ⟨areaIndex (2, 5, 7), true, ((mkRat (196521) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [419, 33, 45, 6, 17, 373, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (96767) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 8, 26, 404, 33, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (53949) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 8 9), [363, 370, 17, 413, 10, 390, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (78143) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 45, 373, 17, 8, 41, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (100099) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [415, 405, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (19913) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [420, 406, 408], ⟨areaIndex (0, 2, 4), true, ((mkRat (454903) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [48, 407, 13], ⟨areaIndex (3, 5, 7), false, ((mkRat (536937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [416, 408, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (93261) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 424, 423], ⟨areaIndex (0, 4, 7), true, ((mkRat (50233) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 12, 418], ⟨areaIndex (0, 6, 7), true, ((mkRat (12573) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [409, 12, 417], ⟨areaIndex (0, 6, 9), true, ((mkRat (334879) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 24, 415], ⟨areaIndex (1, 3, 5), true, ((mkRat (79627) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [83, 421, 40], ⟨areaIndex (2, 4, 7), true, ((mkRat (71) 200))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 414, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (200601) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 413, 418], ⟨areaIndex (3, 5, 7), true, ((mkRat (38259) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [34, 411, 417], ⟨areaIndex (3, 5, 9), true, ((mkRat (318763) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 379, 425], ⟨areaIndex (4, 6, 7), true, ((mkRat (177433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [46, 24, 412, 427, 1, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (667541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 24, 412, 427, 6, 22], ⟨areaIndex (3, 4, 6), true, ((mkRat (123063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 9, false⟩, [46, 24, 412, 427, 10, 73], ⟨areaIndex (3, 6, 9), true, ((mkRat (106793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 24, 412, 427, 424, 26, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (105581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, false⟩, [47, 441, 430, 412, 48, 431], ⟨areaIndex (0, 6, 7), false, ((mkRat (465361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [47, 441, 430, 412, 8, 436], ⟨areaIndex (3, 6, 7), true, ((mkRat (161303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [48, 437, 13, 407, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (8411) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [48, 437, 13, 407, 6, 431], ⟨areaIndex (0, 4, 5), true, ((mkRat (21451) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [48, 437, 13, 407, 10, 423], ⟨areaIndex (0, 5, 9), true, ((mkRat (122881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [48, 437, 13, 407, 47, 436], ⟨areaIndex (3, 4, 5), false, ((mkRat (70541) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [48, 445, 432, 412, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (168201) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 7, true⟩, [48, 445, 432, 412, 48], ⟨areaIndex (3, 6, 7), false, ((mkRat (62549) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [48, 445, 432, 412, 17, 426, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (67247) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [110, 438, 448, 407, 1, 22, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (102383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [110, 442, 433, 412, 419, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (6371) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, false⟩, [440, 416, 12, 447, 428, 396], ⟨areaIndex (0, 2, 5), true, ((mkRat (113331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [440, 416, 12, 447, 6, 412], ⟨areaIndex (0, 3, 5), true, ((mkRat (3667) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [440, 416, 12, 447, 52, 398], ⟨areaIndex (4, 5, 8), false, ((mkRat (607927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [52, 41, 17, 424, 432, 439, 454], ⟨areaIndex (6, 7, 9), true, ((mkRat (39169) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [444, 418, 13, 12, 51, 399], ⟨areaIndex (4, 5, 7), false, ((mkRat (20851) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [449, 416, 34, 441, 3, 428, 455], ⟨areaIndex (0, 2, 6), true, ((mkRat (78537) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [449, 416, 34, 441, 6, 456], ⟨areaIndex (0, 3, 6), true, ((mkRat (186561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [449, 416, 34, 441, 58, 457], ⟨areaIndex (4, 6, 8), false, ((mkRat (112717) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [429, 418, 445, 34, 57, 459], ⟨areaIndex (4, 6, 7), false, ((mkRat (568077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 3, 7, true⟩, [463, 458, 40, 443, 57, 451], ⟨areaIndex (3, 7, 9), false, ((mkRat (50547) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [462, 452, 41, 443, 440, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (581587) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [420, 455, 447], ⟨areaIndex (0, 2, 4), true, ((mkRat (91223) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [422, 455, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (100713) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [441, 34, 416], ⟨areaIndex (3, 4, 5), true, ((mkRat (374883) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 442, 417], ⟨areaIndex (3, 5, 9), true, ((mkRat (318813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [8, 1, 431, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (6524) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [456, 470, 0, 13, 48], ⟨areaIndex (0, 1, 5), true, ((mkRat (86879) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 6⟩), [466, 12, 460, 447, 440], ⟨areaIndex (0, 2, 5), true, ((mkRat (114019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 12, 461, 447, 440], ⟨areaIndex (0, 3, 5), true, ((mkRat (36773) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 473, 431, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (107803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 13, 473, 423, 48], ⟨areaIndex (0, 5, 9), true, ((mkRat (123303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [22, 461, 24, 6, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (123339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 9⟩), [73, 461, 24, 10, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (53551) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [476, 473, 34, 6, 449], ⟨areaIndex (0, 3, 6), true, ((mkRat (186763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [436, 478, 476, 8, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (162227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [36, 10, 426, 8, 49], ⟨areaIndex (3, 7, 9), true, ((mkRat (21521) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 465], ⟨areaIndex (1, 3, 4), true, ((mkRat (157099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [34, 471, 434, 12, 446], ⟨areaIndex (1, 5, 6), true, ((mkRat (68037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [468, 12, 34, 474, 446], ⟨areaIndex (4, 5, 6), true, ((mkRat (6529) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [469, 12, 34, 475, 446], ⟨areaIndex (5, 6, 9), true, ((mkRat (122211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [34, 432, 479, 12, 450], ⟨areaIndex (5, 6, 7), true, ((mkRat (26349) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [36, 423, 8, 45, 464], ⟨areaIndex (0, 7, 8), true, ((mkRat (81647) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [19, 473, 453, 3, 20, 6, 46], ⟨areaIndex (2, 4, 5), true, ((mkRat (64269) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [486, 33, 45, 6, 17, 436, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (38721) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 8, 26, 470, 33, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (107903) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 8 9), [426, 432, 17, 479, 10, 454, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (157333) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [466, 45, 435, 17, 467, 41, 51], ⟨areaIndex (2, 8, 9), true, ((mkRat (122459) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 45, 436, 17, 8, 41, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (200201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [482, 471, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (25177) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [487, 472, 474], ⟨areaIndex (0, 2, 4), true, ((mkRat (458163) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [48, 473, 13], ⟨areaIndex (3, 5, 7), false, ((mkRat (107033) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [483, 474, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (471831) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [463, 440, 432], ⟨areaIndex (0, 4, 7), false, ((mkRat (921293) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 489, 488], ⟨areaIndex (0, 4, 7), true, ((mkRat (502411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 12, 485], ⟨areaIndex (0, 6, 7), true, ((mkRat (63549) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [475, 12, 484], ⟨areaIndex (0, 6, 9), true, ((mkRat (169257) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 24, 482], ⟨areaIndex (1, 3, 5), true, ((mkRat (161037) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 480, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (40121) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 479, 485], ⟨areaIndex (3, 5, 7), true, ((mkRat (96743) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [34, 477, 484], ⟨areaIndex (3, 5, 9), true, ((mkRat (322313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [46, 24, 478, 493, 1, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (66539) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 24, 478, 493, 6, 481], ⟨areaIndex (3, 4, 6), true, ((mkRat (123457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 9, false⟩, [46, 24, 478, 493, 10, 73], ⟨areaIndex (3, 6, 9), true, ((mkRat (107141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 24, 478, 493, 489, 26, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (52791) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, false⟩, [47, 506, 496, 478, 48, 498], ⟨areaIndex (0, 6, 7), false, ((mkRat (462627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [47, 506, 496, 478, 8, 502], ⟨areaIndex (3, 6, 7), true, ((mkRat (20289) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [48, 503, 13, 473, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (166029) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [48, 503, 13, 473, 6, 498], ⟨areaIndex (0, 4, 5), true, ((mkRat (69) 320))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [48, 503, 13, 473, 10, 488], ⟨areaIndex (0, 5, 9), true, ((mkRat (123319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [48, 503, 13, 473, 47, 502], ⟨areaIndex (3, 4, 5), false, ((mkRat (140323) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [48, 510, 499, 478, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (331973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 7, true⟩, [48, 510, 499, 478, 48], ⟨areaIndex (3, 6, 7), false, ((mkRat (153761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [48, 510, 499, 478, 17, 492, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (134947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [110, 504, 513, 473, 1, 481, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (25619) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [110, 507, 500, 478, 486, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (102029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, false⟩, [505, 483, 12, 512, 494, 460], ⟨areaIndex (0, 2, 5), true, ((mkRat (114937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [505, 483, 12, 512, 6, 478], ⟨areaIndex (0, 3, 5), true, ((mkRat (184837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [505, 483, 12, 512, 52, 462], ⟨areaIndex (4, 5, 8), false, ((mkRat (1213) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [509, 485, 13, 12, 497, 463], ⟨areaIndex (4, 5, 7), false, ((mkRat (166271) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [514, 483, 34, 506, 3, 494, 520], ⟨areaIndex (0, 2, 6), true, ((mkRat (19791) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [514, 483, 34, 506, 6, 521], ⟨areaIndex (0, 3, 6), true, ((mkRat (94013) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [514, 483, 34, 506, 58, 522], ⟨areaIndex (4, 6, 8), false, ((mkRat (281239) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [495, 485, 510, 34, 57, 523], ⟨areaIndex (4, 6, 7), false, ((mkRat (113387) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 3, 7, true⟩, [527, 490, 40, 508, 57, 516], ⟨areaIndex (3, 7, 9), false, ((mkRat (504223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [526, 517, 41, 508, 505, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (72523) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [487, 520, 512], ⟨areaIndex (0, 2, 4), true, ((mkRat (4591) 10000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [513, 12, 484], ⟨areaIndex (0, 6, 9), true, ((mkRat (33853) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [506, 34, 483], ⟨areaIndex (3, 4, 5), true, ((mkRat (189841) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [8, 1, 498, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (417593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [521, 533, 0, 13, 48], ⟨areaIndex (0, 1, 5), true, ((mkRat (21817) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 6⟩), [530, 12, 524, 512, 505], ⟨areaIndex (0, 2, 5), true, ((mkRat (57737) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 12, 525, 512, 505], ⟨areaIndex (0, 3, 5), true, ((mkRat (92623) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 536, 498, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (216479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [481, 525, 24, 6, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (30919) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 481, 10, 47], ⟨areaIndex (1, 3, 9), true, ((mkRat (175407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 9⟩), [539, 525, 24, 10, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (107443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [538, 536, 34, 6, 514], ⟨areaIndex (0, 3, 6), true, ((mkRat (47047) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [502, 541, 538, 8, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (163043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [36, 10, 492, 8, 49], ⟨areaIndex (3, 7, 9), true, ((mkRat (53803) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 529], ⟨areaIndex (1, 3, 4), true, ((mkRat (157479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [34, 534, 501, 12, 511], ⟨areaIndex (1, 5, 6), true, ((mkRat (69543) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [532, 12, 34, 537, 511], ⟨areaIndex (4, 5, 6), true, ((mkRat (166967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [34, 499, 542, 12, 515], ⟨areaIndex (5, 6, 7), true, ((mkRat (134689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 9⟩), [34, 531, 540, 12, 515], ⟨areaIndex (5, 6, 9), true, ((mkRat (15617) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [36, 488, 8, 45, 528], ⟨areaIndex (0, 7, 8), true, ((mkRat (163711) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [19, 536, 518, 3, 20, 6, 46], ⟨areaIndex (2, 4, 5), true, ((mkRat (103) 800))⟩⟩,
    ⟨.relation (.six 0 3 2 7 8 9), [30, 10, 45, 3, 491, 8, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (2614) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [549, 33, 45, 6, 17, 502, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (193661) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 8, 26, 533, 33, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (53953) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 8 9), [492, 499, 17, 542, 10, 519, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (158207) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 45, 502, 17, 8, 41, 497], ⟨areaIndex (3, 8, 9), true, ((mkRat (200341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [545, 534, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (203311) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [550, 535, 537], ⟨areaIndex (0, 2, 4), true, ((mkRat (460703) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [48, 536, 13], ⟨areaIndex (3, 5, 7), false, ((mkRat (66723) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [546, 537, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (238223) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [527, 505, 499], ⟨areaIndex (0, 4, 7), false, ((mkRat (45729) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 553, 552], ⟨areaIndex (0, 4, 7), true, ((mkRat (502473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 12, 547], ⟨areaIndex (0, 6, 7), true, ((mkRat (320689) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 24, 545], ⟨areaIndex (1, 3, 5), true, ((mkRat (162543) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [83, 551, 40], ⟨areaIndex (2, 4, 7), true, ((mkRat (35637) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 543, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (100303) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 542, 547], ⟨areaIndex (3, 5, 7), true, ((mkRat (97683) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [34, 540, 548], ⟨areaIndex (3, 5, 9), true, ((mkRat (325379) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 8, 7, 3) false)) ⟨areaIndex (3, 5, 9), areaIndex (3, 5, 7), areaIndex (5, 7, 9), (mkRat (1023) 1000)⟩, [567, 558], ⟨areaIndex (5, 7, 9), true, ((mkRat (155601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [46, 563, 536, 534, 553, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (27397) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [46, 24, 541, 556, 1, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (663691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 24, 541, 556, 6, 544], ⟨areaIndex (3, 4, 6), true, ((mkRat (61891) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 24, 541, 556, 553, 26, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (105583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, false⟩, [47, 571, 559, 541, 48, 561], ⟨areaIndex (0, 6, 7), false, ((mkRat (57557) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [47, 571, 559, 541, 8, 565], ⟨areaIndex (3, 6, 7), true, ((mkRat (81559) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [48, 566, 13, 536, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (164149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [48, 566, 13, 536, 6, 561], ⟨areaIndex (0, 4, 5), true, ((mkRat (216493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [48, 566, 13, 536, 10, 552], ⟨areaIndex (0, 5, 9), true, ((mkRat (123661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [48, 566, 13, 536, 47, 565], ⟨areaIndex (3, 4, 5), false, ((mkRat (279463) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [48, 574, 562, 541, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (328223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 7, true⟩, [48, 574, 562, 541, 48], ⟨areaIndex (3, 6, 7), false, ((mkRat (303153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [48, 574, 562, 541, 17, 555, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (135391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [110, 567, 577, 536, 1, 544, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (102559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, false⟩, [570, 546, 12, 576, 557, 524], ⟨areaIndex (0, 2, 5), true, ((mkRat (58101) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [570, 546, 12, 576, 6, 541], ⟨areaIndex (0, 3, 5), true, ((mkRat (186019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [570, 546, 12, 576, 52, 526], ⟨areaIndex (4, 5, 8), false, ((mkRat (605371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [573, 547, 13, 12, 560, 527], ⟨areaIndex (4, 5, 7), false, ((mkRat (164911) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [578, 546, 34, 571, 3, 557, 583], ⟨areaIndex (0, 2, 6), true, ((mkRat (3983) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [578, 546, 34, 571, 6, 584], ⟨areaIndex (0, 3, 6), true, ((mkRat (189191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [578, 546, 34, 571, 58, 585], ⟨areaIndex (4, 6, 8), false, ((mkRat (561599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [558, 547, 574, 34, 57, 586], ⟨areaIndex (4, 6, 7), false, ((mkRat (282441) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 3, 7, true⟩, [590, 554, 40, 572, 57, 580], ⟨areaIndex (3, 7, 9), false, ((mkRat (502797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [589, 581, 41, 572, 570, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (144737) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [550, 583, 576], ⟨areaIndex (0, 2, 4), true, ((mkRat (92289) 200000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [577, 12, 548], ⟨areaIndex (0, 6, 9), true, ((mkRat (341597) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [571, 34, 546], ⟨areaIndex (3, 4, 5), true, ((mkRat (383749) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 569, 568], ⟨areaIndex (4, 5, 7), true, ((mkRat (192793) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 572, 581], ⟨areaIndex (4, 6, 8), true, ((mkRat (166987) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [8, 1, 561, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (104409) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [584, 598, 0, 13, 48], ⟨areaIndex (0, 1, 5), true, ((mkRat (87577) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 6⟩), [593, 12, 587, 576, 570], ⟨areaIndex (0, 2, 5), true, ((mkRat (116629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 12, 588, 576, 570], ⟨areaIndex (0, 3, 5), true, ((mkRat (93173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 601, 561, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (108587) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 13, 601, 552, 48], ⟨areaIndex (0, 5, 9), true, ((mkRat (30981) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [544, 588, 24, 6, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (30989) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 544, 10, 47], ⟨areaIndex (1, 3, 9), true, ((mkRat (87837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 9⟩), [605, 588, 24, 10, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (26931) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [604, 601, 34, 6, 578], ⟨areaIndex (0, 3, 6), true, ((mkRat (189321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [565, 607, 604, 8, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (163699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [36, 10, 555, 8, 49], ⟨areaIndex (3, 7, 9), true, ((mkRat (43063) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 592], ⟨areaIndex (1, 3, 4), true, ((mkRat (19727) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [34, 599, 563, 12, 575], ⟨areaIndex (1, 5, 6), true, ((mkRat (141707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [595, 12, 34, 602, 575], ⟨areaIndex (4, 5, 6), true, ((mkRat (42557) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [34, 562, 608, 12, 579], ⟨areaIndex (5, 6, 7), true, ((mkRat (4289) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 9⟩), [34, 594, 606, 12, 579], ⟨areaIndex (5, 6, 9), true, ((mkRat (7957) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [36, 552, 8, 45, 591], ⟨areaIndex (0, 7, 8), true, ((mkRat (82093) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [19, 601, 582, 3, 20, 6, 46], ⟨areaIndex (2, 4, 5), true, ((mkRat (3223) 25000))⟩⟩,
    ⟨.relation (.six 0 6 2 4 5 7), [616, 562, 596, 587, 564, 12, 570], ⟨areaIndex (2, 5, 7), true, ((mkRat (204789) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [615, 33, 45, 6, 17, 565, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (7749) 40000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 8, 26, 598, 33, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (107909) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 45, 565, 17, 8, 41, 560], ⟨areaIndex (3, 8, 9), true, ((mkRat (201811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [24, 607, 46], ⟨areaIndex (0, 1, 6), false, ((mkRat (156337) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [611, 621, 12], ⟨areaIndex (0, 1, 5), false, ((mkRat (390641) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [611, 599, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (409861) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [617, 600, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (207209) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [612, 602, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (240201) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 619, 618], ⟨areaIndex (0, 4, 7), true, ((mkRat (502543) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [41, 619, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (200909) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 12, 613], ⟨areaIndex (0, 6, 7), true, ((mkRat (20203) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [603, 12, 614], ⟨areaIndex (0, 6, 9), true, ((mkRat (86059) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 24, 611], ⟨areaIndex (1, 3, 5), true, ((mkRat (327707) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 609, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (80263) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 620, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (387811) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 608, 613], ⟨areaIndex (3, 5, 7), true, ((mkRat (393947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [46, 24, 607, 623, 1, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (33117) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 24, 607, 623, 6, 610], ⟨areaIndex (3, 4, 6), true, ((mkRat (124049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 9, false⟩, [46, 24, 607, 623, 10, 605], ⟨areaIndex (3, 6, 9), true, ((mkRat (107749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 8, false⟩, [47, 635, 625, 607, 49, 627], ⟨areaIndex (0, 6, 8), false, ((mkRat (284593) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [47, 635, 625, 607, 8, 631], ⟨areaIndex (3, 6, 7), true, ((mkRat (20473) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [48, 633, 13, 601, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (325083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [48, 633, 13, 601, 6, 626], ⟨areaIndex (0, 4, 5), true, ((mkRat (21719) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [48, 633, 13, 601, 47, 631], ⟨areaIndex (3, 4, 5), false, ((mkRat (557019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [48, 638, 628, 607, 17, 620, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (68157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [110, 636, 629, 607, 615, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (20439) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [634, 612, 12, 640, 6, 607], ⟨areaIndex (0, 3, 5), true, ((mkRat (23371) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [634, 612, 12, 640, 52, 589], ⟨areaIndex (4, 5, 8), false, ((mkRat (120893) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [641, 612, 34, 635, 58, 645], ⟨areaIndex (4, 6, 8), false, ((mkRat (140221) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 624 (0, 2, 7) true, [((mkRat (-207209) 500000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 8 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 0 (0, 1, 3) false, [((mkRat (-347) 500), []), (1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 36 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 631 (3, 4, 7) false, [((mkRat (-280263) 200000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 632 (3, 4, 8) false, [((mkRat (-1387811) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 39 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 25 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 622 (0, 1, 5) false, [((mkRat (390641) 1000000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 20 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 633 (3, 5, 7) false, [((mkRat (-393947) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 638 (3, 6, 7) false, [((mkRat (-20473) 125000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 597 (4, 6, 8) true, [((mkRat (-166987) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 45 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 33 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 40 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 620 (3, 8, 9) true, [((mkRat (-201811) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 12 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 34 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 13 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 24 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 644 (0, 3, 5) true, [((mkRat (-23371) 125000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 639 (0, 3, 5) true, [((mkRat (325083) 1000000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 10 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 625 (0, 4, 6) false, [((mkRat (-240201) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 642 (6, 8, 9) true, [((mkRat (-68157) 500000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 630 (1, 3, 5) false, [((mkRat (-327707) 1000000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 628 (0, 6, 7) true, [((mkRat (-20203) 62500), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.pentagon ⟨⟨(0, 6, 7, 8, 4), true, ((mkRat (1137) 2000), (mkRat (799) 2500), (mkRat (3049) 10000)), ⟨.record 628, (mkRat (20203) 62500)⟩, ⟨.record 643, (mkRat (20439) 200000)⟩, ⟨.record 39, (mkRat (93) 1000)⟩, ⟨.record 625, (mkRat (240201) 500000)⟩, ⟨.record 637, (mkRat (284593) 500000)⟩, ⟨.record 627, (mkRat (200909) 500000)⟩, ⟨.record 646, (mkRat (140221) 250000)⟩⟩, true, ⟨.record 634, (mkRat (33117) 50000)⟩⟩, [((mkRat (1423249) 1000000), [3, 7]), ((mkRat (-33117) 50000), [3, 11]), ((mkRat (-1423249) 1000000), [6]), ((mkRat (1423249) 1000000), [6, 11]), ((mkRat (-1423249) 1000000), [7, 10]), ((mkRat (33117) 50000), [10])]⟩,
    ⟨.endpoint 643 (6, 7, 8) true, [((mkRat (-20439) 200000), []), (1, [6, 9]), (-1, [6, 11]), (-1, [7, 8]), (1, [7, 10]), (1, [8, 11]), (-1, [9, 10])]⟩],
    [⟨0, 2, true, ((mkRat (5123) 50000))⟩,
    ⟨1, 1, true, ((mkRat (235337) 500000))⟩,
    ⟨2, 2, false, ((mkRat (278963) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (76249) 100000))⟩,
    ⟨3, 0, true, ((mkRat (347) 500))⟩,
    ⟨4, 3, true, ((mkRat (5123) 50000))⟩,
    ⟨5, 10, false, ((mkRat (440233) 500000))⟩,
    ⟨6, 8, true, ((mkRat (669111) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (267271) 500000))⟩,
    ⟨8, 9, false, ((mkRat (55029) 62500))⟩,
    ⟨9, 0, false, ((mkRat (226861) 250000))⟩,
    ⟨10, 4, false, ((mkRat (140721) 250000))⟩,
    ⟨11, 5, false, ((mkRat (561107) 1000000))⟩,
    ⟨12, 4, false, ((mkRat (123411) 250000))⟩,
    ⟨13, 6, false, ((mkRat (394741) 500000))⟩,
    ⟨14, 10, true, ((mkRat (135879) 250000))⟩,
    ⟨15, 11, true, ((mkRat (879153) 1000000))⟩,
    ⟨16, 12, true, ((mkRat (168233) 500000))⟩,
    ⟨17, 13, false, ((mkRat (869467) 1000000))⟩,
    ⟨18, 12, false, ((mkRat (691787) 1000000))⟩,
    ⟨19, 5, true, ((mkRat (12051) 62500))⟩,
    ⟨20, 7, true, ((mkRat (3916) 15625))⟩,
    ⟨21, 4, true, ((mkRat (252157) 1000000))⟩,
    ⟨21, 5, false, ((mkRat (255291) 500000))⟩,
    ⟨22, 7, false, ((mkRat (249357) 500000))⟩,
    ⟨23, 5, true, ((mkRat (53201) 250000))⟩,
    ⟨24, 5, false, ((mkRat (57849) 125000))⟩,
    ⟨25, 13, true, ((mkRat (364237) 500000))⟩,
    ⟨26, 6, true, ((mkRat (3163) 6250))⟩,
    ⟨27, 12, false, ((mkRat (136543) 200000))⟩,
    ⟨28, 5, false, ((mkRat (210631) 500000))⟩,
    ⟨29, 6, true, ((mkRat (139399) 250000))⟩,
    ⟨30, 1, false, ((mkRat (226861) 250000))⟩,
    ⟨31, 3, false, ((mkRat (396123) 1000000))⟩,
    ⟨32, 7, false, ((mkRat (116343) 250000))⟩,
    ⟨0, 2, true, ((mkRat (20497) 200000))⟩,
    ⟨2, 2, false, ((mkRat (11147) 40000))⟩,
    ⟨2, 9, true, ((mkRat (762573) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (20497) 200000))⟩,
    ⟨6, 8, true, ((mkRat (669161) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (906823) 1000000))⟩,
    ⟨12, 4, false, ((mkRat (123407) 250000))⟩,
    ⟨33, 8, true, ((mkRat (136427) 200000))⟩,
    ⟨14, 10, true, ((mkRat (274077) 500000))⟩,
    ⟨15, 11, true, ((mkRat (879511) 1000000))⟩,
    ⟨16, 12, true, ((mkRat (336637) 1000000))⟩,
    ⟨17, 13, false, ((mkRat (108673) 125000))⟩,
    ⟨20, 7, true, ((mkRat (257897) 1000000))⟩,
    ⟨21, 4, true, ((mkRat (135247) 500000))⟩,
    ⟨22, 7, false, ((mkRat (463571) 1000000))⟩,
    ⟨23, 5, true, ((mkRat (214689) 1000000))⟩,
    ⟨25, 13, true, ((mkRat (1457) 2000))⟩,
    ⟨27, 12, false, ((mkRat (680767) 1000000))⟩,
    ⟨28, 5, false, ((mkRat (204603) 500000))⟩,
    ⟨29, 6, true, ((mkRat (283469) 500000))⟩,
    ⟨30, 1, false, ((mkRat (906823) 1000000))⟩,
    ⟨31, 3, false, ((mkRat (198053) 500000))⟩,
    ⟨0, 2, true, ((mkRat (20511) 200000))⟩,
    ⟨2, 2, false, ((mkRat (136677) 500000))⟩,
    ⟨2, 9, true, ((mkRat (190989) 250000))⟩,
    ⟨4, 3, true, ((mkRat (20511) 200000))⟩,
    ⟨5, 10, false, ((mkRat (880449) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (880447) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (453263) 500000))⟩,
    ⟨11, 1, true, ((mkRat (488857) 1000000))⟩,
    ⟨12, 4, false, ((mkRat (123393) 250000))⟩,
    ⟨13, 6, false, ((mkRat (197363) 250000))⟩,
    ⟨33, 8, true, ((mkRat (68889) 100000))⟩,
    ⟨14, 10, true, ((mkRat (34537) 62500))⟩,
    ⟨15, 11, true, ((mkRat (880237) 1000000))⟩,
    ⟨16, 12, true, ((mkRat (168399) 500000))⟩,
    ⟨17, 13, false, ((mkRat (434591) 500000))⟩,
    ⟨20, 7, true, ((mkRat (131201) 500000))⟩,
    ⟨21, 4, true, ((mkRat (273607) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (454557) 1000000))⟩,
    ⟨23, 5, true, ((mkRat (215027) 1000000))⟩,
    ⟨25, 13, true, ((mkRat (36427) 50000))⟩,
    ⟨27, 12, false, ((mkRat (679503) 1000000))⟩,
    ⟨28, 5, false, ((mkRat (405579) 1000000))⟩,
    ⟨29, 6, true, ((mkRat (143113) 250000))⟩,
    ⟨30, 1, false, ((mkRat (453263) 500000))⟩,
    ⟨31, 3, false, ((mkRat (396059) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (453263) 500000)), ((mkRat (488857) 1000000), (mkRat (453263) 500000)), ((mkRat (20511) 200000), (mkRat (136677) 500000)), ((mkRat (20511) 200000), (mkRat (396059) 1000000)), ((mkRat (273607) 1000000), (mkRat (123393) 250000)), ((mkRat (215027) 1000000), (mkRat (405579) 1000000)), ((mkRat (143113) 250000), (mkRat (197363) 250000)), ((mkRat (131201) 500000), (mkRat (454557) 1000000)), ((mkRat (68889) 100000), 1), ((mkRat (190989) 250000), (mkRat (880447) 1000000)), ((mkRat (34537) 62500), (mkRat (880449) 1000000)), ((mkRat (880237) 1000000), 1), ((mkRat (168399) 500000), (mkRat (679503) 1000000)), ((mkRat (36427) 50000), (mkRat (434591) 500000))]⟩⟩

def bittt_node_rmmppppmppmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-10013389939) 125000000000)),
    .box (0, 3, 6) true ((mkRat (-5825267249) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-271397568469) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-392420609137) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (3724676869) 500000000000)),
    .box (0, 5, 9) true ((mkRat (76258503457) 1000000000000)),
    .box (0, 6, 7) true ((mkRat (1076803743) 62500000000)),
    .box (0, 6, 8) true ((mkRat (-103679175031) 1000000000000)),
    .box (0, 6, 9) true ((mkRat (-108181334909) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-17995900889) 125000000000)),
    .box (1, 3, 5) false ((mkRat (174984577) 50000000000)),
    .box (1, 3, 9) true ((mkRat (-4408132907) 125000000000)),
    .box (1, 5, 6) true ((mkRat (11979377441) 250000000000)),
    .box (1, 5, 7) true ((mkRat (-108915396991) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-210334884091) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-40434520857) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-19880475277) 100000000000)),
    .box (1, 6, 8) true ((mkRat (-11450027501) 50000000000)),
    .box (1, 6, 9) true ((mkRat (-1171085159) 100000000000)),
    .box (1, 8, 9) false ((mkRat (11439320949) 125000000000)),
    .box (2, 5, 6) false ((mkRat (13566721669) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-19430594143) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-1797949169) 200000000000)),
    .box (2, 5, 9) false ((mkRat (65770130291) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (11060828471) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-9127195139) 50000000000)),
    .box (3, 5, 8) false ((mkRat (-62046005281) 250000000000)),
    .box (3, 5, 9) false ((mkRat (-29012552183) 250000000000)),
    .box (3, 6, 8) false ((mkRat (-156271973) 25000000000)),
    .box (4, 5, 7) true ((mkRat (-151047537279) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (72989163933) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-66864561841) 1000000000000)),
    .box (5, 7, 9) true ((mkRat (11725361753) 200000000000)),
    .box (6, 7, 9) true ((mkRat (3422479459) 250000000000)),
    .box (6, 8, 9) true ((mkRat (45505627149) 500000000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .capacity ⟨(1, 7, 8), [], 9, ((1, 7, 9), false)⟩ true ((mkRat (4177232407) 15625000000)),
    .capacity ⟨(3, 5, 8), [6], 9, ((5, 8, 9), true)⟩ false ((mkRat (638451625813) 1000000000000))],
    ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (94941629) 500000000))),
    (.floor (0, 1, 6) false, ((mkRat (49660211) 125000000))),
    (.floor (0, 1, 7) false, ((mkRat (23904483) 50000000))),
    (.floor (0, 1, 9) false, ((mkRat (58434453) 250000000))),
    (.floor (0, 3, 4) true, ((mkRat (445867844057) 500000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 4, 6) false, ((mkRat (392420609137) 1000000000000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (3095333027) 6250000000))),
    (.floor (1, 2, 8) true, ((mkRat (474542109109) 1000000000000))),
    (.floor (1, 3, 4) true, ((mkRat (7920447723) 50000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 6) false, ((mkRat (99861059043) 1000000000000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (205447347169) 250000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (453263) 500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (453263) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (399074955087) 500000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (39579298879) 40000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (75503846823) 200000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (19792459257) 50000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (16195957721) 20000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (11791611593) 12500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (46082624621) 50000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (158035258893) 200000000000))),
    (.cap (0, 6, 7) true .box, ((mkRat (8036008301) 15625000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (108049423051) 200000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (129564677149) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (194473) 250000))),
    (.cap (1, 3, 8) true .box, ((mkRat (165347431761) 200000000000))),
    (.cap (1, 6, 7) true .box, ((mkRat (157298756073) 250000000000))),
    (.cap (1, 6, 8) true .box, ((mkRat (160227891981) 250000000000))),
    (.cap (1, 8, 9) false .box, ((mkRat (3440991549) 15625000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (583971313733) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (34905764297) 50000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (69811708083) 100000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (141263825889) 250000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (520825547827) 1000000000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (20786635551) 62500000000))),
    (.cap (3, 6, 8) false .box, ((mkRat (364590946163) 1000000000000))),
    (.cap (4, 6, 7) true .box, ((mkRat (605776041069) 1000000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [33, 5, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (419737) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [57, 42, 18], ⟨areaIndex (0, 4, 9), false, ((mkRat (604177) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [67, 36, 41], ⟨areaIndex (3, 7, 9), false, ((mkRat (128029) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [8, 12, 7, 13, 58], ⟨areaIndex (0, 3, 5), true, ((mkRat (14231) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [9, 13, 77, 16, 54], ⟨areaIndex (0, 5, 8), true, ((mkRat (24011) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 13, 77, 17, 54], ⟨areaIndex (0, 5, 9), true, ((mkRat (24011) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 7, 8, 9⟩), [8, 18, 10, 16, 55], ⟨areaIndex (0, 7, 9), true, ((mkRat (68419) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [23, 7, 25, 6, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (107733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [34, 0, 23, 8, 51], ⟨areaIndex (1, 3, 7), true, ((mkRat (76697) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 0, 23, 10, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (44083) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [37, 0, 25, 77, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (150073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 9⟩), [83, 84, 25, 10, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (25097) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [81, 77, 37, 6, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (84133) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [34, 86, 81, 8, 51], ⟨areaIndex (3, 6, 7), true, ((mkRat (61503) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [35, 8, 38, 6, 55], ⟨areaIndex (3, 4, 7), true, ((mkRat (293171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [36, 1, 30, 6, 59], ⟨areaIndex (0, 4, 9), true, ((mkRat (33903) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [37, 2, 24, 12, 52], ⟨areaIndex (1, 5, 6), true, ((mkRat (115507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [81, 12, 37, 11, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (23501) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [38, 80, 8, 46, 76], ⟨areaIndex (0, 7, 8), true, ((mkRat (150879) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 7 9), [82, 18, 32, 9, 83, 92, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (18743) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 7), [12, 21, 14, 19, 13, 20, 47], ⟨areaIndex (5, 6, 7), true, ((mkRat (19629) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 8), [12, 22, 15, 19, 78, 20, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (19229) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [36, 2, 89, 24, 10, 26, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (16359) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [36, 3, 89, 25, 10, 27, 51], ⟨areaIndex (1, 6, 9), true, ((mkRat (7707) 62500))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [6, 32, 36, 4, 10, 28, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (123369) 500000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [6, 32, 36, 4, 10, 28, 75], ⟨areaIndex (1, 3, 7), true, ((mkRat (317681) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 8 9), [9, 32, 18, 99, 10, 31, 49], ⟨areaIndex (3, 8, 9), true, ((mkRat (21873) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [92, 36, 46, 6, 18, 88, 68], ⟨areaIndex (0, 7, 9), true, ((mkRat (177947) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 8 9), [100, 14, 18, 87, 10, 45, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (132299) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 46, 88, 18, 8, 42, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (23699) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 6 7), [86, 46, 87, 18, 14, 103, 54], ⟨areaIndex (6, 8, 9), true, ((mkRat (9877) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [25, 86, 48], ⟨areaIndex (0, 1, 6), false, ((mkRat (32263) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [90, 2, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (39839) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [32, 5, 101], ⟨areaIndex (0, 1, 7), true, ((mkRat (126171) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [41, 98, 101], ⟨areaIndex (0, 4, 7), true, ((mkRat (103537) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [42, 98, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (216369) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 12, 94], ⟨areaIndex (0, 6, 7), true, ((mkRat (56829) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [78, 12, 95], ⟨areaIndex (0, 6, 8), true, ((mkRat (285189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [79, 12, 43], ⟨areaIndex (0, 6, 9), true, ((mkRat (70511) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [37, 25, 90], ⟨areaIndex (1, 3, 5), true, ((mkRat (301507) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [93, 83, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (104819) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [103, 83, 33], ⟨areaIndex (1, 3, 8), true, ((mkRat (114731) 250000))⟩⟩,
    ⟨.relation (.affine (1, 5, 8, 9)), [33, 96, 44], ⟨areaIndex (1, 5, 8), true, ((mkRat (39609) 125000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [32, 97, 102], ⟨areaIndex (1, 6, 7), true, ((mkRat (348611) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [33, 97, 104], ⟨areaIndex (1, 6, 8), true, ((mkRat (157541) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 93, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (41993) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [37, 87, 94], ⟨areaIndex (3, 5, 7), true, ((mkRat (314151) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [37, 85, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (71597) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [41, 39, 102], ⟨areaIndex (4, 6, 7), true, ((mkRat (318299) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [113, 70], ⟨areaIndex (1, 5, 9), true, ((mkRat (37001) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 8, 7, 3) false)) ⟨areaIndex (3, 5, 9), areaIndex (3, 5, 7), areaIndex (5, 7, 9), (mkRat (1023) 1000)⟩, [121, 69], ⟨areaIndex (5, 7, 9), true, ((mkRat (128201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [48, 25, 86, 106, 1, 51], ⟨areaIndex (0, 4, 6), false, ((mkRat (343523) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 7, false⟩, [48, 25, 86, 106, 107, 54], ⟨areaIndex (0, 6, 7), false, ((mkRat (120683) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [48, 25, 86, 106, 6, 23], ⟨areaIndex (3, 4, 6), true, ((mkRat (24177) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 7, false⟩, [48, 25, 86, 106, 8, 114], ⟨areaIndex (3, 6, 7), true, ((mkRat (149021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 8, false⟩, [48, 25, 86, 106, 9, 115], ⟨areaIndex (3, 6, 8), true, ((mkRat (7819) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 9, false⟩, [48, 25, 86, 106, 10, 83], ⟨areaIndex (3, 6, 9), true, ((mkRat (103927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [48, 25, 86, 106, 98, 30, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (108771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, false⟩, [105, 90, 12, 2, 0, 86], ⟨areaIndex (0, 3, 5), true, ((mkRat (149541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 6, 7, false⟩, [105, 90, 12, 2, 110, 117], ⟨areaIndex (5, 6, 7), true, ((mkRat (25277) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 6, 8, false⟩, [105, 90, 12, 2, 111, 118], ⟨areaIndex (5, 6, 8), true, ((mkRat (96463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 3, true⟩, [49, 32, 101, 5, 48, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (394293) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 32, 101, 5, 109, 29, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (127853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [54, 120, 13, 132, 6, 108], ⟨areaIndex (0, 4, 5), true, ((mkRat (24751) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [54, 120, 13, 132, 10, 101], ⟨areaIndex (0, 5, 9), true, ((mkRat (112561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 8, 9, false⟩, [54, 120, 13, 132, 18, 103, 46], ⟨areaIndex (5, 8, 9), true, ((mkRat (26023) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [54, 128, 110, 86, 18, 103, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (31723) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [135, 121, 138, 132, 1, 23, 30], ⟨areaIndex (1, 4, 5), true, ((mkRat (1599) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [135, 130, 112, 86, 1, 23, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (58197) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [135, 130, 112, 86, 92, 38, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (100627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [125, 91, 12, 137, 6, 86], ⟨areaIndex (0, 3, 5), true, ((mkRat (169201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 1, 8, false⟩, [125, 91, 12, 137, 50, 29, 64], ⟨areaIndex (1, 5, 8), false, ((mkRat (316103) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [57, 136, 18, 98, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (142331) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [57, 136, 18, 98, 8, 119, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (218837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [57, 136, 18, 98, 110, 122, 143], ⟨areaIndex (6, 7, 9), true, ((mkRat (155939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 1, 7, false⟩, [126, 133, 13, 12, 49, 63], ⟨areaIndex (1, 5, 7), false, ((mkRat (169613) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 3, 7, true⟩, [126, 133, 13, 12, 54, 71], ⟨areaIndex (3, 5, 7), false, ((mkRat (140463) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 3, 8, true⟩, [126, 133, 13, 12, 55, 72, 38], ⟨areaIndex (3, 5, 8), false, ((mkRat (632181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [126, 133, 13, 12, 56, 73], ⟨areaIndex (4, 5, 7), false, ((mkRat (683239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [61, 147, 32, 83, 48, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (388111) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 5, false⟩, [149, 124, 32, 123, 60, 150], ⟨areaIndex (3, 5, 9), false, ((mkRat (238299) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [66, 91, 37, 127, 6, 144], ⟨areaIndex (0, 3, 6), true, ((mkRat (88519) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 1, 7, false⟩, [66, 91, 37, 127, 61, 28, 149], ⟨areaIndex (1, 6, 7), false, ((mkRat (123723) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 1, 8, false⟩, [66, 91, 37, 127, 62, 29, 145], ⟨areaIndex (1, 6, 8), false, ((mkRat (639997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [67, 41, 147, 36, 25, 142, 117], ⟨areaIndex (1, 6, 9), true, ((mkRat (8399) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [68, 136, 103, 36, 0, 1, 74], ⟨areaIndex (0, 1, 9), true, ((mkRat (246593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [68, 136, 103, 36, 113, 141, 116], ⟨areaIndex (1, 5, 9), true, ((mkRat (167391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [151, 134, 129, 37, 67, 152, 40], ⟨areaIndex (4, 6, 7), false, ((mkRat (115611) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [48, 25, 155], ⟨areaIndex (0, 1, 6), false, ((mkRat (79561) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [162, 90, 12], ⟨areaIndex (0, 1, 5), false, ((mkRat (427981) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [32, 159, 101], ⟨areaIndex (0, 1, 7), true, ((mkRat (25877) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [54, 144, 13], ⟨areaIndex (3, 5, 7), false, ((mkRat (547597) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [153, 121, 138], ⟨areaIndex (0, 3, 5), false, ((mkRat (377273) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [13, 12, 133], ⟨areaIndex (0, 6, 7), true, ((mkRat (71777) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [147, 83, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (488169) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 9), [32, 160, 124], ⟨areaIndex (1, 5, 7), true, ((mkRat (24287) 62500))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [32, 158, 148], ⟨areaIndex (1, 6, 7), true, ((mkRat (383323) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [36, 147, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (404837) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [37, 130, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (289927) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [41, 131, 148], ⟨areaIndex (4, 6, 7), true, ((mkRat (35771) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [136, 131, 140], ⟨areaIndex (4, 6, 8), true, ((mkRat (90879) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 12, 155, 137, 125], ⟨areaIndex (0, 3, 5), true, ((mkRat (171729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 13, 175, 101, 54], ⟨areaIndex (0, 5, 9), true, ((mkRat (117437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [23, 155, 25, 6, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (61209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 7⟩), [168, 155, 25, 8, 48], ⟨areaIndex (3, 6, 7), true, ((mkRat (41633) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 9⟩), [83, 155, 25, 10, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (105633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [177, 175, 37, 6, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (44503) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [36, 1, 30, 6, 146], ⟨areaIndex (1, 3, 4), true, ((mkRat (80429) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [37, 2, 113, 12, 166], ⟨areaIndex (1, 5, 6), true, ((mkRat (12113) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 6, 7⟩), [169, 12, 182, 13, 163], ⟨areaIndex (5, 6, 7), true, ((mkRat (55381) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [172, 12, 37, 176, 166], ⟨areaIndex (5, 6, 9), true, ((mkRat (100417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 6, 7⟩), [37, 169, 113, 183, 165], ⟨areaIndex (1, 5, 6), true, ((mkRat (126981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 5, 7⟩), [185, 167, 170, 12, 162], ⟨areaIndex (5, 6, 7), true, ((mkRat (113287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [37, 170, 25, 186, 71], ⟨areaIndex (1, 5, 6), true, ((mkRat (27773) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [177, 186, 37, 173, 71], ⟨areaIndex (4, 5, 6), true, ((mkRat (141723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 108, 40, 8, 67], ⟨areaIndex (0, 7, 8), true, ((mkRat (32283) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [136, 32, 30, 46, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (18653) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [36, 106, 98, 25, 10, 142, 51], ⟨areaIndex (1, 6, 9), true, ((mkRat (14227) 100000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [6, 32, 36, 164, 10, 28, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (125727) 500000))⟩⟩,
    ⟨.relation (.six 1 9 4 6 7 8), [143, 30, 40, 191, 174, 32, 161], ⟨areaIndex (1, 8, 9), true, ((mkRat (48781) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [189, 36, 46, 6, 18, 171, 68], ⟨areaIndex (0, 7, 9), true, ((mkRat (97113) 500000))⟩⟩,
    ⟨.relation (.six 5 9 0 3 7 8), [8, 139, 38, 176, 189, 172, 55], ⟨areaIndex (5, 7, 9), true, ((mkRat (137767) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 46, 171, 18, 8, 136, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (7097) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [25, 180, 48], ⟨areaIndex (0, 1, 6), false, ((mkRat (317757) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [187, 2, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (105437) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [32, 159, 194], ⟨areaIndex (0, 1, 7), true, ((mkRat (533819) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [193, 159, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (87431) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [54, 175, 13], ⟨areaIndex (3, 5, 7), false, ((mkRat (545069) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [190, 192, 194], ⟨areaIndex (0, 4, 7), true, ((mkRat (107789) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [136, 192, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (472307) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 12, 186], ⟨areaIndex (0, 6, 7), true, ((mkRat (299287) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [176, 12, 184], ⟨areaIndex (0, 6, 9), true, ((mkRat (155427) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [37, 25, 187], ⟨areaIndex (1, 3, 5), true, ((mkRat (64973) 200000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [32, 160, 195], ⟨areaIndex (1, 5, 7), true, ((mkRat (199079) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 8, 9)), [193, 160, 139], ⟨areaIndex (1, 5, 8), true, ((mkRat (73809) 200000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [32, 191, 148], ⟨areaIndex (1, 6, 7), true, ((mkRat (391209) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 147, 190], ⟨areaIndex (3, 4, 7), true, ((mkRat (202551) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 196, 136], ⟨areaIndex (3, 4, 8), true, ((mkRat (447957) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [37, 178, 186], ⟨areaIndex (3, 5, 7), true, ((mkRat (372819) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [37, 179, 184], ⟨areaIndex (3, 5, 9), true, ((mkRat (5981) 20000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [190, 131, 148], ⟨areaIndex (4, 6, 7), true, ((mkRat (14319) 40000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [206, 154], ⟨areaIndex (1, 5, 9), true, ((mkRat (43379) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 8, 7, 3) false)) ⟨areaIndex (3, 5, 9), areaIndex (3, 5, 7), areaIndex (5, 7, 9), (mkRat (1023) 1000)⟩, [213, 201], ⟨areaIndex (5, 7, 9), true, ((mkRat (139711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [48, 25, 180, 198, 1, 51], ⟨areaIndex (0, 4, 6), false, ((mkRat (42213) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 7, false⟩, [48, 25, 180, 198, 199, 54], ⟨areaIndex (0, 6, 7), false, ((mkRat (462879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [48, 25, 180, 198, 6, 181], ⟨areaIndex (3, 4, 6), true, ((mkRat (123069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 7, false⟩, [48, 25, 180, 198, 8, 168], ⟨areaIndex (3, 6, 7), true, ((mkRat (167057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 9, false⟩, [48, 25, 180, 198, 10, 83], ⟨areaIndex (3, 6, 9), true, ((mkRat (52911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [48, 25, 180, 198, 192, 30, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (21851) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, false⟩, [197, 187, 12, 2, 199, 218], ⟨areaIndex (0, 5, 7), false, ((mkRat (107941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 6, 7, false⟩, [197, 187, 12, 2, 204, 209], ⟨areaIndex (5, 6, 7), true, ((mkRat (24529) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 32, 194, 159, 203, 29, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (16489) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [54, 212, 13, 175, 0, 199], ⟨areaIndex (0, 1, 5), true, ((mkRat (38581) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [54, 212, 13, 175, 54], ⟨areaIndex (0, 3, 5), false, ((mkRat (343979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [54, 212, 13, 175, 6, 202], ⟨areaIndex (0, 4, 5), true, ((mkRat (2167) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [54, 212, 13, 175, 10, 194], ⟨areaIndex (0, 5, 9), true, ((mkRat (120889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 8, 9, false⟩, [54, 212, 13, 175, 18, 196, 46], ⟨areaIndex (5, 8, 9), true, ((mkRat (271) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [54, 220, 204, 180, 54], ⟨areaIndex (0, 3, 6), false, ((mkRat (171727) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 3, false⟩, [54, 220, 204, 180, 48, 168], ⟨areaIndex (1, 3, 6), false, ((mkRat (52981) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 4, true⟩, [54, 220, 204, 180, 51, 210], ⟨areaIndex (3, 4, 6), false, ((mkRat (158613) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [54, 220, 204, 180, 18, 196, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (71281) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [153, 213, 229, 175, 1, 181, 30], ⟨areaIndex (1, 4, 5), true, ((mkRat (6473) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [153, 213, 229, 175, 189, 38, 46], ⟨areaIndex (5, 7, 8), true, ((mkRat (119357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [153, 221, 205, 180, 1, 181, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (4807) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [153, 221, 205, 180, 189, 38, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (51163) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [217, 188, 12, 228, 6, 180], ⟨areaIndex (0, 3, 5), true, ((mkRat (179901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 1, 8, false⟩, [217, 188, 12, 228, 50, 29, 157], ⟨areaIndex (1, 5, 8), false, ((mkRat (312351) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [57, 225, 18, 192, 8, 210, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (230063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [57, 225, 18, 192, 204, 214, 238], ⟨areaIndex (6, 7, 9), true, ((mkRat (33059) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 1, 3, false⟩, [218, 224, 13, 12, 48, 232, 168], ⟨areaIndex (1, 3, 5), false, ((mkRat (497397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 1, 7, false⟩, [218, 224, 13, 12, 49, 156], ⟨areaIndex (1, 5, 7), false, ((mkRat (41659) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 3, 4, true⟩, [218, 224, 13, 12, 51, 233, 210], ⟨areaIndex (3, 4, 5), false, ((mkRat (574221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [218, 224, 13, 12, 56, 161], ⟨areaIndex (4, 5, 7), false, ((mkRat (667443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 0, 7, false⟩, [243, 37, 187, 25, 199, 54, 223], ⟨areaIndex (0, 6, 7), false, ((mkRat (447531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 1, 8, false⟩, [243, 37, 187, 25, 62, 240], ⟨areaIndex (1, 6, 8), false, ((mkRat (126877) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [61, 241, 32, 83, 29, 211, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (33859) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 5, false⟩, [244, 216, 32, 215, 243, 201], ⟨areaIndex (3, 5, 9), false, ((mkRat (229513) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [245, 188, 37, 219, 6, 239], ⟨areaIndex (0, 3, 6), true, ((mkRat (182981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [68, 249, 196, 36, 0, 1, 200], ⟨areaIndex (0, 1, 9), true, ((mkRat (255441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [68, 249, 196, 36, 206, 235, 208], ⟨areaIndex (1, 5, 9), true, ((mkRat (36373) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 1, 3, false⟩, [201, 224, 220, 37, 243, 168], ⟨areaIndex (1, 3, 6), false, ((mkRat (217321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 1, 5, false⟩, [201, 224, 220, 37, 206, 207], ⟨areaIndex (1, 5, 6), true, ((mkRat (141031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 1, 7, false⟩, [201, 224, 220, 37, 61, 244], ⟨areaIndex (1, 6, 7), false, ((mkRat (611041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 4, true⟩, [201, 224, 220, 37, 245, 210], ⟨areaIndex (3, 4, 6), false, ((mkRat (69481) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [201, 224, 220, 37, 67, 246], ⟨areaIndex (4, 6, 7), false, ((mkRat (284801) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [25, 251, 198], ⟨areaIndex (0, 1, 3), true, ((mkRat (697729) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [48, 25, 251], ⟨areaIndex (0, 1, 6), false, ((mkRat (126109) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [255, 226, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (53367) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [260, 255, 12], ⟨areaIndex (0, 1, 5), false, ((mkRat (198257) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [32, 252, 194], ⟨areaIndex (0, 1, 7), true, ((mkRat (542667) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [54, 239, 13], ⟨areaIndex (3, 5, 7), false, ((mkRat (536897) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [57, 249, 18], ⟨areaIndex (0, 4, 9), false, ((mkRat (561741) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [13, 12, 224], ⟨areaIndex (0, 6, 7), true, ((mkRat (61729) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [37, 25, 255], ⟨areaIndex (1, 3, 5), true, ((mkRat (327031) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [241, 83, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (99879) 200000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 9), [32, 253, 216], ⟨areaIndex (1, 5, 7), true, ((mkRat (25911) 62500))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [32, 191, 242], ⟨areaIndex (1, 6, 7), true, ((mkRat (80113) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 196, 249], ⟨areaIndex (3, 4, 8), true, ((mkRat (22777) 50000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [37, 220, 224], ⟨areaIndex (3, 5, 7), true, ((mkRat (191351) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [264, 37, 224], ⟨areaIndex (3, 6, 7), false, ((mkRat (80313) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [37, 221, 184], ⟨areaIndex (3, 5, 9), true, ((mkRat (299239) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [249, 222, 234], ⟨areaIndex (4, 6, 8), true, ((mkRat (387253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [263, 12, 261, 13, 247], ⟨areaIndex (0, 1, 5), true, ((mkRat (20149) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 266, 251, 202, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (230827) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [8, 12, 251, 13, 247], ⟨areaIndex (0, 3, 5), true, ((mkRat (91121) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 13, 278, 194, 54], ⟨areaIndex (0, 5, 9), true, ((mkRat (123411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [181, 251, 25, 6, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (123951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 259, 181, 10, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (223) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 7⟩), [268, 251, 25, 8, 48], ⟨areaIndex (3, 6, 7), true, ((mkRat (171999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 9⟩), [281, 251, 25, 10, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (53603) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [280, 278, 37, 6, 245], ⟨areaIndex (0, 3, 6), true, ((mkRat (91881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [271, 8, 38, 6, 55], ⟨areaIndex (3, 4, 7), true, ((mkRat (8461) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 10, 196, 8, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (117749) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [36, 1, 30, 6, 265], ⟨areaIndex (1, 3, 4), true, ((mkRat (163029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [37, 276, 267, 12, 227], ⟨areaIndex (1, 5, 6), true, ((mkRat (142893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 6, 7⟩), [269, 12, 288, 13, 262], ⟨areaIndex (5, 6, 7), true, ((mkRat (130751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [274, 12, 37, 279, 227], ⟨areaIndex (5, 6, 9), true, ((mkRat (114269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 6, 7⟩), [37, 269, 267, 289, 264], ⟨areaIndex (1, 5, 6), true, ((mkRat (75727) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 5, 7⟩), [291, 266, 270, 12, 260], ⟨areaIndex (5, 6, 7), true, ((mkRat (26643) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [280, 12, 37, 277, 231], ⟨areaIndex (4, 5, 6), true, ((mkRat (158569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [37, 270, 25, 292, 273], ⟨areaIndex (1, 5, 6), true, ((mkRat (6181) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 202, 40, 8, 67], ⟨areaIndex (0, 7, 8), true, ((mkRat (164247) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [36, 261, 192, 25, 10, 237, 51], ⟨areaIndex (1, 6, 9), true, ((mkRat (9253) 62500))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [6, 32, 36, 263, 10, 28, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (127229) 500000))⟩⟩,
    ⟨.relation (.six 1 9 4 6 7 8), [238, 30, 40, 296, 275, 32, 258], ⟨areaIndex (1, 8, 9), true, ((mkRat (52053) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [295, 36, 46, 6, 18, 285, 68], ⟨areaIndex (0, 7, 9), true, ((mkRat (19703) 100000))⟩⟩,
    ⟨.relation (.six 5 7 0 3 8 9), [196, 13, 18, 272, 10, 236, 55], ⟨areaIndex (5, 7, 9), true, ((mkRat (147929) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 8 9), [196, 266, 18, 282, 10, 238, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (83271) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 4 6 8), [237, 46, 275, 32, 29, 301, 248], ⟨areaIndex (4, 7, 9), true, ((mkRat (98803) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 46, 285, 18, 8, 249, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (58663) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [267, 278, 276], ⟨areaIndex (0, 1, 3), true, ((mkRat (710763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [25, 284, 48], ⟨areaIndex (0, 1, 6), false, ((mkRat (157441) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [294, 276, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (89803) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [32, 252, 299], ⟨areaIndex (0, 1, 7), true, ((mkRat (545471) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [298, 252, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (452547) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [54, 278, 13], ⟨areaIndex (3, 5, 7), false, ((mkRat (133639) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [302, 297, 299], ⟨areaIndex (0, 4, 7), true, ((mkRat (550291) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 12, 292], ⟨areaIndex (0, 6, 7), true, ((mkRat (63843) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [279, 12, 290], ⟨areaIndex (0, 6, 9), true, ((mkRat (8267) 25000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [37, 25, 294], ⟨areaIndex (1, 3, 5), true, ((mkRat (13621) 40000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [286, 281, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (253449) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [32, 253, 300], ⟨areaIndex (1, 5, 7), true, ((mkRat (211397) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 8, 9)), [298, 253, 230], ⟨areaIndex (1, 5, 8), true, ((mkRat (394371) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [32, 296, 301], ⟨areaIndex (1, 6, 7), true, ((mkRat (40759) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 286, 302], ⟨areaIndex (3, 4, 7), true, ((mkRat (427301) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [37, 282, 292], ⟨areaIndex (3, 5, 7), true, ((mkRat (199107) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [37, 283, 290], ⟨areaIndex (3, 5, 9), true, ((mkRat (12579) 40000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [302, 222, 301], ⟨areaIndex (4, 6, 7), true, ((mkRat (1873) 5000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [313, 250], ⟨areaIndex (1, 5, 9), true, ((mkRat (187729) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 8, 7, 3) false)) ⟨areaIndex (3, 5, 9), areaIndex (3, 5, 7), areaIndex (5, 7, 9), (mkRat (1023) 1000)⟩, [320, 309], ⟨areaIndex (5, 7, 9), true, ((mkRat (150149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [48, 25, 284, 306, 1, 51], ⟨areaIndex (0, 4, 6), false, ((mkRat (334271) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [48, 25, 284, 306, 6, 287], ⟨areaIndex (3, 4, 6), true, ((mkRat (12453) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 7, false⟩, [48, 25, 284, 306, 8, 314], ⟨areaIndex (3, 6, 7), true, ((mkRat (3479) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 9, false⟩, [48, 25, 284, 306, 10, 281], ⟨areaIndex (3, 6, 9), true, ((mkRat (671) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [48, 25, 284, 306, 297, 30, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (109563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, false⟩, [305, 294, 12, 276, 307, 247], ⟨areaIndex (0, 5, 7), false, ((mkRat (4777) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 6, 7, false⟩, [305, 294, 12, 276, 311, 317], ⟨areaIndex (5, 6, 7), true, ((mkRat (34629) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [54, 319, 13, 278, 54], ⟨areaIndex (0, 3, 5), false, ((mkRat (39823) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [54, 319, 13, 278, 6, 310], ⟨areaIndex (0, 4, 5), true, ((mkRat (181) 800))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [54, 319, 13, 278, 10, 299], ⟨areaIndex (0, 5, 9), true, ((mkRat (62021) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [54, 326, 311, 284, 18, 303, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (148837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [153, 320, 333, 278, 1, 287, 30], ⟨areaIndex (1, 4, 5), true, ((mkRat (10419) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [153, 320, 333, 278, 295, 38, 46], ⟨areaIndex (5, 7, 8), true, ((mkRat (15233) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [153, 327, 312, 284, 1, 287, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (122833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [153, 327, 312, 284, 295, 38, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (51427) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [324, 293, 12, 332, 6, 284], ⟨areaIndex (0, 3, 5), true, ((mkRat (186237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [57, 249, 18, 297, 311, 321, 338], ⟨areaIndex (6, 7, 9), true, ((mkRat (171921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 1, true⟩, [247, 330, 13, 12, 306, 307], ⟨areaIndex (0, 1, 5), true, ((mkRat (10333) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 1, 3, false⟩, [247, 330, 13, 12, 48, 254, 314], ⟨areaIndex (1, 3, 5), false, ((mkRat (234793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 1, 6, false⟩, [247, 330, 13, 12, 305, 317], ⟨areaIndex (1, 5, 6), false, ((mkRat (141663) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 1, 7, false⟩, [247, 330, 13, 12, 49, 256], ⟨areaIndex (1, 5, 7), false, ((mkRat (32837) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 3, 4, true⟩, [247, 330, 13, 12, 51, 257, 318], ⟨areaIndex (3, 4, 5), false, ((mkRat (547199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [247, 330, 13, 12, 56, 258], ⟨areaIndex (4, 5, 7), false, ((mkRat (656969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 0, 7, false⟩, [342, 37, 294, 25, 307, 54, 329], ⟨areaIndex (0, 6, 7), false, ((mkRat (418857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 1, 7, false⟩, [342, 37, 294, 25, 61, 344], ⟨areaIndex (1, 6, 7), false, ((mkRat (3749) 6250))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [342, 37, 294, 25, 314, 319], ⟨areaIndex (3, 6, 7), true, ((mkRat (89627) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [61, 286, 32, 281, 48, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (193991) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 5, false⟩, [344, 323, 32, 322, 342, 309], ⟨areaIndex (3, 5, 9), false, ((mkRat (88801) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [348, 340, 32, 296, 29, 275, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (138621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [345, 293, 37, 325, 6, 339], ⟨areaIndex (0, 3, 6), true, ((mkRat (193939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [68, 352, 303, 36, 304, 1, 308], ⟨areaIndex (0, 1, 9), true, ((mkRat (131781) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [68, 352, 303, 36, 313, 335, 316], ⟨areaIndex (1, 5, 9), true, ((mkRat (94887) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 1, 5, false⟩, [309, 330, 349, 37, 313, 315], ⟨areaIndex (1, 5, 6), true, ((mkRat (80897) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 7, true⟩, [309, 330, 349, 37, 309], ⟨areaIndex (3, 6, 7), false, ((mkRat (947) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [309, 330, 349, 37, 67, 346], ⟨areaIndex (4, 6, 7), false, ((mkRat (562863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 3, 7, true⟩, [358, 340, 302, 328, 67, 357], ⟨areaIndex (3, 7, 9), false, ((mkRat (3943) 8000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [25, 353, 306], ⟨areaIndex (0, 1, 3), true, ((mkRat (367977) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [48, 25, 353], ⟨areaIndex (0, 1, 6), false, ((mkRat (619587) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [356, 341, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (230727) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [361, 356, 12], ⟨areaIndex (0, 1, 5), false, ((mkRat (364793) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [32, 354, 299], ⟨areaIndex (0, 1, 7), true, ((mkRat (69199) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [54, 339, 13], ⟨areaIndex (3, 5, 7), false, ((mkRat (530561) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [54, 353, 311], ⟨areaIndex (3, 6, 7), false, ((mkRat (74161) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [54, 349, 311], ⟨areaIndex (0, 3, 6), false, ((mkRat (311329) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [13, 12, 330], ⟨areaIndex (0, 6, 7), true, ((mkRat (81129) 250000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [347, 13, 12], ⟨areaIndex (5, 6, 7), false, ((mkRat (232857) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [333, 12, 290], ⟨areaIndex (0, 6, 9), true, ((mkRat (331311) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [37, 25, 356], ⟨areaIndex (1, 3, 5), true, ((mkRat (173897) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 9), [32, 355, 323], ⟨areaIndex (1, 5, 7), true, ((mkRat (432923) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [32, 296, 340], ⟨areaIndex (1, 6, 7), true, ((mkRat (412969) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 303, 352], ⟨areaIndex (3, 4, 8), true, ((mkRat (466273) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [37, 349, 330], ⟨areaIndex (3, 5, 7), true, ((mkRat (41077) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [352, 328, 334], ⟨areaIndex (4, 6, 8), true, ((mkRat (397021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [364, 12, 362, 13, 347], ⟨areaIndex (0, 1, 5), true, ((mkRat (225373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [8, 12, 353, 13, 347], ⟨areaIndex (0, 3, 5), true, ((mkRat (197151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 13, 378, 299, 54], ⟨areaIndex (0, 5, 9), true, ((mkRat (127669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 360, 287, 10, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (36703) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 9⟩), [380, 353, 25, 10, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (110457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [374, 8, 38, 6, 55], ⟨areaIndex (3, 4, 7), true, ((mkRat (430947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 10, 303, 8, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (241051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [375, 25, 37, 314, 342], ⟨areaIndex (3, 6, 7), true, ((mkRat (181741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [37, 377, 371, 12, 331], ⟨areaIndex (1, 5, 6), true, ((mkRat (167317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 6, 7⟩), [372, 12, 385, 13, 369], ⟨areaIndex (0, 1, 5), true, ((mkRat (239727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 6, 7⟩), [372, 12, 385, 13, 363], ⟨areaIndex (5, 6, 7), true, ((mkRat (2391) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [375, 12, 37, 13, 369], ⟨areaIndex (0, 3, 5), true, ((mkRat (201199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 6, 7⟩), [37, 372, 371, 387, 365], ⟨areaIndex (1, 5, 6), true, ((mkRat (35239) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 5, 7⟩), [389, 368, 373, 12, 361], ⟨areaIndex (5, 6, 7), true, ((mkRat (15427) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [37, 368, 384, 12, 369], ⟨areaIndex (0, 3, 6), true, ((mkRat (12637) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 9⟩), [37, 370, 381, 12, 367], ⟨areaIndex (5, 6, 9), true, ((mkRat (32991) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [37, 373, 25, 390, 343], ⟨areaIndex (3, 6, 7), true, ((mkRat (11637) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [37, 373, 25, 390, 366], ⟨areaIndex (1, 5, 6), true, ((mkRat (177833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [38, 299, 8, 46, 359], ⟨areaIndex (0, 7, 8), true, ((mkRat (168127) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 5 7), [371, 368, 372, 391, 314, 12, 365], ⟨areaIndex (0, 1, 6), true, ((mkRat (233281) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [36, 396, 297, 25, 10, 337, 51], ⟨areaIndex (1, 6, 9), true, ((mkRat (153919) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 4 6 7 8), [338, 30, 40, 397, 376, 32, 358], ⟨areaIndex (1, 8, 9), true, ((mkRat (13503) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [395, 36, 46, 6, 18, 382, 68], ⟨areaIndex (0, 7, 9), true, ((mkRat (99299) 500000))⟩⟩,
    ⟨.relation (.six 5 7 0 3 8 9), [303, 13, 18, 375, 10, 336, 55], ⟨areaIndex (5, 7, 9), true, ((mkRat (38321) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 8 9), [303, 368, 18, 393, 10, 338, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (43687) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 46, 382, 18, 8, 352, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (237847) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [371, 388, 386], ⟨areaIndex (0, 1, 3), true, ((mkRat (9859) 12500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [25, 391, 48], ⟨areaIndex (0, 1, 6), false, ((mkRat (305667) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [394, 404, 12], ⟨areaIndex (0, 1, 5), false, ((mkRat (340501) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [394, 386, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (3191) 6250))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [348, 404, 368], ⟨areaIndex (0, 1, 7), false, ((mkRat (443329) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [32, 354, 399], ⟨areaIndex (0, 1, 7), true, ((mkRat (13879) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [398, 354, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (232293) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [54, 388, 13], ⟨areaIndex (3, 5, 7), false, ((mkRat (515599) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [393, 391, 368], ⟨areaIndex (0, 3, 7), true, ((mkRat (7129) 10000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [381, 350, 391], ⟨areaIndex (0, 6, 9), false, ((mkRat (92663) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 12, 390], ⟨areaIndex (0, 6, 7), true, ((mkRat (34027) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [379, 12, 392], ⟨areaIndex (0, 6, 9), true, ((mkRat (352633) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [37, 25, 394], ⟨areaIndex (1, 3, 5), true, ((mkRat (363833) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [383, 380, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (258783) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [32, 355, 400], ⟨areaIndex (1, 5, 7), true, ((mkRat (218029) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [32, 397, 401], ⟨areaIndex (1, 6, 7), true, ((mkRat (421667) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [37, 393, 390], ⟨areaIndex (3, 5, 7), true, ((mkRat (216731) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [37, 381, 392], ⟨areaIndex (3, 5, 9), true, ((mkRat (335421) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (6, 7, 8, 9, 0) true)) ⟨areaIndex (0, 6, 7), areaIndex (0, 6, 9), areaIndex (6, 7, 9), (mkRat (1023) 1000)⟩, [413, 412], ⟨areaIndex (6, 7, 9), true, ((mkRat (93081) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 9, 8, 7, 6) false)) ⟨areaIndex (0, 6, 9), areaIndex (0, 6, 7), areaIndex (0, 7, 9), (mkRat (1023) 1000)⟩, [414, 347], ⟨areaIndex (0, 7, 9), true, ((mkRat (833) 4000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [415, 351], ⟨areaIndex (1, 5, 9), true, ((mkRat (205921) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 8, 7, 3) false)) ⟨areaIndex (3, 5, 9), areaIndex (3, 5, 7), areaIndex (5, 7, 9), (mkRat (1023) 1000)⟩, [420, 410], ⟨areaIndex (5, 7, 9), true, ((mkRat (83183) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 7, false⟩, [48, 25, 391, 406, 411, 416], ⟨areaIndex (3, 6, 7), true, ((mkRat (94287) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, false⟩, [404, 394, 12, 386, 408, 347], ⟨areaIndex (0, 5, 7), false, ((mkRat (148841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 6, 7, false⟩, [404, 394, 12, 386, 413, 418], ⟨areaIndex (5, 6, 7), true, ((mkRat (20391) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 3, false⟩, [54, 425, 413, 391, 48, 416], ⟨areaIndex (1, 3, 6), false, ((mkRat (85021) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 7, true⟩, [54, 425, 413, 391, 54], ⟨areaIndex (3, 6, 7), false, ((mkRat (33417) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 1, 3, false⟩, [347, 427, 13, 12, 48, 428, 416], ⟨areaIndex (1, 3, 5), false, ((mkRat (53351) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 1, 7, false⟩, [347, 427, 13, 12, 407, 348], ⟨areaIndex (1, 5, 7), false, ((mkRat (156527) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 3, 7, true⟩, [347, 427, 13, 12, 54, 429], ⟨areaIndex (3, 5, 7), false, ((mkRat (31847) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 0, 1, false⟩, [430, 37, 394, 25, 48, 405], ⟨areaIndex (0, 1, 6), false, ((mkRat (585663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 0, 7, false⟩, [430, 37, 394, 25, 408, 54, 426], ⟨areaIndex (0, 6, 7), false, ((mkRat (368359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 1, 5, true⟩, [430, 37, 394, 25, 430], ⟨areaIndex (1, 5, 6), false, ((mkRat (30101) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 1, 7, false⟩, [430, 37, 394, 25, 61, 431], ⟨areaIndex (1, 6, 7), false, ((mkRat (575319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [430, 37, 394, 25, 416, 419], ⟨areaIndex (3, 6, 7), true, ((mkRat (8289) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [436, 421, 32, 397, 29, 376, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (2221) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [68, 438, 402, 36, 403, 1, 409], ⟨areaIndex (0, 1, 9), true, ((mkRat (71039) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 1, 5, false⟩, [432, 427, 437, 37, 415, 417], ⟨areaIndex (1, 5, 6), true, ((mkRat (196063) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [440, 386, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (52879) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [433, 440, 12], ⟨areaIndex (0, 1, 5), false, ((mkRat (1483) 5000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [32, 439, 422], ⟨areaIndex (0, 1, 7), true, ((mkRat (292703) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [37, 25, 440], ⟨areaIndex (1, 3, 5), true, ((mkRat (382063) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 9), [32, 423, 424], ⟨areaIndex (1, 5, 7), true, ((mkRat (465287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [443, 12, 441, 13, 434], ⟨areaIndex (0, 1, 5), true, ((mkRat (140651) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [37, 446, 444, 12, 435], ⟨areaIndex (0, 3, 5), true, ((mkRat (256191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [444, 13, 445, 447, 442], ⟨areaIndex (3, 5, 7), true, ((mkRat (521693) 1000000))⟩⟩]⟩, .interval 448 432⟩

def bittt_node_rmmppppmppmStage0Input : Box := [((mkRat (432507) 1000000), (mkRat (907669) 1000000)), ((mkRat (432507) 1000000), (mkRat (907669) 1000000)), ((mkRat (51197) 500000), (mkRat (34883) 125000)), ((mkRat (51197) 500000), (mkRat (49521) 125000)), ((mkRat (121969) 500000), (mkRat (297039) 500000)), ((mkRat (91091) 500000), (mkRat (561939) 1000000)), ((mkRat (502371) 1000000), (mkRat (417227) 500000)), ((mkRat (242787) 1000000), (mkRat (558301) 1000000)), ((mkRat (668463) 1000000), 1), ((mkRat (190607) 250000), (mkRat (220119) 250000)), ((mkRat (532337) 1000000), (mkRat (880479) 1000000)), ((mkRat (878397) 1000000), 1), ((mkRat (336151) 1000000), (mkRat (693929) 1000000)), ((mkRat (728419) 1000000), (mkRat (86961) 100000))]

def bittt_node_rmmppppmppmStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmmppppmppmStage0SignData1 : List SignStep := (bittt_node_rmmppppmppmStage0.signs.drop 0).take 8
def bittt_node_rmmppppmppmStage0Facts1 : List SFact := bittt_node_rmmppppmppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppmStage0Facts0
theorem bittt_node_rmmppppmppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts0 bittt_node_rmmppppmppmStage0SignData1 = some bittt_node_rmmppppmppmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0SignData2 : List SignStep := (bittt_node_rmmppppmppmStage0.signs.drop 8).take 8
def bittt_node_rmmppppmppmStage0Facts2 : List SFact := bittt_node_rmmppppmppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppmStage0Facts1
theorem bittt_node_rmmppppmppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts1 bittt_node_rmmppppmppmStage0SignData2 = some bittt_node_rmmppppmppmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0SignData3 : List SignStep := (bittt_node_rmmppppmppmStage0.signs.drop 16).take 8
def bittt_node_rmmppppmppmStage0Facts3 : List SFact := bittt_node_rmmppppmppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppmStage0Facts2
theorem bittt_node_rmmppppmppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts2 bittt_node_rmmppppmppmStage0SignData3 = some bittt_node_rmmppppmppmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0SignData4 : List SignStep := (bittt_node_rmmppppmppmStage0.signs.drop 24).take 8
def bittt_node_rmmppppmppmStage0Facts4 : List SFact := bittt_node_rmmppppmppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppmStage0Facts3
theorem bittt_node_rmmppppmppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts3 bittt_node_rmmppppmppmStage0SignData4 = some bittt_node_rmmppppmppmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0SignData5 : List SignStep := (bittt_node_rmmppppmppmStage0.signs.drop 32).take 8
def bittt_node_rmmppppmppmStage0Facts5 : List SFact := bittt_node_rmmppppmppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppmStage0Facts4
theorem bittt_node_rmmppppmppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts4 bittt_node_rmmppppmppmStage0SignData5 = some bittt_node_rmmppppmppmStage0Facts5 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0SignData6 : List SignStep := (bittt_node_rmmppppmppmStage0.signs.drop 40).take 2
def bittt_node_rmmppppmppmStage0Facts6 : List SFact := bittt_node_rmmppppmppmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppmStage0Facts5
theorem bittt_node_rmmppppmppmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts5 bittt_node_rmmppppmppmStage0SignData6 = some bittt_node_rmmppppmppmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts0 bittt_node_rmmppppmppmStage0.signs = some bittt_node_rmmppppmppmStage0Facts6 := by
  let chunks := bittt_node_rmmppppmppmStage0SignData1 ++ (bittt_node_rmmppppmppmStage0SignData2 ++ (bittt_node_rmmppppmppmStage0SignData3 ++ (bittt_node_rmmppppmppmStage0SignData4 ++ (bittt_node_rmmppppmppmStage0SignData5 ++ (bittt_node_rmmppppmppmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmmppppmppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts0 steps = some bittt_node_rmmppppmppmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmmppppmppmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmppmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmppmStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmppmStage0Signs4_checked (replaySigns_compose bittt_node_rmmppppmppmStage0Signs5_checked (bittt_node_rmmppppmppmStage0Signs6_checked))))))

theorem bittt_node_rmmppppmppmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmppmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmppmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmppmStage0.area.seeds (56,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Seeds_checked : bittt_node_rmmppppmppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmppmStage0Seeds0_checked, bittt_node_rmmppppmppmStage0Seeds1_checked, bittt_node_rmmppppmppmStage0Seeds2_checked, bittt_node_rmmppppmppmStage0Seeds3_checked, bittt_node_rmmppppmppmStage0Seeds4_checked, bittt_node_rmmppppmppmStage0Seeds5_checked, bittt_node_rmmppppmppmStage0Seeds6_checked, bittt_node_rmmppppmppmStage0Seeds7_checked]

def bittt_node_rmmppppmppmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (52752446283) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (432507) 1000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (13897558957) 15625000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (9988955751) 31250000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (132873663403) 1000000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (26988004293) 62500000000))⟩,
    ⟨134, true, ((mkRat (15669638037) 100000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (907669) 1000000))⟩,
    ⟨34, false, ((mkRat (247378867191) 250000000000))⟩,
    ⟨37, false, ((mkRat (406014699789) 500000000000))⟩,
    ⟨38, false, ((mkRat (472745942611) 500000000000))⟩,
    ⟨39, false, ((mkRat (417595077253) 500000000000))⟩,
    ⟨47, false, ((mkRat (115241493421) 125000000000))⟩,
    ⟨48, false, ((mkRat (395268208791) 500000000000))⟩,
    ⟨67, false, ((mkRat (572422593723) 1000000000000))⟩,
    ⟨137, false, ((mkRat (389041) 500000))⟩,
    ⟨238, false, ((mkRat (27863550349) 50000000000))⟩,
    ⟨345, false, ((mkRat (158008544631) 250000000000))⟩,
    ⟨347, false, ((mkRat (174602767923) 250000000000))⟩,
    ⟨348, false, ((mkRat (69841376451) 100000000000))⟩,
    ⟨357, false, ((mkRat (147069558271) 250000000000))⟩,
    ⟨467, false, ((mkRat (63187208113) 100000000000))⟩,
    ⟨468, false, ((mkRat (117835215421) 200000000000))⟩,
    ⟨16, false, ((mkRat (721669) 1000000))⟩,
    ⟨36, false, ((mkRat (44003) 100000))⟩,
    ⟨379, false, ((mkRat (128103) 250000))⟩,
    ⟨17, true, ((mkRat (289411) 1000000))⟩,
    ⟨35, true, ((mkRat (10303) 100000))⟩,
    ⟨15, true, ((mkRat (58101) 500000))⟩,
    ⟨46, true, ((mkRat (171103) 500000))⟩,
    ⟨35, true, ((mkRat (127861) 1000000))⟩,
    ⟨59, true, ((mkRat (753) 8000))⟩,
    ⟨79, true, ((mkRat (5461) 40000))⟩,
    ⟨346, true, ((mkRat (107187) 1000000))⟩,
    ⟨139, true, ((mkRat (1401) 8000))⟩,
    ⟨36, true, ((mkRat (1907) 12500))⟩,
    ⟨367, true, ((mkRat (118191) 1000000))⟩,
    ⟨347, true, ((mkRat (11691) 40000))⟩,
    ⟨379, true, ((mkRat (5461) 40000))⟩,
    ⟨456, true, ((mkRat (47489) 500000))⟩,
    ⟨78, true, ((mkRat (30147) 200000))⟩,
    ⟨79, true, ((mkRat (44357) 250000))⟩,
    ⟨389, true, ((mkRat (169497) 1000000))⟩,
    ⟨49, true, ((mkRat (50123) 250000))⟩,
    ⟨249, true, ((mkRat (48037) 500000))⟩,
    ⟨679, true, ((mkRat (8119) 62500))⟩,
    ⟨389, true, ((mkRat (189213) 1000000))⟩,
    ⟨16, true, ((mkRat (151101) 500000))⟩,
    ⟨47, true, ((mkRat (11773) 25000))⟩,
    ⟨69, true, ((mkRat (2241) 8000))⟩,
    ⟨347, true, ((mkRat (12901) 40000))⟩,
    ⟨357, true, ((mkRat (304191) 1000000))⟩,
    ⟨467, true, ((mkRat (4936) 15625))⟩,
    ⟨46, false, ((mkRat (353091) 500000))⟩,
    ⟨346, true, ((mkRat (117469) 1000000))⟩,
    ⟨369, true, ((mkRat (50271) 500000))⟩,
    ⟨469, true, ((mkRat (104013) 1000000))⟩,
    ⟨67, false, ((mkRat (51783) 100000))⟩,
    ⟨367, true, ((mkRat (132113) 1000000))⟩,
    ⟨35, false, ((mkRat (414839) 1000000))⟩,
    ⟨45, true, ((mkRat (11001) 62500))⟩,
    ⟨36, false, ((mkRat (400917) 1000000))⟩,
    ⟨678, true, ((mkRat (1999) 20000))⟩,
    ⟨35, true, ((mkRat (3879) 25000))⟩,
    ⟨458, false, ((mkRat (636239) 1000000))⟩,
    ⟨379, true, ((mkRat (11919) 62500))⟩,
    ⟨679, true, ((mkRat (73209) 500000))⟩,
    ⟨457, false, ((mkRat (88033) 125000))⟩,
    ⟨26, true, ((mkRat (35739) 250000))⟩,
    ⟨36, true, ((mkRat (79857) 500000))⟩,
    ⟨468, false, ((mkRat (584091) 1000000))⟩,
    ⟨39, false, ((mkRat (834119) 1000000))⟩,
    ⟨467, false, ((mkRat (592003) 1000000))⟩,
    ⟨347, true, ((mkRat (5886) 15625))⟩,
    ⟨467, true, ((mkRat (343431) 1000000))⟩,
    ⟨17, true, ((mkRat (395507) 1000000))⟩,
    ⟨15, true, ((mkRat (77527) 500000))⟩,
    ⟨35, true, ((mkRat (156943) 1000000))⟩,
    ⟨45, true, ((mkRat (96441) 500000))⟩,
    ⟨46, true, ((mkRat (398221) 1000000))⟩,
    ⟨59, true, ((mkRat (56887) 500000))⟩,
    ⟨79, true, ((mkRat (178903) 1000000))⟩,
    ⟨346, true, ((mkRat (23741) 200000))⟩,
    ⟨36, true, ((mkRat (5011) 31250))⟩,
    ⟨367, true, ((mkRat (144299) 1000000))⟩,
    ⟨379, true, ((mkRat (207147) 1000000))⟩,
    ⟨156, true, ((mkRat (97307) 1000000))⟩,
    ⟨456, true, ((mkRat (11991) 100000))⟩,
    ⟨567, true, ((mkRat (98191) 1000000))⟩,
    ⟨78, true, ((mkRat (158427) 1000000))⟩,
    ⟨79, true, ((mkRat (94847) 500000))⟩,
    ⟨49, true, ((mkRat (213173) 1000000))⟩,
    ⟨389, true, ((mkRat (19773) 100000))⟩,
    ⟨16, true, ((mkRat (345361) 1000000))⟩,
    ⟨357, false, ((mkRat (562087) 1000000))⟩,
    ⟨46, true, ((mkRat (12681) 31250))⟩,
    ⟨47, true, ((mkRat (495867) 1000000))⟩,
    ⟨67, true, ((mkRat (284191) 1000000))⟩,
    ⟨69, true, ((mkRat (149887) 500000))⟩,
    ⟨135, true, ((mkRat (283307) 1000000))⟩,
    ⟨347, true, ((mkRat (393147) 1000000))⟩,
    ⟨357, true, ((mkRat (33549) 100000))⟩,
    ⟨46, false, ((mkRat (696889) 1000000))⟩,
    ⟨346, true, ((mkRat (23763) 200000))⟩,
    ⟨369, true, ((mkRat (20409) 200000))⟩,
    ⟨469, true, ((mkRat (3291) 31250))⟩,
    ⟨67, false, ((mkRat (25129) 50000))⟩,
    ⟨367, true, ((mkRat (147041) 1000000))⟩,
    ⟨35, false, ((mkRat (19177) 50000))⟩,
    ⟨45, true, ((mkRat (197703) 1000000))⟩,
    ⟨59, true, ((mkRat (7259) 62500))⟩,
    ⟨345, false, ((mkRat (304479) 500000))⟩,
    ⟨36, false, ((mkRat (190399) 500000))⟩,
    ⟨678, true, ((mkRat (25251) 250000))⟩,
    ⟨25, true, ((mkRat (98273) 1000000))⟩,
    ⟨35, true, ((mkRat (164187) 1000000))⟩,
    ⟨458, false, ((mkRat (78309) 125000))⟩,
    ⟨679, true, ((mkRat (151073) 1000000))⟩,
    ⟨457, false, ((mkRat (345141) 500000))⟩,
    ⟨26, true, ((mkRat (72939) 500000))⟩,
    ⟨36, true, ((mkRat (16787) 100000))⟩,
    ⟨468, false, ((mkRat (144429) 250000))⟩,
    ⟨467, false, ((mkRat (58073) 100000))⟩,
    ⟨69, true, ((mkRat (4721) 15625))⟩,
    ⟨467, true, ((mkRat (69877) 200000))⟩,
    ⟨17, true, ((mkRat (413003) 1000000))⟩,
    ⟨15, true, ((mkRat (40747) 250000))⟩,
    ⟨35, true, ((mkRat (2079) 12500))⟩,
    ⟨45, true, ((mkRat (203429) 1000000))⟩,
    ⟨46, true, ((mkRat (206897) 500000))⟩,
    ⟨59, true, ((mkRat (23667) 200000))⟩,
    ⟨346, true, ((mkRat (120113) 1000000))⟩,
    ⟨369, true, ((mkRat (12937) 125000))⟩,
    ⟨36, true, ((mkRat (168641) 1000000))⟩,
    ⟨367, true, ((mkRat (37811) 250000))⟩,
    ⟨379, true, ((mkRat (106699) 500000))⟩,
    ⟨156, true, ((mkRat (13527) 125000))⟩,
    ⟨456, true, ((mkRat (16299) 125000))⟩,
    ⟨567, true, ((mkRat (106343) 1000000))⟩,
    ⟨569, true, ((mkRat (99067) 1000000))⟩,
    ⟨78, true, ((mkRat (32077) 200000))⟩,
    ⟨79, true, ((mkRat (38429) 200000))⟩,
    ⟨49, true, ((mkRat (6727) 31250))⟩,
    ⟨389, true, ((mkRat (49847) 250000))⟩,
    ⟨16, true, ((mkRat (91051) 250000))⟩,
    ⟨357, false, ((mkRat (55271) 100000))⟩,
    ⟨46, true, ((mkRat (426821) 1000000))⟩,
    ⟨47, true, ((mkRat (500409) 1000000))⟩,
    ⟨67, true, ((mkRat (292343) 1000000))⟩,
    ⟨69, true, ((mkRat (155201) 500000))⟩,
    ⟨135, true, ((mkRat (36777) 125000))⟩,
    ⟨347, true, ((mkRat (199699) 500000))⟩,
    ⟨357, true, ((mkRat (350587) 1000000))⟩,
    ⟨359, true, ((mkRat (295563) 1000000))⟩,
    ⟨46, false, ((mkRat (687003) 1000000))⟩,
    ⟨346, true, ((mkRat (60123) 500000))⟩,
    ⟨369, true, ((mkRat (25911) 250000))⟩,
    ⟨469, true, ((mkRat (105527) 1000000))⟩,
    ⟨67, false, ((mkRat (122419) 250000))⟩,
    ⟨367, true, ((mkRat (152403) 1000000))⟩,
    ⟨35, false, ((mkRat (368443) 1000000))⟩,
    ⟨45, true, ((mkRat (204359) 1000000))⟩,
    ⟨59, true, ((mkRat (118837) 1000000))⟩,
    ⟨345, false, ((mkRat (591711) 1000000))⟩,
    ⟨36, false, ((mkRat (91821) 250000))⟩,
    ⟨145, true, ((mkRat (51037) 500000))⟩,
    ⟨678, true, ((mkRat (25343) 250000))⟩,
    ⟨25, true, ((mkRat (50971) 500000))⟩,
    ⟨35, true, ((mkRat (170569) 1000000))⟩,
    ⟨458, false, ((mkRat (124043) 200000))⟩,
    ⟨679, true, ((mkRat (76507) 500000))⟩,
    ⟨457, false, ((mkRat (170509) 250000))⟩,
    ⟨26, true, ((mkRat (148177) 1000000))⟩,
    ⟨36, true, ((mkRat (174457) 1000000))⟩,
    ⟨468, false, ((mkRat (35797) 62500))⟩,
    ⟨467, false, ((mkRat (28819) 50000))⟩,
    ⟨69, true, ((mkRat (38863) 125000))⟩,
    ⟨345, true, ((mkRat (171819) 500000))⟩,
    ⟨467, true, ((mkRat (351541) 1000000))⟩,
    ⟨17, true, ((mkRat (416189) 1000000))⟩,
    ⟨15, true, ((mkRat (166903) 1000000))⟩,
    ⟨25, true, ((mkRat (51313) 500000))⟩,
    ⟨35, true, ((mkRat (172299) 1000000))⟩,
    ⟨45, true, ((mkRat (52011) 250000))⟩,
    ⟨59, true, ((mkRat (30063) 250000))⟩,
    ⟨346, true, ((mkRat (97) 800))⟩,
    ⟨369, true, ((mkRat (104767) 1000000))⟩,
    ⟨36, true, ((mkRat (175101) 1000000))⟩,
    ⟨367, true, ((mkRat (31143) 200000))⟩,
    ⟨379, true, ((mkRat (42923) 200000))⟩,
    ⟨156, true, ((mkRat (14549) 125000))⟩,
    ⟨456, true, ((mkRat (34813) 250000))⟩,
    ⟨567, true, ((mkRat (28363) 250000))⟩,
    ⟨569, true, ((mkRat (26313) 250000))⟩,
    ⟨78, true, ((mkRat (16083) 100000))⟩,
    ⟨245, true, ((mkRat (63407) 500000))⟩,
    ⟨79, true, ((mkRat (48259) 250000))⟩,
    ⟨49, true, ((mkRat (43129) 200000))⟩,
    ⟨389, true, ((mkRat (200019) 1000000))⟩,
    ⟨16, false, ((mkRat (39973) 62500))⟩,
    ⟨16, true, ((mkRat (75259) 200000))⟩,
    ⟨24, true, ((mkRat (109371) 250000))⟩,
    ⟨357, false, ((mkRat (546731) 1000000))⟩,
    ⟨46, true, ((mkRat (55037) 125000))⟩,
    ⟨47, true, ((mkRat (501681) 1000000))⟩,
    ⟨67, true, ((mkRat (74863) 250000))⟩,
    ⟨69, true, ((mkRat (39813) 125000))⟩,
    ⟨135, true, ((mkRat (37799) 125000))⟩,
    ⟨347, true, ((mkRat (80123) 200000))⟩,
    ⟨357, true, ((mkRat (362167) 1000000))⟩,
    ⟨359, true, ((mkRat (303019) 1000000))⟩,
    ⟨46, false, ((mkRat (679299) 1000000))⟩,
    ⟨346, true, ((mkRat (121361) 1000000))⟩,
    ⟨369, true, ((mkRat (104891) 1000000))⟩,
    ⟨469, true, ((mkRat (52783) 500000))⟩,
    ⟨235, true, ((mkRat (60023) 500000))⟩,
    ⟨67, false, ((mkRat (14999) 31250))⟩,
    ⟨367, true, ((mkRat (19501) 125000))⟩,
    ⟨35, false, ((mkRat (356863) 1000000))⟩,
    ⟨45, true, ((mkRat (104157) 500000))⟩,
    ⟨59, true, ((mkRat (120441) 1000000))⟩,
    ⟨345, false, ((mkRat (581227) 1000000))⟩,
    ⟨36, false, ((mkRat (35657) 100000))⟩,
    ⟨367, false, ((mkRat (337477) 1000000))⟩,
    ⟨145, true, ((mkRat (102197) 1000000))⟩,
    ⟨678, true, ((mkRat (101529) 1000000))⟩,
    ⟨25, true, ((mkRat (52667) 500000))⟩,
    ⟨35, true, ((mkRat (87733) 500000))⟩,
    ⟨458, false, ((mkRat (307761) 500000))⟩,
    ⟨679, true, ((mkRat (9639) 62500))⟩,
    ⟨457, false, ((mkRat (676341) 1000000))⟩,
    ⟨26, true, ((mkRat (75347) 500000))⟩,
    ⟨36, true, ((mkRat (89477) 500000))⟩,
    ⟨468, false, ((mkRat (142339) 250000))⟩,
    ⟨467, false, ((mkRat (573313) 1000000))⟩,
    ⟨379, false, ((mkRat (255631) 500000))⟩,
    ⟨289, true, ((mkRat (118453) 1000000))⟩,
    ⟨24, true, ((mkRat (220231) 500000))⟩,
    ⟨69, true, ((mkRat (318693) 1000000))⟩,
    ⟨345, true, ((mkRat (353613) 1000000))⟩,
    ⟨467, true, ((mkRat (35279) 100000))⟩,
    ⟨17, true, ((mkRat (417081) 1000000))⟩,
    ⟨15, true, ((mkRat (84803) 500000))⟩,
    ⟨25, true, ((mkRat (106513) 1000000))⟩,
    ⟨35, true, ((mkRat (22081) 125000))⟩,
    ⟨45, true, ((mkRat (211001) 1000000))⟩,
    ⟨59, true, ((mkRat (4859) 40000))⟩,
    ⟨346, true, ((mkRat (61013) 500000))⟩,
    ⟨369, true, ((mkRat (52817) 500000))⟩,
    ⟨36, true, ((mkRat (179403) 1000000))⟩,
    ⟨367, true, ((mkRat (19777) 125000))⟩,
    ⟨379, true, ((mkRat (107539) 500000))⟩,
    ⟨156, true, ((mkRat (30751) 250000))⟩,
    ⟨456, true, ((mkRat (7357) 50000))⟩,
    ⟨567, true, ((mkRat (14921) 125000))⟩,
    ⟨569, true, ((mkRat (6917) 62500))⟩,
    ⟨78, true, ((mkRat (80677) 500000))⟩,
    ⟨245, true, ((mkRat (127463) 1000000))⟩,
    ⟨279, true, ((mkRat (41089) 250000))⟩,
    ⟨257, true, ((mkRat (96691) 500000))⟩,
    ⟨79, true, ((mkRat (48317) 250000))⟩,
    ⟨49, true, ((mkRat (215751) 1000000))⟩,
    ⟨389, true, ((mkRat (100071) 500000))⟩,
    ⟨16, true, ((mkRat (38561) 100000))⟩,
    ⟨24, true, ((mkRat (444977) 1000000))⟩,
    ⟨357, false, ((mkRat (271191) 500000))⟩,
    ⟨46, true, ((mkRat (451141) 1000000))⟩,
    ⟨47, true, ((mkRat (502019) 1000000))⟩,
    ⟨67, true, ((mkRat (38171) 125000))⟩,
    ⟨69, true, ((mkRat (325147) 1000000))⟩,
    ⟨135, true, ((mkRat (77251) 250000))⟩,
    ⟨247, true, ((mkRat (35343) 100000))⟩,
    ⟨347, true, ((mkRat (200539) 500000))⟩,
    ⟨357, true, ((mkRat (46323) 125000))⟩,
    ⟨359, true, ((mkRat (154653) 500000))⟩,
    ⟨46, false, ((mkRat (84271) 125000))⟩,
    ⟨346, true, ((mkRat (15263) 125000))⟩,
    ⟨369, true, ((mkRat (105721) 1000000))⟩,
    ⟨469, true, ((mkRat (105577) 1000000))⟩,
    ⟨67, false, ((mkRat (94717) 200000))⟩,
    ⟨367, true, ((mkRat (31671) 200000))⟩,
    ⟨35, false, ((mkRat (174223) 500000))⟩,
    ⟨45, true, ((mkRat (105537) 500000))⟩,
    ⟨59, true, ((mkRat (4861) 40000))⟩,
    ⟨345, false, ((mkRat (573681) 1000000))⟩,
    ⟨36, false, ((mkRat (348307) 1000000))⟩,
    ⟨367, false, ((mkRat (327259) 1000000))⟩,
    ⟨145, true, ((mkRat (2557) 25000))⟩,
    ⟨678, true, ((mkRat (101663) 1000000))⟩,
    ⟨25, true, ((mkRat (27141) 250000))⟩,
    ⟨35, true, ((mkRat (35773) 200000))⟩,
    ⟨458, false, ((mkRat (122447) 200000))⟩,
    ⟨679, true, ((mkRat (15517) 100000))⟩,
    ⟨457, false, ((mkRat (672429) 1000000))⟩,
    ⟨26, true, ((mkRat (38343) 250000))⟩,
    ⟨36, true, ((mkRat (91129) 500000))⟩,
    ⟨468, false, ((mkRat (566851) 1000000))⟩,
    ⟨467, false, ((mkRat (8923) 15625))⟩,
    ⟨379, false, ((mkRat (10177) 20000))⟩,
    ⟨24, true, ((mkRat (447101) 1000000))⟩,
    ⟨27, true, ((mkRat (197473) 500000))⟩,
    ⟨345, true, ((mkRat (90561) 250000))⟩,
    ⟨359, true, ((mkRat (309393) 1000000))⟩,
    ⟨467, true, ((mkRat (353747) 1000000))⟩,
    ⟨17, true, ((mkRat (208659) 500000))⟩,
    ⟨15, true, ((mkRat (42851) 250000))⟩,
    ⟨25, true, ((mkRat (21939) 200000))⟩,
    ⟨35, true, ((mkRat (179759) 1000000))⟩,
    ⟨45, true, ((mkRat (106499) 500000))⟩,
    ⟨59, true, ((mkRat (61133) 500000))⟩,
    ⟨346, true, ((mkRat (30649) 250000))⟩,
    ⟨369, true, ((mkRat (3321) 31250))⟩,
    ⟨36, true, ((mkRat (182603) 1000000))⟩,
    ⟨367, true, ((mkRat (159997) 1000000))⟩,
    ⟨379, true, ((mkRat (215169) 1000000))⟩,
    ⟨156, true, ((mkRat (6411) 50000))⟩,
    ⟨456, true, ((mkRat (153531) 1000000))⟩,
    ⟨569, true, ((mkRat (115209) 1000000))⟩,
    ⟨567, true, ((mkRat (24851) 200000))⟩,
    ⟨78, true, ((mkRat (162161) 1000000))⟩,
    ⟨245, true, ((mkRat (127927) 1000000))⟩,
    ⟨79, true, ((mkRat (193437) 1000000))⟩,
    ⟨49, true, ((mkRat (10789) 50000))⟩,
    ⟨289, true, ((mkRat (120593) 1000000))⟩,
    ⟨389, true, ((mkRat (50047) 250000))⟩,
    ⟨16, false, ((mkRat (316033) 500000))⟩,
    ⟨16, true, ((mkRat (24539) 62500))⟩,
    ⟨24, true, ((mkRat (22531) 50000))⟩,
    ⟨357, false, ((mkRat (539271) 1000000))⟩,
    ⟨46, true, ((mkRat (459529) 1000000))⟩,
    ⟨47, true, ((mkRat (502217) 1000000))⟩,
    ⟨67, true, ((mkRat (62051) 200000))⟩,
    ⟨69, true, ((mkRat (13219) 40000))⟩,
    ⟨135, true, ((mkRat (15711) 50000))⟩,
    ⟨347, true, ((mkRat (401169) 1000000))⟩,
    ⟨357, true, ((mkRat (94313) 250000))⟩,
    ⟨359, true, ((mkRat (314481) 1000000))⟩,
    ⟨46, false, ((mkRat (41897) 62500))⟩,
    ⟨346, true, ((mkRat (3833) 31250))⟩,
    ⟨369, true, ((mkRat (53169) 500000))⟩,
    ⟨469, true, ((mkRat (5279) 50000))⟩,
    ⟨235, true, ((mkRat (120367) 1000000))⟩,
    ⟨67, false, ((mkRat (234423) 500000))⟩,
    ⟨367, true, ((mkRat (20007) 125000))⟩,
    ⟨35, false, ((mkRat (170889) 500000))⟩,
    ⟨45, true, ((mkRat (213041) 1000000))⟩,
    ⟨59, true, ((mkRat (122303) 1000000))⟩,
    ⟨345, false, ((mkRat (568333) 1000000))⟩,
    ⟨36, false, ((mkRat (341719) 1000000))⟩,
    ⟨367, false, ((mkRat (79793) 250000))⟩,
    ⟨145, true, ((mkRat (102339) 1000000))⟩,
    ⟨678, true, ((mkRat (101817) 1000000))⟩,
    ⟨25, true, ((mkRat (55629) 500000))⟩,
    ⟨35, true, ((mkRat (181427) 1000000))⟩,
    ⟨458, false, ((mkRat (24391) 40000))⟩,
    ⟨679, true, ((mkRat (6239) 40000))⟩,
    ⟨457, false, ((mkRat (334731) 500000))⟩,
    ⟨26, true, ((mkRat (7773) 50000))⟩,
    ⟨36, true, ((mkRat (1847) 10000))⟩,
    ⟨468, false, ((mkRat (564999) 1000000))⟩,
    ⟨467, false, ((mkRat (911) 1600))⟩,
    ⟨379, false, ((mkRat (6337) 12500))⟩,
    ⟨24, true, ((mkRat (226113) 500000))⟩,
    ⟨345, true, ((mkRat (369187) 1000000))⟩,
    ⟨359, true, ((mkRat (314547) 1000000))⟩,
    ⟨17, true, ((mkRat (417457) 1000000))⟩,
    ⟨15, true, ((mkRat (10797) 62500))⟩,
    ⟨25, true, ((mkRat (7009) 62500))⟩,
    ⟨35, true, ((mkRat (182093) 1000000))⟩,
    ⟨45, true, ((mkRat (42897) 200000))⟩,
    ⟨59, true, ((mkRat (122859) 1000000))⟩,
    ⟨346, true, ((mkRat (61509) 500000))⟩,
    ⟨369, true, ((mkRat (106743) 1000000))⟩,
    ⟨36, true, ((mkRat (578) 3125))⟩,
    ⟨367, true, ((mkRat (32253) 200000))⟩,
    ⟨379, true, ((mkRat (107601) 500000))⟩,
    ⟨156, true, ((mkRat (33127) 250000))⟩,
    ⟨456, true, ((mkRat (7941) 50000))⟩,
    ⟨569, true, ((mkRat (5951) 50000))⟩,
    ⟨567, true, ((mkRat (5133) 40000))⟩,
    ⟨78, true, ((mkRat (162797) 1000000))⟩,
    ⟨245, true, ((mkRat (64137) 500000))⟩,
    ⟨279, true, ((mkRat (82963) 500000))⟩,
    ⟨257, true, ((mkRat (196521) 1000000))⟩,
    ⟨79, true, ((mkRat (96767) 500000))⟩,
    ⟨49, true, ((mkRat (53949) 250000))⟩,
    ⟨679, true, ((mkRat (78143) 500000))⟩,
    ⟨389, true, ((mkRat (100099) 500000))⟩,
    ⟨16, true, ((mkRat (19913) 50000))⟩,
    ⟨24, true, ((mkRat (454903) 1000000))⟩,
    ⟨357, false, ((mkRat (536937) 1000000))⟩,
    ⟨46, true, ((mkRat (93261) 200000))⟩,
    ⟨47, true, ((mkRat (50233) 100000))⟩,
    ⟨67, true, ((mkRat (12573) 40000))⟩,
    ⟨69, true, ((mkRat (334879) 1000000))⟩,
    ⟨135, true, ((mkRat (79627) 250000))⟩,
    ⟨247, true, ((mkRat (71) 200))⟩,
    ⟨347, true, ((mkRat (200601) 500000))⟩,
    ⟨357, true, ((mkRat (38259) 100000))⟩,
    ⟨359, true, ((mkRat (318763) 1000000))⟩,
    ⟨467, true, ((mkRat (177433) 500000))⟩,
    ⟨46, false, ((mkRat (667541) 1000000))⟩,
    ⟨346, true, ((mkRat (123063) 1000000))⟩,
    ⟨369, true, ((mkRat (106793) 1000000))⟩,
    ⟨469, true, ((mkRat (105581) 1000000))⟩,
    ⟨67, false, ((mkRat (465361) 1000000))⟩,
    ⟨367, true, ((mkRat (161303) 1000000))⟩,
    ⟨35, false, ((mkRat (8411) 25000))⟩,
    ⟨45, true, ((mkRat (21451) 100000))⟩,
    ⟨59, true, ((mkRat (122881) 1000000))⟩,
    ⟨345, false, ((mkRat (70541) 125000))⟩,
    ⟨36, false, ((mkRat (168201) 500000))⟩,
    ⟨367, false, ((mkRat (62549) 200000))⟩,
    ⟨689, true, ((mkRat (67247) 500000))⟩,
    ⟨145, true, ((mkRat (102383) 1000000))⟩,
    ⟨678, true, ((mkRat (6371) 62500))⟩,
    ⟨25, true, ((mkRat (113331) 1000000))⟩,
    ⟨35, true, ((mkRat (3667) 20000))⟩,
    ⟨458, false, ((mkRat (607927) 1000000))⟩,
    ⟨679, true, ((mkRat (39169) 250000))⟩,
    ⟨457, false, ((mkRat (20851) 31250))⟩,
    ⟨26, true, ((mkRat (78537) 500000))⟩,
    ⟨36, true, ((mkRat (186561) 1000000))⟩,
    ⟨468, false, ((mkRat (112717) 200000))⟩,
    ⟨467, false, ((mkRat (568077) 1000000))⟩,
    ⟨379, false, ((mkRat (50547) 100000))⟩,
    ⟨49, false, ((mkRat (581587) 1000000))⟩,
    ⟨24, true, ((mkRat (91223) 200000))⟩,
    ⟨27, true, ((mkRat (100713) 250000))⟩,
    ⟨345, true, ((mkRat (374883) 1000000))⟩,
    ⟨359, true, ((mkRat (318813) 1000000))⟩,
    ⟨17, true, ((mkRat (6524) 15625))⟩,
    ⟨15, true, ((mkRat (86879) 500000))⟩,
    ⟨25, true, ((mkRat (114019) 1000000))⟩,
    ⟨35, true, ((mkRat (36773) 200000))⟩,
    ⟨45, true, ((mkRat (107803) 500000))⟩,
    ⟨59, true, ((mkRat (123303) 1000000))⟩,
    ⟨346, true, ((mkRat (123339) 1000000))⟩,
    ⟨369, true, ((mkRat (53551) 500000))⟩,
    ⟨36, true, ((mkRat (186763) 1000000))⟩,
    ⟨367, true, ((mkRat (162227) 1000000))⟩,
    ⟨379, true, ((mkRat (21521) 100000))⟩,
    ⟨134, true, ((mkRat (157099) 1000000))⟩,
    ⟨156, true, ((mkRat (68037) 500000))⟩,
    ⟨456, true, ((mkRat (6529) 40000))⟩,
    ⟨569, true, ((mkRat (122211) 1000000))⟩,
    ⟨567, true, ((mkRat (26349) 200000))⟩,
    ⟨78, true, ((mkRat (81647) 500000))⟩,
    ⟨245, true, ((mkRat (64269) 500000))⟩,
    ⟨79, true, ((mkRat (38721) 200000))⟩,
    ⟨49, true, ((mkRat (107903) 500000))⟩,
    ⟨679, true, ((mkRat (157333) 1000000))⟩,
    ⟨289, true, ((mkRat (122459) 1000000))⟩,
    ⟨389, true, ((mkRat (200201) 1000000))⟩,
    ⟨16, true, ((mkRat (25177) 62500))⟩,
    ⟨24, true, ((mkRat (458163) 1000000))⟩,
    ⟨357, false, ((mkRat (107033) 200000))⟩,
    ⟨46, true, ((mkRat (471831) 1000000))⟩,
    ⟨47, false, ((mkRat (921293) 1000000))⟩,
    ⟨47, true, ((mkRat (502411) 1000000))⟩,
    ⟨67, true, ((mkRat (63549) 200000))⟩,
    ⟨69, true, ((mkRat (169257) 500000))⟩,
    ⟨135, true, ((mkRat (161037) 500000))⟩,
    ⟨347, true, ((mkRat (40121) 100000))⟩,
    ⟨357, true, ((mkRat (96743) 250000))⟩,
    ⟨359, true, ((mkRat (322313) 1000000))⟩,
    ⟨46, false, ((mkRat (66539) 100000))⟩,
    ⟨346, true, ((mkRat (123457) 1000000))⟩,
    ⟨369, true, ((mkRat (107141) 1000000))⟩,
    ⟨469, true, ((mkRat (52791) 500000))⟩,
    ⟨67, false, ((mkRat (462627) 1000000))⟩,
    ⟨367, true, ((mkRat (20289) 125000))⟩,
    ⟨35, false, ((mkRat (166029) 500000))⟩,
    ⟨45, true, ((mkRat (69) 320))⟩,
    ⟨59, true, ((mkRat (123319) 1000000))⟩,
    ⟨345, false, ((mkRat (140323) 250000))⟩,
    ⟨36, false, ((mkRat (331973) 1000000))⟩,
    ⟨367, false, ((mkRat (153761) 500000))⟩,
    ⟨689, true, ((mkRat (134947) 1000000))⟩,
    ⟨145, true, ((mkRat (25619) 250000))⟩,
    ⟨678, true, ((mkRat (102029) 1000000))⟩,
    ⟨25, true, ((mkRat (114937) 1000000))⟩,
    ⟨35, true, ((mkRat (184837) 1000000))⟩,
    ⟨458, false, ((mkRat (1213) 2000))⟩,
    ⟨457, false, ((mkRat (166271) 250000))⟩,
    ⟨26, true, ((mkRat (19791) 125000))⟩,
    ⟨36, true, ((mkRat (94013) 500000))⟩,
    ⟨468, false, ((mkRat (281239) 500000))⟩,
    ⟨467, false, ((mkRat (113387) 200000))⟩,
    ⟨379, false, ((mkRat (504223) 1000000))⟩,
    ⟨49, false, ((mkRat (72523) 125000))⟩,
    ⟨24, true, ((mkRat (4591) 10000))⟩,
    ⟨69, true, ((mkRat (33853) 100000))⟩,
    ⟨345, true, ((mkRat (189841) 500000))⟩,
    ⟨17, true, ((mkRat (417593) 1000000))⟩,
    ⟨15, true, ((mkRat (21817) 125000))⟩,
    ⟨25, true, ((mkRat (57737) 500000))⟩,
    ⟨35, true, ((mkRat (92623) 500000))⟩,
    ⟨45, true, ((mkRat (216479) 1000000))⟩,
    ⟨346, true, ((mkRat (30919) 250000))⟩,
    ⟨139, true, ((mkRat (175407) 1000000))⟩,
    ⟨369, true, ((mkRat (107443) 1000000))⟩,
    ⟨36, true, ((mkRat (47047) 250000))⟩,
    ⟨367, true, ((mkRat (163043) 1000000))⟩,
    ⟨379, true, ((mkRat (53803) 250000))⟩,
    ⟨134, true, ((mkRat (157479) 1000000))⟩,
    ⟨156, true, ((mkRat (69543) 500000))⟩,
    ⟨456, true, ((mkRat (166967) 1000000))⟩,
    ⟨567, true, ((mkRat (134689) 1000000))⟩,
    ⟨569, true, ((mkRat (15617) 125000))⟩,
    ⟨78, true, ((mkRat (163711) 1000000))⟩,
    ⟨245, true, ((mkRat (103) 800))⟩,
    ⟨279, true, ((mkRat (2614) 15625))⟩,
    ⟨79, true, ((mkRat (193661) 1000000))⟩,
    ⟨49, true, ((mkRat (53953) 250000))⟩,
    ⟨679, true, ((mkRat (158207) 1000000))⟩,
    ⟨389, true, ((mkRat (200341) 1000000))⟩,
    ⟨16, true, ((mkRat (203311) 500000))⟩,
    ⟨24, true, ((mkRat (460703) 1000000))⟩,
    ⟨357, false, ((mkRat (66723) 125000))⟩,
    ⟨46, true, ((mkRat (238223) 500000))⟩,
    ⟨47, false, ((mkRat (45729) 50000))⟩,
    ⟨47, true, ((mkRat (502473) 1000000))⟩,
    ⟨67, true, ((mkRat (320689) 1000000))⟩,
    ⟨135, true, ((mkRat (162543) 500000))⟩,
    ⟨247, true, ((mkRat (35637) 100000))⟩,
    ⟨347, true, ((mkRat (100303) 250000))⟩,
    ⟨357, true, ((mkRat (97683) 250000))⟩,
    ⟨359, true, ((mkRat (325379) 1000000))⟩,
    ⟨579, true, ((mkRat (155601) 1000000))⟩,
    ⟨459, true, ((mkRat (27397) 200000))⟩,
    ⟨46, false, ((mkRat (663691) 1000000))⟩,
    ⟨346, true, ((mkRat (61891) 500000))⟩,
    ⟨469, true, ((mkRat (105583) 1000000))⟩,
    ⟨67, false, ((mkRat (57557) 125000))⟩,
    ⟨367, true, ((mkRat (81559) 500000))⟩,
    ⟨35, false, ((mkRat (164149) 500000))⟩,
    ⟨45, true, ((mkRat (216493) 1000000))⟩,
    ⟨59, true, ((mkRat (123661) 1000000))⟩,
    ⟨345, false, ((mkRat (279463) 500000))⟩,
    ⟨36, false, ((mkRat (328223) 1000000))⟩,
    ⟨367, false, ((mkRat (303153) 1000000))⟩,
    ⟨689, true, ((mkRat (135391) 1000000))⟩,
    ⟨145, true, ((mkRat (102559) 1000000))⟩,
    ⟨25, true, ((mkRat (58101) 500000))⟩,
    ⟨35, true, ((mkRat (186019) 1000000))⟩,
    ⟨458, false, ((mkRat (605371) 1000000))⟩,
    ⟨457, false, ((mkRat (164911) 250000))⟩,
    ⟨26, true, ((mkRat (3983) 25000))⟩,
    ⟨36, true, ((mkRat (189191) 1000000))⟩,
    ⟨468, false, ((mkRat (561599) 1000000))⟩,
    ⟨467, false, ((mkRat (282441) 500000))⟩,
    ⟨379, false, ((mkRat (502797) 1000000))⟩,
    ⟨49, false, ((mkRat (144737) 250000))⟩,
    ⟨24, true, ((mkRat (92289) 200000))⟩,
    ⟨69, true, ((mkRat (341597) 1000000))⟩,
    ⟨345, true, ((mkRat (383749) 1000000))⟩,
    ⟨457, true, ((mkRat (192793) 500000))⟩,
    ⟨468, true, ((mkRat (166987) 500000))⟩,
    ⟨17, true, ((mkRat (104409) 250000))⟩,
    ⟨15, true, ((mkRat (87577) 500000))⟩,
    ⟨25, true, ((mkRat (116629) 1000000))⟩,
    ⟨35, true, ((mkRat (93173) 500000))⟩,
    ⟨45, true, ((mkRat (108587) 500000))⟩,
    ⟨59, true, ((mkRat (30981) 250000))⟩,
    ⟨346, true, ((mkRat (30989) 250000))⟩,
    ⟨139, true, ((mkRat (87837) 500000))⟩,
    ⟨369, true, ((mkRat (26931) 250000))⟩,
    ⟨36, true, ((mkRat (189321) 1000000))⟩,
    ⟨367, true, ((mkRat (163699) 1000000))⟩,
    ⟨379, true, ((mkRat (43063) 200000))⟩,
    ⟨134, true, ((mkRat (19727) 125000))⟩,
    ⟨156, true, ((mkRat (141707) 1000000))⟩,
    ⟨456, true, ((mkRat (42557) 250000))⟩,
    ⟨567, true, ((mkRat (4289) 31250))⟩,
    ⟨569, true, ((mkRat (7957) 62500))⟩,
    ⟨78, true, ((mkRat (82093) 500000))⟩,
    ⟨245, true, ((mkRat (3223) 25000))⟩,
    ⟨257, true, ((mkRat (204789) 1000000))⟩,
    ⟨79, true, ((mkRat (7749) 40000))⟩,
    ⟨49, true, ((mkRat (107909) 500000))⟩,
    ⟨389, true, ((mkRat (201811) 1000000))⟩,
    ⟨16, false, ((mkRat (156337) 250000))⟩,
    ⟨15, false, ((mkRat (390641) 1000000))⟩,
    ⟨16, true, ((mkRat (409861) 1000000))⟩,
    ⟨27, true, ((mkRat (207209) 500000))⟩,
    ⟨46, true, ((mkRat (240201) 500000))⟩,
    ⟨47, true, ((mkRat (502543) 1000000))⟩,
    ⟨48, true, ((mkRat (200909) 500000))⟩,
    ⟨67, true, ((mkRat (20203) 62500))⟩,
    ⟨69, true, ((mkRat (86059) 250000))⟩,
    ⟨135, true, ((mkRat (327707) 1000000))⟩,
    ⟨347, true, ((mkRat (80263) 200000))⟩,
    ⟨348, true, ((mkRat (387811) 1000000))⟩,
    ⟨357, true, ((mkRat (393947) 1000000))⟩,
    ⟨46, false, ((mkRat (33117) 50000))⟩,
    ⟨346, true, ((mkRat (124049) 1000000))⟩,
    ⟨369, true, ((mkRat (107749) 1000000))⟩,
    ⟨68, false, ((mkRat (284593) 500000))⟩,
    ⟨367, true, ((mkRat (20473) 125000))⟩,
    ⟨35, false, ((mkRat (325083) 1000000))⟩,
    ⟨45, true, ((mkRat (21719) 100000))⟩,
    ⟨345, false, ((mkRat (557019) 1000000))⟩,
    ⟨689, true, ((mkRat (68157) 500000))⟩,
    ⟨678, true, ((mkRat (20439) 200000))⟩,
    ⟨35, true, ((mkRat (23371) 125000))⟩,
    ⟨458, false, ((mkRat (120893) 200000))⟩,
    ⟨468, false, ((mkRat (140221) 250000))⟩]
theorem bittt_node_rmmppppmppmStage0Records_eq : bittt_node_rmmppppmppmStage0Records = bittt_node_rmmppppmppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmppmStage0Area0_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area1_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area2_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area3_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area4_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area5_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area6_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area7_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area8_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area9_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area10_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area11_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area12_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area13_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area14_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area15_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area16_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area17_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area18_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area19_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area20_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area21_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area22_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area23_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area24_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area25_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area26_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area27_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area28_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area29_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area30_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area31_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area32_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area33_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area34_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area35_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area36_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area37_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area38_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area39_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area40_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area41_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area42_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area43_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area44_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area45_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area46_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area47_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area48_checked :
    bittt_node_rmmppppmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records (576,9) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Area_checked :
    bittt_node_rmmppppmppmStage0.area.check .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 9)] bittt_node_rmmppppmppmStage0Records_eq (by decide +kernel) bittt_node_rmmppppmppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmppmStage0Area0_checked, bittt_node_rmmppppmppmStage0Area1_checked, bittt_node_rmmppppmppmStage0Area2_checked, bittt_node_rmmppppmppmStage0Area3_checked, bittt_node_rmmppppmppmStage0Area4_checked, bittt_node_rmmppppmppmStage0Area5_checked, bittt_node_rmmppppmppmStage0Area6_checked, bittt_node_rmmppppmppmStage0Area7_checked, bittt_node_rmmppppmppmStage0Area8_checked, bittt_node_rmmppppmppmStage0Area9_checked, bittt_node_rmmppppmppmStage0Area10_checked, bittt_node_rmmppppmppmStage0Area11_checked, bittt_node_rmmppppmppmStage0Area12_checked, bittt_node_rmmppppmppmStage0Area13_checked, bittt_node_rmmppppmppmStage0Area14_checked, bittt_node_rmmppppmppmStage0Area15_checked, bittt_node_rmmppppmppmStage0Area16_checked, bittt_node_rmmppppmppmStage0Area17_checked, bittt_node_rmmppppmppmStage0Area18_checked, bittt_node_rmmppppmppmStage0Area19_checked, bittt_node_rmmppppmppmStage0Area20_checked, bittt_node_rmmppppmppmStage0Area21_checked, bittt_node_rmmppppmppmStage0Area22_checked, bittt_node_rmmppppmppmStage0Area23_checked, bittt_node_rmmppppmppmStage0Area24_checked, bittt_node_rmmppppmppmStage0Area25_checked, bittt_node_rmmppppmppmStage0Area26_checked, bittt_node_rmmppppmppmStage0Area27_checked, bittt_node_rmmppppmppmStage0Area28_checked, bittt_node_rmmppppmppmStage0Area29_checked, bittt_node_rmmppppmppmStage0Area30_checked, bittt_node_rmmppppmppmStage0Area31_checked, bittt_node_rmmppppmppmStage0Area32_checked, bittt_node_rmmppppmppmStage0Area33_checked, bittt_node_rmmppppmppmStage0Area34_checked, bittt_node_rmmppppmppmStage0Area35_checked, bittt_node_rmmppppmppmStage0Area36_checked, bittt_node_rmmppppmppmStage0Area37_checked, bittt_node_rmmppppmppmStage0Area38_checked, bittt_node_rmmppppmppmStage0Area39_checked, bittt_node_rmmppppmppmStage0Area40_checked, bittt_node_rmmppppmppmStage0Area41_checked, bittt_node_rmmppppmppmStage0Area42_checked, bittt_node_rmmppppmppmStage0Area43_checked, bittt_node_rmmppppmppmStage0Area44_checked, bittt_node_rmmppppmppmStage0Area45_checked, bittt_node_rmmppppmppmStage0Area46_checked, bittt_node_rmmppppmppmStage0Area47_checked, bittt_node_rmmppppmppmStage0Area48_checked]

theorem bittt_node_rmmppppmppmStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Factors3_checked :
    (listSlice bittt_node_rmmppppmppmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Factors4_checked :
    (listSlice bittt_node_rmmppppmppmStage0.coordinate.factors (32,2)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Factors_checked : bittt_node_rmmppppmppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmppmStage0Factors0_checked, bittt_node_rmmppppmppmStage0Factors1_checked, bittt_node_rmmppppmppmStage0Factors2_checked, bittt_node_rmmppppmppmStage0Factors3_checked, bittt_node_rmmppppmppmStage0Factors4_checked]

def bittt_node_rmmppppmppmStage0CutData1 : List Cut := (bittt_node_rmmppppmppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmppmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (907669) 1000000)), ((mkRat (235337) 500000), (mkRat (907669) 1000000)), ((mkRat (5123) 50000), (mkRat (278963) 1000000)), ((mkRat (51197) 500000), (mkRat (49521) 125000)), ((mkRat (121969) 500000), (mkRat (297039) 500000)), ((mkRat (91091) 500000), (mkRat (561939) 1000000)), ((mkRat (502371) 1000000), (mkRat (417227) 500000)), ((mkRat (242787) 1000000), (mkRat (558301) 1000000)), ((mkRat (668463) 1000000), 1), ((mkRat (76249) 100000), (mkRat (220119) 250000)), ((mkRat (532337) 1000000), (mkRat (880479) 1000000)), ((mkRat (878397) 1000000), 1), ((mkRat (336151) 1000000), (mkRat (693929) 1000000)), ((mkRat (728419) 1000000), (mkRat (86961) 100000))]
theorem bittt_node_rmmppppmppmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0CutData1 = some bittt_node_rmmppppmppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0CutData2 : List Cut := (bittt_node_rmmppppmppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmppmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (907669) 1000000)), ((mkRat (235337) 500000), (mkRat (907669) 1000000)), ((mkRat (5123) 50000), (mkRat (278963) 1000000)), ((mkRat (5123) 50000), (mkRat (49521) 125000)), ((mkRat (121969) 500000), (mkRat (297039) 500000)), ((mkRat (91091) 500000), (mkRat (561939) 1000000)), ((mkRat (502371) 1000000), (mkRat (417227) 500000)), ((mkRat (242787) 1000000), (mkRat (558301) 1000000)), ((mkRat (669111) 1000000), 1), ((mkRat (76249) 100000), (mkRat (55029) 62500)), ((mkRat (267271) 500000), (mkRat (440233) 500000)), ((mkRat (878397) 1000000), 1), ((mkRat (336151) 1000000), (mkRat (693929) 1000000)), ((mkRat (728419) 1000000), (mkRat (86961) 100000))]
theorem bittt_node_rmmppppmppmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0CutBox1 bittt_node_rmmppppmppmStage0CutData2 = some bittt_node_rmmppppmppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0CutData3 : List Cut := (bittt_node_rmmppppmppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmppmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (226861) 250000)), ((mkRat (235337) 500000), (mkRat (907669) 1000000)), ((mkRat (5123) 50000), (mkRat (278963) 1000000)), ((mkRat (5123) 50000), (mkRat (49521) 125000)), ((mkRat (121969) 500000), (mkRat (123411) 250000)), ((mkRat (91091) 500000), (mkRat (561107) 1000000)), ((mkRat (502371) 1000000), (mkRat (394741) 500000)), ((mkRat (242787) 1000000), (mkRat (558301) 1000000)), ((mkRat (669111) 1000000), 1), ((mkRat (76249) 100000), (mkRat (55029) 62500)), ((mkRat (267271) 500000), (mkRat (440233) 500000)), ((mkRat (878397) 1000000), 1), ((mkRat (336151) 1000000), (mkRat (693929) 1000000)), ((mkRat (728419) 1000000), (mkRat (86961) 100000))]
theorem bittt_node_rmmppppmppmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0CutBox2 bittt_node_rmmppppmppmStage0CutData3 = some bittt_node_rmmppppmppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0CutData4 : List Cut := (bittt_node_rmmppppmppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmppmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (226861) 250000)), ((mkRat (235337) 500000), (mkRat (907669) 1000000)), ((mkRat (5123) 50000), (mkRat (278963) 1000000)), ((mkRat (5123) 50000), (mkRat (49521) 125000)), ((mkRat (121969) 500000), (mkRat (123411) 250000)), ((mkRat (91091) 500000), (mkRat (561107) 1000000)), ((mkRat (502371) 1000000), (mkRat (394741) 500000)), ((mkRat (242787) 1000000), (mkRat (558301) 1000000)), ((mkRat (669111) 1000000), 1), ((mkRat (76249) 100000), (mkRat (55029) 62500)), ((mkRat (135879) 250000), (mkRat (440233) 500000)), ((mkRat (879153) 1000000), 1), ((mkRat (168233) 500000), (mkRat (691787) 1000000)), ((mkRat (728419) 1000000), (mkRat (869467) 1000000))]
theorem bittt_node_rmmppppmppmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0CutBox3 bittt_node_rmmppppmppmStage0CutData4 = some bittt_node_rmmppppmppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0CutData5 : List Cut := (bittt_node_rmmppppmppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmppmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (226861) 250000)), ((mkRat (235337) 500000), (mkRat (907669) 1000000)), ((mkRat (5123) 50000), (mkRat (278963) 1000000)), ((mkRat (5123) 50000), (mkRat (49521) 125000)), ((mkRat (252157) 1000000), (mkRat (123411) 250000)), ((mkRat (12051) 62500), (mkRat (255291) 500000)), ((mkRat (502371) 1000000), (mkRat (394741) 500000)), ((mkRat (3916) 15625), (mkRat (249357) 500000)), ((mkRat (669111) 1000000), 1), ((mkRat (76249) 100000), (mkRat (55029) 62500)), ((mkRat (135879) 250000), (mkRat (440233) 500000)), ((mkRat (879153) 1000000), 1), ((mkRat (168233) 500000), (mkRat (691787) 1000000)), ((mkRat (728419) 1000000), (mkRat (869467) 1000000))]
theorem bittt_node_rmmppppmppmStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0CutBox4 bittt_node_rmmppppmppmStage0CutData5 = some bittt_node_rmmppppmppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0CutData6 : List Cut := (bittt_node_rmmppppmppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmppmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (226861) 250000)), ((mkRat (235337) 500000), (mkRat (907669) 1000000)), ((mkRat (5123) 50000), (mkRat (278963) 1000000)), ((mkRat (5123) 50000), (mkRat (49521) 125000)), ((mkRat (252157) 1000000), (mkRat (123411) 250000)), ((mkRat (53201) 250000), (mkRat (57849) 125000)), ((mkRat (3163) 6250), (mkRat (394741) 500000)), ((mkRat (3916) 15625), (mkRat (249357) 500000)), ((mkRat (669111) 1000000), 1), ((mkRat (76249) 100000), (mkRat (55029) 62500)), ((mkRat (135879) 250000), (mkRat (440233) 500000)), ((mkRat (879153) 1000000), 1), ((mkRat (168233) 500000), (mkRat (136543) 200000)), ((mkRat (364237) 500000), (mkRat (869467) 1000000))]
theorem bittt_node_rmmppppmppmStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0CutBox5 bittt_node_rmmppppmppmStage0CutData6 = some bittt_node_rmmppppmppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0CutData7 : List Cut := (bittt_node_rmmppppmppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmppmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (226861) 250000)), ((mkRat (235337) 500000), (mkRat (226861) 250000)), ((mkRat (5123) 50000), (mkRat (278963) 1000000)), ((mkRat (5123) 50000), (mkRat (396123) 1000000)), ((mkRat (252157) 1000000), (mkRat (123411) 250000)), ((mkRat (53201) 250000), (mkRat (210631) 500000)), ((mkRat (139399) 250000), (mkRat (394741) 500000)), ((mkRat (3916) 15625), (mkRat (116343) 250000)), ((mkRat (669111) 1000000), 1), ((mkRat (76249) 100000), (mkRat (55029) 62500)), ((mkRat (135879) 250000), (mkRat (440233) 500000)), ((mkRat (879153) 1000000), 1), ((mkRat (168233) 500000), (mkRat (136543) 200000)), ((mkRat (364237) 500000), (mkRat (869467) 1000000))]
theorem bittt_node_rmmppppmppmStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0CutBox6 bittt_node_rmmppppmppmStage0CutData7 = some bittt_node_rmmppppmppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0CutData8 : List Cut := (bittt_node_rmmppppmppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmppmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (226861) 250000)), ((mkRat (235337) 500000), (mkRat (226861) 250000)), ((mkRat (20497) 200000), (mkRat (11147) 40000)), ((mkRat (20497) 200000), (mkRat (396123) 1000000)), ((mkRat (252157) 1000000), (mkRat (123411) 250000)), ((mkRat (53201) 250000), (mkRat (210631) 500000)), ((mkRat (139399) 250000), (mkRat (394741) 500000)), ((mkRat (3916) 15625), (mkRat (116343) 250000)), ((mkRat (669161) 1000000), 1), ((mkRat (762573) 1000000), (mkRat (55029) 62500)), ((mkRat (135879) 250000), (mkRat (440233) 500000)), ((mkRat (879153) 1000000), 1), ((mkRat (168233) 500000), (mkRat (136543) 200000)), ((mkRat (364237) 500000), (mkRat (869467) 1000000))]
theorem bittt_node_rmmppppmppmStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0CutBox7 bittt_node_rmmppppmppmStage0CutData8 = some bittt_node_rmmppppmppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0CutData9 : List Cut := (bittt_node_rmmppppmppmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmppmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (906823) 1000000)), ((mkRat (235337) 500000), (mkRat (226861) 250000)), ((mkRat (20497) 200000), (mkRat (11147) 40000)), ((mkRat (20497) 200000), (mkRat (396123) 1000000)), ((mkRat (252157) 1000000), (mkRat (123407) 250000)), ((mkRat (53201) 250000), (mkRat (210631) 500000)), ((mkRat (139399) 250000), (mkRat (394741) 500000)), ((mkRat (3916) 15625), (mkRat (116343) 250000)), ((mkRat (136427) 200000), 1), ((mkRat (762573) 1000000), (mkRat (55029) 62500)), ((mkRat (274077) 500000), (mkRat (440233) 500000)), ((mkRat (879511) 1000000), 1), ((mkRat (168233) 500000), (mkRat (136543) 200000)), ((mkRat (364237) 500000), (mkRat (869467) 1000000))]
theorem bittt_node_rmmppppmppmStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0CutBox8 bittt_node_rmmppppmppmStage0CutData9 = some bittt_node_rmmppppmppmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0CutData10 : List Cut := (bittt_node_rmmppppmppmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmppmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (906823) 1000000)), ((mkRat (235337) 500000), (mkRat (226861) 250000)), ((mkRat (20497) 200000), (mkRat (11147) 40000)), ((mkRat (20497) 200000), (mkRat (396123) 1000000)), ((mkRat (135247) 500000), (mkRat (123407) 250000)), ((mkRat (53201) 250000), (mkRat (210631) 500000)), ((mkRat (139399) 250000), (mkRat (394741) 500000)), ((mkRat (257897) 1000000), (mkRat (463571) 1000000)), ((mkRat (136427) 200000), 1), ((mkRat (762573) 1000000), (mkRat (55029) 62500)), ((mkRat (274077) 500000), (mkRat (440233) 500000)), ((mkRat (879511) 1000000), 1), ((mkRat (336637) 1000000), (mkRat (136543) 200000)), ((mkRat (364237) 500000), (mkRat (108673) 125000))]
theorem bittt_node_rmmppppmppmStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0CutBox9 bittt_node_rmmppppmppmStage0CutData10 = some bittt_node_rmmppppmppmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0CutData11 : List Cut := (bittt_node_rmmppppmppmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmppmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (906823) 1000000)), ((mkRat (235337) 500000), (mkRat (226861) 250000)), ((mkRat (20497) 200000), (mkRat (11147) 40000)), ((mkRat (20497) 200000), (mkRat (396123) 1000000)), ((mkRat (135247) 500000), (mkRat (123407) 250000)), ((mkRat (214689) 1000000), (mkRat (204603) 500000)), ((mkRat (283469) 500000), (mkRat (394741) 500000)), ((mkRat (257897) 1000000), (mkRat (463571) 1000000)), ((mkRat (136427) 200000), 1), ((mkRat (762573) 1000000), (mkRat (55029) 62500)), ((mkRat (274077) 500000), (mkRat (440233) 500000)), ((mkRat (879511) 1000000), 1), ((mkRat (336637) 1000000), (mkRat (680767) 1000000)), ((mkRat (1457) 2000), (mkRat (108673) 125000))]
theorem bittt_node_rmmppppmppmStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0CutBox10 bittt_node_rmmppppmppmStage0CutData11 = some bittt_node_rmmppppmppmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0CutData12 : List Cut := (bittt_node_rmmppppmppmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmppmStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (906823) 1000000)), ((mkRat (235337) 500000), (mkRat (906823) 1000000)), ((mkRat (20511) 200000), (mkRat (136677) 500000)), ((mkRat (20497) 200000), (mkRat (198053) 500000)), ((mkRat (135247) 500000), (mkRat (123407) 250000)), ((mkRat (214689) 1000000), (mkRat (204603) 500000)), ((mkRat (283469) 500000), (mkRat (394741) 500000)), ((mkRat (257897) 1000000), (mkRat (463571) 1000000)), ((mkRat (136427) 200000), 1), ((mkRat (190989) 250000), (mkRat (55029) 62500)), ((mkRat (274077) 500000), (mkRat (440233) 500000)), ((mkRat (879511) 1000000), 1), ((mkRat (336637) 1000000), (mkRat (680767) 1000000)), ((mkRat (1457) 2000), (mkRat (108673) 125000))]
theorem bittt_node_rmmppppmppmStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0CutBox11 bittt_node_rmmppppmppmStage0CutData12 = some bittt_node_rmmppppmppmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0CutData13 : List Cut := (bittt_node_rmmppppmppmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmppmStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (453263) 500000)), ((mkRat (488857) 1000000), (mkRat (906823) 1000000)), ((mkRat (20511) 200000), (mkRat (136677) 500000)), ((mkRat (20511) 200000), (mkRat (198053) 500000)), ((mkRat (135247) 500000), (mkRat (123407) 250000)), ((mkRat (214689) 1000000), (mkRat (204603) 500000)), ((mkRat (283469) 500000), (mkRat (394741) 500000)), ((mkRat (257897) 1000000), (mkRat (463571) 1000000)), ((mkRat (136427) 200000), 1), ((mkRat (190989) 250000), (mkRat (880447) 1000000)), ((mkRat (274077) 500000), (mkRat (880449) 1000000)), ((mkRat (879511) 1000000), 1), ((mkRat (336637) 1000000), (mkRat (680767) 1000000)), ((mkRat (1457) 2000), (mkRat (108673) 125000))]
theorem bittt_node_rmmppppmppmStage0Cut13_checked : fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0CutBox12 bittt_node_rmmppppmppmStage0CutData13 = some bittt_node_rmmppppmppmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0CutData14 : List Cut := (bittt_node_rmmppppmppmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmppmStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (453263) 500000)), ((mkRat (488857) 1000000), (mkRat (906823) 1000000)), ((mkRat (20511) 200000), (mkRat (136677) 500000)), ((mkRat (20511) 200000), (mkRat (198053) 500000)), ((mkRat (135247) 500000), (mkRat (123393) 250000)), ((mkRat (214689) 1000000), (mkRat (204603) 500000)), ((mkRat (283469) 500000), (mkRat (197363) 250000)), ((mkRat (257897) 1000000), (mkRat (463571) 1000000)), ((mkRat (68889) 100000), 1), ((mkRat (190989) 250000), (mkRat (880447) 1000000)), ((mkRat (34537) 62500), (mkRat (880449) 1000000)), ((mkRat (880237) 1000000), 1), ((mkRat (336637) 1000000), (mkRat (680767) 1000000)), ((mkRat (1457) 2000), (mkRat (108673) 125000))]
theorem bittt_node_rmmppppmppmStage0Cut14_checked : fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0CutBox13 bittt_node_rmmppppmppmStage0CutData14 = some bittt_node_rmmppppmppmStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0CutData15 : List Cut := (bittt_node_rmmppppmppmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmmppppmppmStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (453263) 500000)), ((mkRat (488857) 1000000), (mkRat (906823) 1000000)), ((mkRat (20511) 200000), (mkRat (136677) 500000)), ((mkRat (20511) 200000), (mkRat (198053) 500000)), ((mkRat (273607) 1000000), (mkRat (123393) 250000)), ((mkRat (214689) 1000000), (mkRat (204603) 500000)), ((mkRat (283469) 500000), (mkRat (197363) 250000)), ((mkRat (131201) 500000), (mkRat (454557) 1000000)), ((mkRat (68889) 100000), 1), ((mkRat (190989) 250000), (mkRat (880447) 1000000)), ((mkRat (34537) 62500), (mkRat (880449) 1000000)), ((mkRat (880237) 1000000), 1), ((mkRat (168399) 500000), (mkRat (680767) 1000000)), ((mkRat (1457) 2000), (mkRat (434591) 500000))]
theorem bittt_node_rmmppppmppmStage0Cut15_checked : fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0CutBox14 bittt_node_rmmppppmppmStage0CutData15 = some bittt_node_rmmppppmppmStage0CutBox15 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0CutData16 : List Cut := (bittt_node_rmmppppmppmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmmppppmppmStage0CutBox16 : Box := [((mkRat (347) 500), (mkRat (453263) 500000)), ((mkRat (488857) 1000000), (mkRat (906823) 1000000)), ((mkRat (20511) 200000), (mkRat (136677) 500000)), ((mkRat (20511) 200000), (mkRat (198053) 500000)), ((mkRat (273607) 1000000), (mkRat (123393) 250000)), ((mkRat (215027) 1000000), (mkRat (405579) 1000000)), ((mkRat (143113) 250000), (mkRat (197363) 250000)), ((mkRat (131201) 500000), (mkRat (454557) 1000000)), ((mkRat (68889) 100000), 1), ((mkRat (190989) 250000), (mkRat (880447) 1000000)), ((mkRat (34537) 62500), (mkRat (880449) 1000000)), ((mkRat (880237) 1000000), 1), ((mkRat (168399) 500000), (mkRat (679503) 1000000)), ((mkRat (36427) 50000), (mkRat (434591) 500000))]
theorem bittt_node_rmmppppmppmStage0Cut16_checked : fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0CutBox15 bittt_node_rmmppppmppmStage0CutData16 = some bittt_node_rmmppppmppmStage0CutBox16 := by
  decide +kernel

def bittt_node_rmmppppmppmStage0CutData17 : List Cut := (bittt_node_rmmppppmppmStage0.coordinate.updates.drop 80).take 2
def bittt_node_rmmppppmppmStage0CutBox17 : Box := [((mkRat (347) 500), (mkRat (453263) 500000)), ((mkRat (488857) 1000000), (mkRat (453263) 500000)), ((mkRat (20511) 200000), (mkRat (136677) 500000)), ((mkRat (20511) 200000), (mkRat (396059) 1000000)), ((mkRat (273607) 1000000), (mkRat (123393) 250000)), ((mkRat (215027) 1000000), (mkRat (405579) 1000000)), ((mkRat (143113) 250000), (mkRat (197363) 250000)), ((mkRat (131201) 500000), (mkRat (454557) 1000000)), ((mkRat (68889) 100000), 1), ((mkRat (190989) 250000), (mkRat (880447) 1000000)), ((mkRat (34537) 62500), (mkRat (880449) 1000000)), ((mkRat (880237) 1000000), 1), ((mkRat (168399) 500000), (mkRat (679503) 1000000)), ((mkRat (36427) 50000), (mkRat (434591) 500000))]
theorem bittt_node_rmmppppmppmStage0Cut17_checked : fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0CutBox16 bittt_node_rmmppppmppmStage0CutData17 = some bittt_node_rmmppppmppmStage0CutBox17 := by
  decide +kernel

theorem bittt_node_rmmppppmppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0.coordinate.updates = some bittt_node_rmmppppmppmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmppmStage0CutData1 ++ (bittt_node_rmmppppmppmStage0CutData2 ++ (bittt_node_rmmppppmppmStage0CutData3 ++ (bittt_node_rmmppppmppmStage0CutData4 ++ (bittt_node_rmmppppmppmStage0CutData5 ++ (bittt_node_rmmppppmppmStage0CutData6 ++ (bittt_node_rmmppppmppmStage0CutData7 ++ (bittt_node_rmmppppmppmStage0CutData8 ++ (bittt_node_rmmppppmppmStage0CutData9 ++ (bittt_node_rmmppppmppmStage0CutData10 ++ (bittt_node_rmmppppmppmStage0CutData11 ++ (bittt_node_rmmppppmppmStage0CutData12 ++ (bittt_node_rmmppppmppmStage0CutData13 ++ (bittt_node_rmmppppmppmStage0CutData14 ++ (bittt_node_rmmppppmppmStage0CutData15 ++ (bittt_node_rmmppppmppmStage0CutData16 ++ (bittt_node_rmmppppmppmStage0CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmppmStage0CutBox17 = bittt_node_rmmppppmppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0Input updates = some bittt_node_rmmppppmppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmppmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmppmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmppmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmppmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmppmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmppmStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmppmStage0Cut14_checked (fastRefineBox_compose bittt_node_rmmppppmppmStage0Cut15_checked (fastRefineBox_compose bittt_node_rmmppppmppmStage0Cut16_checked (bittt_node_rmmppppmppmStage0Cut17_checked))))))))))))))))))

theorem bittt_node_rmmppppmppmStage0Coordinate_checked :
    bittt_node_rmmppppmppmStage0.coordinate.check .bittt bittt_node_rmmppppmppmStage0Input bittt_node_rmmppppmppmStage0Facts6 bittt_node_rmmppppmppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmppmStage0Factors_checked bittt_node_rmmppppmppmStage0Cuts_checked

theorem bittt_node_rmmppppmppmStage0_checked : bittt_node_rmmppppmppmStage0.check .bittt bittt_node_rmmppppmppmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmppmStage0Signs_checked bittt_node_rmmppppmppmStage0Area_checked (bittt_node_rmmppppmppmStage0Records_eq ▸ bittt_node_rmmppppmppmStage0Coordinate_checked)

def bittt_node_rmmppppmppmEndInput : Box := [((mkRat (347) 500), (mkRat (453263) 500000)), ((mkRat (488857) 1000000), (mkRat (453263) 500000)), ((mkRat (20511) 200000), (mkRat (136677) 500000)), ((mkRat (20511) 200000), (mkRat (396059) 1000000)), ((mkRat (273607) 1000000), (mkRat (123393) 250000)), ((mkRat (215027) 1000000), (mkRat (405579) 1000000)), ((mkRat (143113) 250000), (mkRat (197363) 250000)), ((mkRat (131201) 500000), (mkRat (454557) 1000000)), ((mkRat (68889) 100000), 1), ((mkRat (190989) 250000), (mkRat (880447) 1000000)), ((mkRat (34537) 62500), (mkRat (880449) 1000000)), ((mkRat (880237) 1000000), 1), ((mkRat (168399) 500000), (mkRat (679503) 1000000)), ((mkRat (36427) 50000), (mkRat (434591) 500000))]

def bittt_node_rmmppppmppmEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmmppppmppmEndSignData1 : List SignStep := (bittt_node_rmmppppmppmEnd.signs.drop 0).take 8
def bittt_node_rmmppppmppmEndFacts1 : List SFact := bittt_node_rmmppppmppmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppmEndFacts0
theorem bittt_node_rmmppppmppmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts0 bittt_node_rmmppppmppmEndSignData1 = some bittt_node_rmmppppmppmEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmppmEndSignData2 : List SignStep := (bittt_node_rmmppppmppmEnd.signs.drop 8).take 8
def bittt_node_rmmppppmppmEndFacts2 : List SFact := bittt_node_rmmppppmppmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppmEndFacts1
theorem bittt_node_rmmppppmppmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts1 bittt_node_rmmppppmppmEndSignData2 = some bittt_node_rmmppppmppmEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmppmEndSignData3 : List SignStep := (bittt_node_rmmppppmppmEnd.signs.drop 16).take 8
def bittt_node_rmmppppmppmEndFacts3 : List SFact := bittt_node_rmmppppmppmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppmEndFacts2
theorem bittt_node_rmmppppmppmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts2 bittt_node_rmmppppmppmEndSignData3 = some bittt_node_rmmppppmppmEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmppmEndSignData4 : List SignStep := (bittt_node_rmmppppmppmEnd.signs.drop 24).take 8
def bittt_node_rmmppppmppmEndFacts4 : List SFact := bittt_node_rmmppppmppmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppmEndFacts3
theorem bittt_node_rmmppppmppmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts3 bittt_node_rmmppppmppmEndSignData4 = some bittt_node_rmmppppmppmEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmppmEndSignData5 : List SignStep := (bittt_node_rmmppppmppmEnd.signs.drop 32).take 8
def bittt_node_rmmppppmppmEndFacts5 : List SFact := bittt_node_rmmppppmppmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppmEndFacts4
theorem bittt_node_rmmppppmppmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts4 bittt_node_rmmppppmppmEndSignData5 = some bittt_node_rmmppppmppmEndFacts5 := by
  decide +kernel

def bittt_node_rmmppppmppmEndSignData6 : List SignStep := (bittt_node_rmmppppmppmEnd.signs.drop 40).take 4
def bittt_node_rmmppppmppmEndFacts6 : List SFact := bittt_node_rmmppppmppmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmppmEndFacts5
theorem bittt_node_rmmppppmppmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts5 bittt_node_rmmppppmppmEndSignData6 = some bittt_node_rmmppppmppmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts0 bittt_node_rmmppppmppmEnd.signs = some bittt_node_rmmppppmppmEndFacts6 := by
  let chunks := bittt_node_rmmppppmppmEndSignData1 ++ (bittt_node_rmmppppmppmEndSignData2 ++ (bittt_node_rmmppppmppmEndSignData3 ++ (bittt_node_rmmppppmppmEndSignData4 ++ (bittt_node_rmmppppmppmEndSignData5 ++ (bittt_node_rmmppppmppmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmmppppmppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts0 steps = some bittt_node_rmmppppmppmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmmppppmppmEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmppmEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmppmEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmppmEndSigns4_checked (replaySigns_compose bittt_node_rmmppppmppmEndSigns5_checked (bittt_node_rmmppppmppmEndSigns6_checked))))))

theorem bittt_node_rmmppppmppmEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndSeeds2_checked :
    (listSlice bittt_node_rmmppppmppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndSeeds3_checked :
    (listSlice bittt_node_rmmppppmppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndSeeds4_checked :
    (listSlice bittt_node_rmmppppmppmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndSeeds5_checked :
    (listSlice bittt_node_rmmppppmppmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndSeeds6_checked :
    (listSlice bittt_node_rmmppppmppmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndSeeds7_checked :
    (listSlice bittt_node_rmmppppmppmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndSeeds8_checked :
    (listSlice bittt_node_rmmppppmppmEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndSeeds9_checked :
    (listSlice bittt_node_rmmppppmppmEnd.area.seeds (72,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndSeeds_checked : bittt_node_rmmppppmppmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmppmEndSeeds0_checked, bittt_node_rmmppppmppmEndSeeds1_checked, bittt_node_rmmppppmppmEndSeeds2_checked, bittt_node_rmmppppmppmEndSeeds3_checked, bittt_node_rmmppppmppmEndSeeds4_checked, bittt_node_rmmppppmppmEndSeeds5_checked, bittt_node_rmmppppmppmEndSeeds6_checked, bittt_node_rmmppppmppmEndSeeds7_checked, bittt_node_rmmppppmppmEndSeeds8_checked, bittt_node_rmmppppmppmEndSeeds9_checked]

def bittt_node_rmmppppmppmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (94941629) 500000000))⟩,
    ⟨16, true, ((mkRat (49660211) 125000000))⟩,
    ⟨17, true, ((mkRat (23904483) 50000000))⟩,
    ⟨19, true, ((mkRat (58434453) 250000000))⟩,
    ⟨34, true, ((mkRat (445867844057) 500000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨46, true, ((mkRat (392420609137) 1000000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (3095333027) 6250000000))⟩,
    ⟨128, true, ((mkRat (474542109109) 1000000000000))⟩,
    ⟨134, true, ((mkRat (7920447723) 50000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (99861059043) 1000000000000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (205447347169) 250000000000))⟩,
    ⟨13, false, ((mkRat (453263) 500000))⟩,
    ⟨17, false, ((mkRat (453263) 500000))⟩,
    ⟨18, false, ((mkRat (399074955087) 500000000000))⟩,
    ⟨34, false, ((mkRat (39579298879) 40000000000))⟩,
    ⟨35, false, ((mkRat (75503846823) 200000000000))⟩,
    ⟨36, false, ((mkRat (19792459257) 50000000000))⟩,
    ⟨37, false, ((mkRat (16195957721) 20000000000))⟩,
    ⟨38, false, ((mkRat (11791611593) 12500000000))⟩,
    ⟨47, false, ((mkRat (46082624621) 50000000000))⟩,
    ⟨48, false, ((mkRat (158035258893) 200000000000))⟩,
    ⟨67, false, ((mkRat (8036008301) 15625000000))⟩,
    ⟨134, false, ((mkRat (108049423051) 200000000000))⟩,
    ⟨135, false, ((mkRat (129564677149) 250000000000))⟩,
    ⟨137, false, ((mkRat (194473) 250000))⟩,
    ⟨138, false, ((mkRat (165347431761) 200000000000))⟩,
    ⟨167, false, ((mkRat (157298756073) 250000000000))⟩,
    ⟨168, false, ((mkRat (160227891981) 250000000000))⟩,
    ⟨189, false, ((mkRat (3440991549) 15625000000))⟩,
    ⟨345, false, ((mkRat (583971313733) 1000000000000))⟩,
    ⟨347, false, ((mkRat (34905764297) 50000000000))⟩,
    ⟨348, false, ((mkRat (69811708083) 100000000000))⟩,
    ⟨357, false, ((mkRat (141263825889) 250000000000))⟩,
    ⟨359, false, ((mkRat (520825547827) 1000000000000))⟩,
    ⟨367, false, ((mkRat (20786635551) 62500000000))⟩,
    ⟨368, false, ((mkRat (364590946163) 1000000000000))⟩,
    ⟨467, false, ((mkRat (605776041069) 1000000000000))⟩,
    ⟨18, true, ((mkRat (419737) 1000000))⟩,
    ⟨49, false, ((mkRat (604177) 1000000))⟩,
    ⟨379, false, ((mkRat (128029) 250000))⟩,
    ⟨35, true, ((mkRat (14231) 100000))⟩,
    ⟨58, true, ((mkRat (24011) 250000))⟩,
    ⟨59, true, ((mkRat (24011) 250000))⟩,
    ⟨79, true, ((mkRat (68419) 500000))⟩,
    ⟨346, true, ((mkRat (107733) 1000000))⟩,
    ⟨137, true, ((mkRat (76697) 250000))⟩,
    ⟨139, true, ((mkRat (44083) 250000))⟩,
    ⟨36, true, ((mkRat (150073) 1000000))⟩,
    ⟨369, true, ((mkRat (25097) 250000))⟩,
    ⟨36, true, ((mkRat (84133) 500000))⟩,
    ⟨367, true, ((mkRat (61503) 500000))⟩,
    ⟨347, true, ((mkRat (293171) 1000000))⟩,
    ⟨49, true, ((mkRat (33903) 200000))⟩,
    ⟨156, true, ((mkRat (115507) 1000000))⟩,
    ⟨456, true, ((mkRat (23501) 200000))⟩,
    ⟨78, true, ((mkRat (150879) 1000000))⟩,
    ⟨379, true, ((mkRat (18743) 125000))⟩,
    ⟨567, true, ((mkRat (19629) 200000))⟩,
    ⟨568, true, ((mkRat (19229) 200000))⟩,
    ⟨159, true, ((mkRat (16359) 125000))⟩,
    ⟨169, true, ((mkRat (7707) 62500))⟩,
    ⟨49, true, ((mkRat (123369) 500000))⟩,
    ⟨137, true, ((mkRat (317681) 1000000))⟩,
    ⟨389, true, ((mkRat (21873) 125000))⟩,
    ⟨79, true, ((mkRat (177947) 1000000))⟩,
    ⟨679, true, ((mkRat (132299) 1000000))⟩,
    ⟨389, true, ((mkRat (23699) 125000))⟩,
    ⟨689, true, ((mkRat (9877) 100000))⟩,
    ⟨16, false, ((mkRat (32263) 50000))⟩,
    ⟨16, true, ((mkRat (39839) 100000))⟩,
    ⟨17, true, ((mkRat (126171) 250000))⟩,
    ⟨47, true, ((mkRat (103537) 200000))⟩,
    ⟨48, true, ((mkRat (216369) 500000))⟩,
    ⟨67, true, ((mkRat (56829) 200000))⟩,
    ⟨68, true, ((mkRat (285189) 1000000))⟩,
    ⟨69, true, ((mkRat (70511) 250000))⟩,
    ⟨135, true, ((mkRat (301507) 1000000))⟩,
    ⟨137, true, ((mkRat (104819) 250000))⟩,
    ⟨138, true, ((mkRat (114731) 250000))⟩,
    ⟨158, true, ((mkRat (39609) 125000))⟩,
    ⟨167, true, ((mkRat (348611) 1000000))⟩,
    ⟨168, true, ((mkRat (157541) 500000))⟩,
    ⟨347, true, ((mkRat (41993) 125000))⟩,
    ⟨357, true, ((mkRat (314151) 1000000))⟩,
    ⟨359, true, ((mkRat (71597) 250000))⟩,
    ⟨467, true, ((mkRat (318299) 1000000))⟩,
    ⟨159, true, ((mkRat (37001) 250000))⟩,
    ⟨579, true, ((mkRat (128201) 1000000))⟩,
    ⟨46, false, ((mkRat (343523) 500000))⟩,
    ⟨67, false, ((mkRat (120683) 250000))⟩,
    ⟨346, true, ((mkRat (24177) 200000))⟩,
    ⟨367, true, ((mkRat (149021) 1000000))⟩,
    ⟨368, true, ((mkRat (7819) 50000))⟩,
    ⟨369, true, ((mkRat (103927) 1000000))⟩,
    ⟨469, true, ((mkRat (108771) 1000000))⟩,
    ⟨35, true, ((mkRat (149541) 1000000))⟩,
    ⟨567, true, ((mkRat (25277) 250000))⟩,
    ⟨568, true, ((mkRat (96463) 1000000))⟩,
    ⟨39, false, ((mkRat (394293) 500000))⟩,
    ⟨489, true, ((mkRat (127853) 1000000))⟩,
    ⟨45, true, ((mkRat (24751) 125000))⟩,
    ⟨59, true, ((mkRat (112561) 1000000))⟩,
    ⟨589, true, ((mkRat (26023) 250000))⟩,
    ⟨689, true, ((mkRat (31723) 250000))⟩,
    ⟨145, true, ((mkRat (1599) 15625))⟩,
    ⟨146, true, ((mkRat (58197) 500000))⟩,
    ⟨678, true, ((mkRat (100627) 1000000))⟩,
    ⟨35, true, ((mkRat (169201) 1000000))⟩,
    ⟨158, false, ((mkRat (316103) 500000))⟩,
    ⟨49, false, ((mkRat (142331) 250000))⟩,
    ⟨379, true, ((mkRat (218837) 1000000))⟩,
    ⟨679, true, ((mkRat (155939) 1000000))⟩,
    ⟨157, false, ((mkRat (169613) 250000))⟩,
    ⟨357, false, ((mkRat (140463) 250000))⟩,
    ⟨358, false, ((mkRat (632181) 1000000))⟩,
    ⟨457, false, ((mkRat (683239) 1000000))⟩,
    ⟨39, false, ((mkRat (388111) 500000))⟩,
    ⟨359, false, ((mkRat (238299) 500000))⟩,
    ⟨36, true, ((mkRat (88519) 500000))⟩,
    ⟨167, false, ((mkRat (123723) 200000))⟩,
    ⟨168, false, ((mkRat (639997) 1000000))⟩,
    ⟨169, true, ((mkRat (8399) 62500))⟩,
    ⟨19, true, ((mkRat (246593) 1000000))⟩,
    ⟨159, true, ((mkRat (167391) 1000000))⟩,
    ⟨467, false, ((mkRat (115611) 200000))⟩,
    ⟨16, false, ((mkRat (79561) 125000))⟩,
    ⟨15, false, ((mkRat (427981) 1000000))⟩,
    ⟨17, true, ((mkRat (25877) 50000))⟩,
    ⟨357, false, ((mkRat (547597) 1000000))⟩,
    ⟨35, false, ((mkRat (377273) 1000000))⟩,
    ⟨67, true, ((mkRat (71777) 250000))⟩,
    ⟨137, true, ((mkRat (488169) 1000000))⟩,
    ⟨157, true, ((mkRat (24287) 62500))⟩,
    ⟨167, true, ((mkRat (383323) 1000000))⟩,
    ⟨347, true, ((mkRat (404837) 1000000))⟩,
    ⟨359, true, ((mkRat (289927) 1000000))⟩,
    ⟨467, true, ((mkRat (35771) 100000))⟩,
    ⟨468, true, ((mkRat (90879) 250000))⟩,
    ⟨35, true, ((mkRat (171729) 1000000))⟩,
    ⟨59, true, ((mkRat (117437) 1000000))⟩,
    ⟨346, true, ((mkRat (61209) 500000))⟩,
    ⟨367, true, ((mkRat (41633) 250000))⟩,
    ⟨369, true, ((mkRat (105633) 1000000))⟩,
    ⟨36, true, ((mkRat (44503) 250000))⟩,
    ⟨134, true, ((mkRat (80429) 500000))⟩,
    ⟨156, true, ((mkRat (12113) 100000))⟩,
    ⟨567, true, ((mkRat (55381) 500000))⟩,
    ⟨569, true, ((mkRat (100417) 1000000))⟩,
    ⟨156, true, ((mkRat (126981) 1000000))⟩,
    ⟨567, true, ((mkRat (113287) 1000000))⟩,
    ⟨156, true, ((mkRat (27773) 200000))⟩,
    ⟨456, true, ((mkRat (141723) 1000000))⟩,
    ⟨78, true, ((mkRat (32283) 200000))⟩,
    ⟨479, true, ((mkRat (18653) 200000))⟩,
    ⟨169, true, ((mkRat (14227) 100000))⟩,
    ⟨49, true, ((mkRat (125727) 500000))⟩,
    ⟨189, true, ((mkRat (48781) 500000))⟩,
    ⟨79, true, ((mkRat (97113) 500000))⟩,
    ⟨579, true, ((mkRat (137767) 1000000))⟩,
    ⟨389, true, ((mkRat (7097) 31250))⟩,
    ⟨16, false, ((mkRat (317757) 500000))⟩,
    ⟨16, true, ((mkRat (105437) 250000))⟩,
    ⟨17, true, ((mkRat (533819) 1000000))⟩,
    ⟨18, true, ((mkRat (87431) 200000))⟩,
    ⟨357, false, ((mkRat (545069) 1000000))⟩,
    ⟨47, true, ((mkRat (107789) 200000))⟩,
    ⟨48, true, ((mkRat (472307) 1000000))⟩,
    ⟨67, true, ((mkRat (299287) 1000000))⟩,
    ⟨69, true, ((mkRat (155427) 500000))⟩,
    ⟨135, true, ((mkRat (64973) 200000))⟩,
    ⟨157, true, ((mkRat (199079) 500000))⟩,
    ⟨158, true, ((mkRat (73809) 200000))⟩,
    ⟨167, true, ((mkRat (391209) 1000000))⟩,
    ⟨347, true, ((mkRat (202551) 500000))⟩,
    ⟨348, true, ((mkRat (447957) 1000000))⟩,
    ⟨357, true, ((mkRat (372819) 1000000))⟩,
    ⟨359, true, ((mkRat (5981) 20000))⟩,
    ⟨467, true, ((mkRat (14319) 40000))⟩,
    ⟨159, true, ((mkRat (43379) 250000))⟩,
    ⟨579, true, ((mkRat (139711) 1000000))⟩,
    ⟨46, false, ((mkRat (42213) 62500))⟩,
    ⟨67, false, ((mkRat (462879) 1000000))⟩,
    ⟨346, true, ((mkRat (123069) 1000000))⟩,
    ⟨367, true, ((mkRat (167057) 1000000))⟩,
    ⟨369, true, ((mkRat (52911) 500000))⟩,
    ⟨469, true, ((mkRat (21851) 200000))⟩,
    ⟨57, false, ((mkRat (107941) 500000))⟩,
    ⟨567, true, ((mkRat (24529) 200000))⟩,
    ⟨489, true, ((mkRat (16489) 125000))⟩,
    ⟨15, true, ((mkRat (38581) 200000))⟩,
    ⟨35, false, ((mkRat (343979) 1000000))⟩,
    ⟨45, true, ((mkRat (2167) 10000))⟩,
    ⟨59, true, ((mkRat (120889) 1000000))⟩,
    ⟨589, true, ((mkRat (271) 2500))⟩,
    ⟨36, false, ((mkRat (171727) 500000))⟩,
    ⟨136, false, ((mkRat (52981) 200000))⟩,
    ⟨346, false, ((mkRat (158613) 500000))⟩,
    ⟨689, true, ((mkRat (71281) 500000))⟩,
    ⟨145, true, ((mkRat (6473) 62500))⟩,
    ⟨578, true, ((mkRat (119357) 1000000))⟩,
    ⟨146, true, ((mkRat (4807) 40000))⟩,
    ⟨678, true, ((mkRat (51163) 500000))⟩,
    ⟨35, true, ((mkRat (179901) 1000000))⟩,
    ⟨158, false, ((mkRat (312351) 500000))⟩,
    ⟨379, true, ((mkRat (230063) 1000000))⟩,
    ⟨679, true, ((mkRat (33059) 200000))⟩,
    ⟨135, false, ((mkRat (497397) 1000000))⟩,
    ⟨157, false, ((mkRat (41659) 62500))⟩,
    ⟨345, false, ((mkRat (574221) 1000000))⟩,
    ⟨457, false, ((mkRat (667443) 1000000))⟩,
    ⟨67, false, ((mkRat (447531) 1000000))⟩,
    ⟨168, false, ((mkRat (126877) 200000))⟩,
    ⟨489, true, ((mkRat (33859) 250000))⟩,
    ⟨359, false, ((mkRat (229513) 500000))⟩,
    ⟨36, true, ((mkRat (182981) 1000000))⟩,
    ⟨19, true, ((mkRat (255441) 1000000))⟩,
    ⟨159, true, ((mkRat (36373) 200000))⟩,
    ⟨136, false, ((mkRat (217321) 1000000))⟩,
    ⟨156, true, ((mkRat (141031) 1000000))⟩,
    ⟨167, false, ((mkRat (611041) 1000000))⟩,
    ⟨346, false, ((mkRat (69481) 250000))⟩,
    ⟨467, false, ((mkRat (284801) 500000))⟩,
    ⟨13, true, ((mkRat (697729) 1000000))⟩,
    ⟨16, false, ((mkRat (126109) 200000))⟩,
    ⟨16, true, ((mkRat (53367) 125000))⟩,
    ⟨15, false, ((mkRat (198257) 500000))⟩,
    ⟨17, true, ((mkRat (542667) 1000000))⟩,
    ⟨357, false, ((mkRat (536897) 1000000))⟩,
    ⟨49, false, ((mkRat (561741) 1000000))⟩,
    ⟨67, true, ((mkRat (61729) 200000))⟩,
    ⟨135, true, ((mkRat (327031) 1000000))⟩,
    ⟨137, true, ((mkRat (99879) 200000))⟩,
    ⟨157, true, ((mkRat (25911) 62500))⟩,
    ⟨167, true, ((mkRat (80113) 200000))⟩,
    ⟨348, true, ((mkRat (22777) 50000))⟩,
    ⟨357, true, ((mkRat (191351) 500000))⟩,
    ⟨367, false, ((mkRat (80313) 250000))⟩,
    ⟨359, true, ((mkRat (299239) 1000000))⟩,
    ⟨468, true, ((mkRat (387253) 1000000))⟩,
    ⟨15, true, ((mkRat (20149) 100000))⟩,
    ⟨46, true, ((mkRat (230827) 500000))⟩,
    ⟨35, true, ((mkRat (91121) 500000))⟩,
    ⟨59, true, ((mkRat (123411) 1000000))⟩,
    ⟨346, true, ((mkRat (123951) 1000000))⟩,
    ⟨139, true, ((mkRat (223) 1250))⟩,
    ⟨367, true, ((mkRat (171999) 1000000))⟩,
    ⟨369, true, ((mkRat (53603) 500000))⟩,
    ⟨36, true, ((mkRat (91881) 500000))⟩,
    ⟨347, true, ((mkRat (8461) 20000))⟩,
    ⟨379, true, ((mkRat (117749) 500000))⟩,
    ⟨134, true, ((mkRat (163029) 1000000))⟩,
    ⟨156, true, ((mkRat (142893) 1000000))⟩,
    ⟨567, true, ((mkRat (130751) 1000000))⟩,
    ⟨569, true, ((mkRat (114269) 1000000))⟩,
    ⟨156, true, ((mkRat (75727) 500000))⟩,
    ⟨567, true, ((mkRat (26643) 200000))⟩,
    ⟨456, true, ((mkRat (158569) 1000000))⟩,
    ⟨156, true, ((mkRat (6181) 40000))⟩,
    ⟨78, true, ((mkRat (164247) 1000000))⟩,
    ⟨169, true, ((mkRat (9253) 62500))⟩,
    ⟨49, true, ((mkRat (127229) 500000))⟩,
    ⟨189, true, ((mkRat (52053) 500000))⟩,
    ⟨79, true, ((mkRat (19703) 100000))⟩,
    ⟨579, true, ((mkRat (147929) 1000000))⟩,
    ⟨679, true, ((mkRat (83271) 500000))⟩,
    ⟨479, true, ((mkRat (98803) 1000000))⟩,
    ⟨389, true, ((mkRat (58663) 250000))⟩,
    ⟨13, true, ((mkRat (710763) 1000000))⟩,
    ⟨16, false, ((mkRat (157441) 250000))⟩,
    ⟨16, true, ((mkRat (89803) 200000))⟩,
    ⟨17, true, ((mkRat (545471) 1000000))⟩,
    ⟨18, true, ((mkRat (452547) 1000000))⟩,
    ⟨357, false, ((mkRat (133639) 250000))⟩,
    ⟨47, true, ((mkRat (550291) 1000000))⟩,
    ⟨67, true, ((mkRat (63843) 200000))⟩,
    ⟨69, true, ((mkRat (8267) 25000))⟩,
    ⟨135, true, ((mkRat (13621) 40000))⟩,
    ⟨137, true, ((mkRat (253449) 500000))⟩,
    ⟨157, true, ((mkRat (211397) 500000))⟩,
    ⟨158, true, ((mkRat (394371) 1000000))⟩,
    ⟨167, true, ((mkRat (40759) 100000))⟩,
    ⟨347, true, ((mkRat (427301) 1000000))⟩,
    ⟨357, true, ((mkRat (199107) 500000))⟩,
    ⟨359, true, ((mkRat (12579) 40000))⟩,
    ⟨467, true, ((mkRat (1873) 5000))⟩,
    ⟨159, true, ((mkRat (187729) 1000000))⟩,
    ⟨579, true, ((mkRat (150149) 1000000))⟩,
    ⟨46, false, ((mkRat (334271) 500000))⟩,
    ⟨346, true, ((mkRat (12453) 100000))⟩,
    ⟨367, true, ((mkRat (3479) 20000))⟩,
    ⟨369, true, ((mkRat (671) 6250))⟩,
    ⟨469, true, ((mkRat (109563) 1000000))⟩,
    ⟨57, false, ((mkRat (4777) 25000))⟩,
    ⟨567, true, ((mkRat (34629) 250000))⟩,
    ⟨35, false, ((mkRat (39823) 125000))⟩,
    ⟨45, true, ((mkRat (181) 800))⟩,
    ⟨59, true, ((mkRat (62021) 500000))⟩,
    ⟨689, true, ((mkRat (148837) 1000000))⟩,
    ⟨145, true, ((mkRat (10419) 100000))⟩,
    ⟨578, true, ((mkRat (15233) 125000))⟩,
    ⟨146, true, ((mkRat (122833) 1000000))⟩,
    ⟨678, true, ((mkRat (51427) 500000))⟩,
    ⟨35, true, ((mkRat (186237) 1000000))⟩,
    ⟨679, true, ((mkRat (171921) 1000000))⟩,
    ⟨15, true, ((mkRat (10333) 50000))⟩,
    ⟨135, false, ((mkRat (234793) 500000))⟩,
    ⟨156, false, ((mkRat (141663) 500000))⟩,
    ⟨157, false, ((mkRat (32837) 50000))⟩,
    ⟨345, false, ((mkRat (547199) 1000000))⟩,
    ⟨457, false, ((mkRat (656969) 1000000))⟩,
    ⟨67, false, ((mkRat (418857) 1000000))⟩,
    ⟨167, false, ((mkRat (3749) 6250))⟩,
    ⟨367, true, ((mkRat (89627) 500000))⟩,
    ⟨39, false, ((mkRat (193991) 250000))⟩,
    ⟨359, false, ((mkRat (88801) 200000))⟩,
    ⟨489, true, ((mkRat (138621) 1000000))⟩,
    ⟨36, true, ((mkRat (193939) 1000000))⟩,
    ⟨19, true, ((mkRat (131781) 500000))⟩,
    ⟨159, true, ((mkRat (94887) 500000))⟩,
    ⟨156, true, ((mkRat (80897) 500000))⟩,
    ⟨367, false, ((mkRat (947) 3125))⟩,
    ⟨467, false, ((mkRat (562863) 1000000))⟩,
    ⟨379, false, ((mkRat (3943) 8000))⟩,
    ⟨13, true, ((mkRat (367977) 500000))⟩,
    ⟨16, false, ((mkRat (619587) 1000000))⟩,
    ⟨16, true, ((mkRat (230727) 500000))⟩,
    ⟨15, false, ((mkRat (364793) 1000000))⟩,
    ⟨17, true, ((mkRat (69199) 125000))⟩,
    ⟨357, false, ((mkRat (530561) 1000000))⟩,
    ⟨367, false, ((mkRat (74161) 250000))⟩,
    ⟨36, false, ((mkRat (311329) 1000000))⟩,
    ⟨67, true, ((mkRat (81129) 250000))⟩,
    ⟨567, false, ((mkRat (232857) 1000000))⟩,
    ⟨69, true, ((mkRat (331311) 1000000))⟩,
    ⟨135, true, ((mkRat (173897) 500000))⟩,
    ⟨157, true, ((mkRat (432923) 1000000))⟩,
    ⟨167, true, ((mkRat (412969) 1000000))⟩,
    ⟨348, true, ((mkRat (466273) 1000000))⟩,
    ⟨357, true, ((mkRat (41077) 100000))⟩,
    ⟨468, true, ((mkRat (397021) 1000000))⟩,
    ⟨15, true, ((mkRat (225373) 1000000))⟩,
    ⟨35, true, ((mkRat (197151) 1000000))⟩,
    ⟨59, true, ((mkRat (127669) 1000000))⟩,
    ⟨139, true, ((mkRat (36703) 200000))⟩,
    ⟨369, true, ((mkRat (110457) 1000000))⟩,
    ⟨347, true, ((mkRat (430947) 1000000))⟩,
    ⟨379, true, ((mkRat (241051) 1000000))⟩,
    ⟨367, true, ((mkRat (181741) 1000000))⟩,
    ⟨156, true, ((mkRat (167317) 1000000))⟩,
    ⟨15, true, ((mkRat (239727) 1000000))⟩,
    ⟨567, true, ((mkRat (2391) 15625))⟩,
    ⟨35, true, ((mkRat (201199) 1000000))⟩,
    ⟨156, true, ((mkRat (35239) 200000))⟩,
    ⟨567, true, ((mkRat (15427) 100000))⟩,
    ⟨36, true, ((mkRat (12637) 62500))⟩,
    ⟨569, true, ((mkRat (32991) 250000))⟩,
    ⟨367, true, ((mkRat (11637) 62500))⟩,
    ⟨156, true, ((mkRat (177833) 1000000))⟩,
    ⟨78, true, ((mkRat (168127) 1000000))⟩,
    ⟨16, true, ((mkRat (233281) 500000))⟩,
    ⟨169, true, ((mkRat (153919) 1000000))⟩,
    ⟨189, true, ((mkRat (13503) 125000))⟩,
    ⟨79, true, ((mkRat (99299) 500000))⟩,
    ⟨579, true, ((mkRat (38321) 250000))⟩,
    ⟨679, true, ((mkRat (43687) 250000))⟩,
    ⟨389, true, ((mkRat (237847) 1000000))⟩,
    ⟨13, true, ((mkRat (9859) 12500))⟩,
    ⟨16, false, ((mkRat (305667) 500000))⟩,
    ⟨15, false, ((mkRat (340501) 1000000))⟩,
    ⟨16, true, ((mkRat (3191) 6250))⟩,
    ⟨17, false, ((mkRat (443329) 500000))⟩,
    ⟨17, true, ((mkRat (13879) 25000))⟩,
    ⟨18, true, ((mkRat (232293) 500000))⟩,
    ⟨357, false, ((mkRat (515599) 1000000))⟩,
    ⟨37, true, ((mkRat (7129) 10000))⟩,
    ⟨69, false, ((mkRat (92663) 200000))⟩,
    ⟨67, true, ((mkRat (34027) 100000))⟩,
    ⟨69, true, ((mkRat (352633) 1000000))⟩,
    ⟨135, true, ((mkRat (363833) 1000000))⟩,
    ⟨137, true, ((mkRat (258783) 500000))⟩,
    ⟨157, true, ((mkRat (218029) 500000))⟩,
    ⟨167, true, ((mkRat (421667) 1000000))⟩,
    ⟨357, true, ((mkRat (216731) 500000))⟩,
    ⟨359, true, ((mkRat (335421) 1000000))⟩,
    ⟨679, true, ((mkRat (93081) 500000))⟩,
    ⟨79, true, ((mkRat (833) 4000))⟩,
    ⟨159, true, ((mkRat (205921) 1000000))⟩,
    ⟨579, true, ((mkRat (83183) 500000))⟩,
    ⟨367, true, ((mkRat (94287) 500000))⟩,
    ⟨57, false, ((mkRat (148841) 1000000))⟩,
    ⟨567, true, ((mkRat (20391) 125000))⟩,
    ⟨136, false, ((mkRat (85021) 500000))⟩,
    ⟨367, false, ((mkRat (33417) 125000))⟩,
    ⟨135, false, ((mkRat (53351) 125000))⟩,
    ⟨157, false, ((mkRat (156527) 250000))⟩,
    ⟨357, false, ((mkRat (31847) 62500))⟩,
    ⟨16, false, ((mkRat (585663) 1000000))⟩,
    ⟨67, false, ((mkRat (368359) 1000000))⟩,
    ⟨156, false, ((mkRat (30101) 125000))⟩,
    ⟨167, false, ((mkRat (575319) 1000000))⟩,
    ⟨367, true, ((mkRat (8289) 40000))⟩,
    ⟨489, true, ((mkRat (2221) 15625))⟩,
    ⟨19, true, ((mkRat (71039) 250000))⟩,
    ⟨156, true, ((mkRat (196063) 1000000))⟩,
    ⟨16, true, ((mkRat (52879) 100000))⟩,
    ⟨15, false, ((mkRat (1483) 5000))⟩,
    ⟨17, true, ((mkRat (292703) 500000))⟩,
    ⟨135, true, ((mkRat (382063) 1000000))⟩,
    ⟨157, true, ((mkRat (465287) 1000000))⟩,
    ⟨15, true, ((mkRat (140651) 500000))⟩,
    ⟨35, true, ((mkRat (256191) 1000000))⟩,
    ⟨357, true, ((mkRat (521693) 1000000))⟩]
theorem bittt_node_rmmppppmppmEndRecords_eq : bittt_node_rmmppppmppmEndRecords = bittt_node_rmmppppmppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmppmEndArea0_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea1_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea2_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea3_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea4_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea5_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea6_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea7_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea8_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea9_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea10_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea11_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea12_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea13_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea14_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea15_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea16_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea17_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea18_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea19_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea20_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea21_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea22_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea23_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea24_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea25_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea26_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea27_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea28_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea29_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea30_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea31_checked :
    bittt_node_rmmppppmppmEnd.area.checkSlice .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 bittt_node_rmmppppmppmEndRecords (372,3) = true := by
  decide +kernel

theorem bittt_node_rmmppppmppmEndArea_checked :
    bittt_node_rmmppppmppmEnd.area.check .bittt bittt_node_rmmppppmppmEndInput bittt_node_rmmppppmppmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 3)] bittt_node_rmmppppmppmEndRecords_eq (by decide +kernel) bittt_node_rmmppppmppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmppmEndArea0_checked, bittt_node_rmmppppmppmEndArea1_checked, bittt_node_rmmppppmppmEndArea2_checked, bittt_node_rmmppppmppmEndArea3_checked, bittt_node_rmmppppmppmEndArea4_checked, bittt_node_rmmppppmppmEndArea5_checked, bittt_node_rmmppppmppmEndArea6_checked, bittt_node_rmmppppmppmEndArea7_checked, bittt_node_rmmppppmppmEndArea8_checked, bittt_node_rmmppppmppmEndArea9_checked, bittt_node_rmmppppmppmEndArea10_checked, bittt_node_rmmppppmppmEndArea11_checked, bittt_node_rmmppppmppmEndArea12_checked, bittt_node_rmmppppmppmEndArea13_checked, bittt_node_rmmppppmppmEndArea14_checked, bittt_node_rmmppppmppmEndArea15_checked, bittt_node_rmmppppmppmEndArea16_checked, bittt_node_rmmppppmppmEndArea17_checked, bittt_node_rmmppppmppmEndArea18_checked, bittt_node_rmmppppmppmEndArea19_checked, bittt_node_rmmppppmppmEndArea20_checked, bittt_node_rmmppppmppmEndArea21_checked, bittt_node_rmmppppmppmEndArea22_checked, bittt_node_rmmppppmppmEndArea23_checked, bittt_node_rmmppppmppmEndArea24_checked, bittt_node_rmmppppmppmEndArea25_checked, bittt_node_rmmppppmppmEndArea26_checked, bittt_node_rmmppppmppmEndArea27_checked, bittt_node_rmmppppmppmEndArea28_checked, bittt_node_rmmppppmppmEndArea29_checked, bittt_node_rmmppppmppmEndArea30_checked, bittt_node_rmmppppmppmEndArea31_checked]

theorem bittt_node_rmmppppmppmEnd_checked : bittt_node_rmmppppmppmEnd.check .bittt bittt_node_rmmppppmppmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmppppmppmEndSigns_checked bittt_node_rmmppppmppmEndArea_checked
  rw [← bittt_node_rmmppppmppmEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmppm : Branch :=
  .refine bittt_node_rmmppppmppmStage0 (.area bittt_node_rmmppppmppmEnd)

theorem bittt_node_rmmppppmppm_checked : bittt_node_rmmppppmppm.check .bittt [((mkRat (432507) 1000000), (mkRat (907669) 1000000)), ((mkRat (432507) 1000000), (mkRat (907669) 1000000)), ((mkRat (51197) 500000), (mkRat (34883) 125000)), ((mkRat (51197) 500000), (mkRat (49521) 125000)), ((mkRat (121969) 500000), (mkRat (297039) 500000)), ((mkRat (91091) 500000), (mkRat (561939) 1000000)), ((mkRat (502371) 1000000), (mkRat (417227) 500000)), ((mkRat (242787) 1000000), (mkRat (558301) 1000000)), ((mkRat (668463) 1000000), 1), ((mkRat (190607) 250000), (mkRat (220119) 250000)), ((mkRat (532337) 1000000), (mkRat (880479) 1000000)), ((mkRat (878397) 1000000), 1), ((mkRat (336151) 1000000), (mkRat (693929) 1000000)), ((mkRat (728419) 1000000), (mkRat (86961) 100000))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  change bittt_node_rmmppppmppmStage0.check .bittt bittt_node_rmmppppmppmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) && (bittt_node_rmmppppmppmEnd.check .bittt bittt_node_rmmppppmppmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true
  rw [bittt_node_rmmppppmppmStage0_checked, bittt_node_rmmppppmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
