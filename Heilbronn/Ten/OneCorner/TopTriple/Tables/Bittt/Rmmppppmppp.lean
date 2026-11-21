module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmppp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmpppStage0 : Stage :=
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
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 8), [6], 9, ((5, 8, 9), true)⟩ false ((mkRat (83638680753) 125000000000)),
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 5, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (432507) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (52752446283) 500000000000))),
    (.floor (0, 1, 7) false, ((mkRat (289114926741) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (432507) 1000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (13897558957) 15625000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (9988955751) 31250000000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (132873663403) 1000000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (26988004293) 62500000000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (72352816697) 500000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (823863013561) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (907669) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (199795192611) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247378867191) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (406014699789) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (472745942611) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (417595077253) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (115241493421) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (395268208791) 500000000000))),
    (.cap (0, 6, 7) true .box, ((mkRat (572422593723) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (87284150873) 125000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (389041) 500000))),
    (.cap (1, 4, 8) false .box, ((mkRat (454009208487) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (174602767923) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (69841376451) 100000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [21, 6, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (18219) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [26, 2, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (18219) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [55, 31, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (200879) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [56, 37, 16], ⟨areaIndex (0, 3, 6), false, ((mkRat (44003) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [65, 34, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (128103) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 13, 5, 9, 55], ⟨areaIndex (0, 2, 7), true, ((mkRat (166691) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 14, 8, 12, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (113709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 15, 73, 13, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (73313) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 14, 8, 15, 61], ⟨areaIndex (0, 3, 5), true, ((mkRat (127861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 15, 75, 18, 56], ⟨areaIndex (0, 5, 9), true, ((mkRat (753) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 7, 8, 9⟩), [9, 19, 11, 17, 57], ⟨areaIndex (0, 7, 9), true, ((mkRat (5461) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [31, 0, 23, 7, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (279393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [31, 0, 23, 7, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (2751) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [32, 79, 31, 9, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (28717) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [33, 9, 39, 7, 57], ⟨areaIndex (3, 4, 7), true, ((mkRat (11691) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [39, 11, 40, 9, 57], ⟨areaIndex (3, 7, 9), true, ((mkRat (5461) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [39, 77, 9, 51, 71], ⟨areaIndex (0, 7, 8), true, ((mkRat (30147) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [20, 15, 28, 3, 21, 9, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (64933) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [20, 16, 29, 3, 23, 72, 56], ⟨areaIndex (1, 2, 6), true, ((mkRat (58473) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [78, 16, 31, 3, 23, 13, 56], ⟨areaIndex (1, 4, 6), true, ((mkRat (33143) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 7), [14, 22, 16, 21, 15, 85, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (93439) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [87, 78, 43, 84, 41, 23, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (22693) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [83, 34, 51, 7, 19, 81, 66], ⟨areaIndex (0, 7, 9), true, ((mkRat (44357) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [10, 46, 19, 81, 11, 45, 59], ⟨areaIndex (3, 8, 9), true, ((mkRat (169497) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 46, 9, 25, 3, 34, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (169201) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 3 7 8), [9, 49, 39, 76, 83, 36, 57], ⟨areaIndex (5, 7, 9), true, ((mkRat (61) 500))⟩⟩,
    ⟨.relation (.six 6 7 0 3 8 9), [90, 16, 19, 80, 11, 50, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (129577) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 51, 81, 19, 9, 47, 59], ⟨areaIndex (3, 8, 9), true, ((mkRat (189213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 55, 79], ⟨areaIndex (0, 4, 6), false, ((mkRat (180113) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [88, 74, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (353091) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [46, 91, 89], ⟨areaIndex (0, 4, 7), true, ((mkRat (439629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [15, 14, 87], ⟨areaIndex (0, 6, 7), true, ((mkRat (279439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [76, 14, 48], ⟨areaIndex (0, 6, 9), true, ((mkRat (2241) 8000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 23, 86], ⟨areaIndex (1, 3, 4), true, ((mkRat (70343) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 82, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (12901) 40000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 80, 87], ⟨areaIndex (3, 5, 7), true, ((mkRat (301307) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [46, 42, 92], ⟨areaIndex (4, 5, 7), true, ((mkRat (77) 250))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [46, 44, 93], ⟨areaIndex (4, 6, 7), true, ((mkRat (315577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 6, 2, 79, 23, 29], ⟨areaIndex (3, 5, 6), true, ((mkRat (12797) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 84, 75, 2, 91, 25, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (51951) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [55, 31, 96, 79, 9, 101], ⟨areaIndex (3, 6, 7), true, ((mkRat (30653) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [56, 102, 15, 75, 7, 97], ⟨areaIndex (0, 4, 5), true, ((mkRat (171089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [56, 102, 15, 75, 11, 89], ⟨areaIndex (0, 5, 9), true, ((mkRat (107419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 8, 9, false⟩, [56, 102, 15, 75, 19, 94, 51], ⟨areaIndex (5, 8, 9), true, ((mkRat (104019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [56, 107, 98, 79, 56], ⟨areaIndex (0, 3, 6), false, ((mkRat (409979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [56, 107, 98, 79, 1, 100, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (18203) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [58, 36, 109, 75, 83, 39, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (56143) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [58, 38, 99, 79, 83, 39, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (24857) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [95, 88, 14, 108, 4, 27, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (49837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [60, 47, 19, 91, 9, 101, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (11919) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 5, 7, false⟩, [60, 47, 19, 91, 15, 103, 113], ⟨areaIndex (5, 7, 9), true, ((mkRat (6121) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [60, 47, 19, 91, 98, 104, 114], ⟨areaIndex (6, 7, 9), true, ((mkRat (9127) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [62, 31, 112, 23, 67, 4, 5], ⟨areaIndex (0, 2, 6), true, ((mkRat (32931) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 4, false⟩, [62, 31, 112, 23, 1, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (713551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 7, false⟩, [62, 31, 112, 23, 3, 56, 97], ⟨areaIndex (0, 6, 7), false, ((mkRat (49867) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, false⟩, [62, 31, 112, 23, 64, 66], ⟨areaIndex (4, 6, 8), false, ((mkRat (143211) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [65, 46, 116, 34, 55, 56], ⟨areaIndex (0, 3, 9), false, ((mkRat (834119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [65, 46, 116, 34, 7, 97], ⟨areaIndex (0, 4, 9), true, ((mkRat (88489) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [46, 124, 89], ⟨areaIndex (0, 4, 7), true, ((mkRat (223703) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [109, 14, 48], ⟨areaIndex (0, 6, 9), true, ((mkRat (293419) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [31, 23, 112], ⟨areaIndex (1, 3, 4), true, ((mkRat (36803) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 116, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (5886) 15625))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [105, 38, 48], ⟨areaIndex (3, 5, 9), true, ((mkRat (36047) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [46, 106, 117], ⟨areaIndex (4, 5, 7), true, ((mkRat (159661) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [46, 44, 118], ⟨areaIndex (4, 6, 7), true, ((mkRat (5188) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [3, 14, 68, 15, 121], ⟨areaIndex (0, 1, 5), true, ((mkRat (108283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 6⟩), [5, 14, 119, 108, 120], ⟨areaIndex (0, 2, 5), true, ((mkRat (95849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 14, 79, 108, 120], ⟨areaIndex (0, 3, 5), true, ((mkRat (158139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 15, 134, 125, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (47249) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 14, 79, 15, 121], ⟨areaIndex (0, 3, 5), true, ((mkRat (162263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 15, 136, 89, 56], ⟨areaIndex (0, 5, 9), true, ((mkRat (14367) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 7, 8, 9⟩), [9, 19, 11, 83, 57], ⟨areaIndex (0, 7, 9), true, ((mkRat (178903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [30, 7, 128, 4, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (145009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [128, 79, 31, 9, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (33063) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [39, 11, 94, 9, 57], ⟨areaIndex (3, 7, 9), true, ((mkRat (207147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [34, 125, 46, 7, 65], ⟨areaIndex (0, 4, 9), true, ((mkRat (89007) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [105, 98, 140, 14, 111], ⟨areaIndex (5, 6, 7), true, ((mkRat (49889) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 9⟩), [105, 126, 38, 14, 111], ⟨areaIndex (5, 6, 9), true, ((mkRat (18873) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [39, 138, 9, 51, 71], ⟨areaIndex (0, 7, 8), true, ((mkRat (158427) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [20, 15, 115, 3, 21, 9, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (132281) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [127, 98, 31, 3, 23, 125, 56], ⟨areaIndex (1, 4, 6), true, ((mkRat (211) 1000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [143, 127, 131, 146, 130, 23, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (141809) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [127, 133, 7, 21, 1, 115, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (8763) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [145, 34, 51, 7, 19, 128, 66], ⟨areaIndex (0, 7, 9), true, ((mkRat (94847) 500000))⟩⟩,
    ⟨.relation (.six 5 9 0 3 7 8), [9, 110, 39, 137, 145, 129, 57], ⟨areaIndex (5, 7, 9), true, ((mkRat (16997) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 51, 128, 19, 9, 47, 59], ⟨areaIndex (3, 8, 9), true, ((mkRat (19773) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 133, 132], ⟨areaIndex (0, 1, 2), true, ((mkRat (74283) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [26, 132, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (294283) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [148, 135, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (84761) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [46, 142, 150], ⟨areaIndex (0, 4, 7), true, ((mkRat (115177) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [15, 14, 143], ⟨areaIndex (0, 6, 7), true, ((mkRat (142889) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [137, 14, 144], ⟨areaIndex (0, 6, 9), true, ((mkRat (302301) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 23, 147], ⟨areaIndex (1, 3, 4), true, ((mkRat (397) 1000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 141, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (393147) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [105, 140, 143], ⟨areaIndex (3, 5, 7), true, ((mkRat (167203) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [105, 38, 144], ⟨areaIndex (3, 5, 9), true, ((mkRat (289741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 146, 136, 132, 142, 25, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (105389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [55, 31, 155, 79, 9, 160], ⟨areaIndex (3, 6, 7), true, ((mkRat (67589) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [56, 161, 15, 136, 7, 156], ⟨areaIndex (0, 4, 5), true, ((mkRat (96963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [56, 161, 15, 136, 11, 150], ⟨areaIndex (0, 5, 9), true, ((mkRat (117387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [56, 161, 15, 136, 55, 160], ⟨areaIndex (3, 4, 5), false, ((mkRat (5999) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 8, 9, false⟩, [56, 161, 15, 136, 19, 152, 51], ⟨areaIndex (5, 8, 9), true, ((mkRat (52497) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [56, 164, 157, 79, 56], ⟨areaIndex (0, 3, 6), false, ((mkRat (195537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [123, 38, 158, 79, 145, 39, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (50147) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, false⟩, [120, 148, 14, 165, 5, 119], ⟨areaIndex (0, 2, 5), true, ((mkRat (101119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [120, 148, 14, 165, 7, 79], ⟨areaIndex (0, 3, 5), true, ((mkRat (81887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [120, 148, 14, 165, 4, 139, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (49889) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [120, 148, 14, 165, 60, 122], ⟨areaIndex (4, 5, 8), false, ((mkRat (31417) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 6, 7, false⟩, [120, 148, 14, 165, 157, 131], ⟨areaIndex (5, 6, 7), true, ((mkRat (100069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [60, 47, 19, 142, 157, 131, 170], ⟨areaIndex (6, 7, 9), true, ((mkRat (2334) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 1, true⟩, [121, 175, 15, 14, 154, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (108801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [62, 31, 147, 23, 153, 4, 5], ⟨areaIndex (0, 2, 6), true, ((mkRat (41351) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 7, false⟩, [62, 31, 147, 23, 3, 56, 156], ⟨areaIndex (0, 6, 7), false, ((mkRat (495863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [167, 148, 105, 31, 7, 172], ⟨areaIndex (0, 3, 6), true, ((mkRat (177177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [167, 148, 105, 31, 66, 174], ⟨areaIndex (4, 6, 8), false, ((mkRat (568363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [65, 46, 141, 34, 7, 156], ⟨areaIndex (0, 4, 9), true, ((mkRat (35957) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [26, 177, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (294801) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [149, 171, 165], ⟨areaIndex (0, 2, 4), true, ((mkRat (435253) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [46, 182, 150], ⟨areaIndex (0, 4, 7), true, ((mkRat (462479) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [15, 14, 175], ⟨areaIndex (0, 6, 7), true, ((mkRat (286069) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [166, 14, 144], ⟨areaIndex (0, 6, 9), true, ((mkRat (19047) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [46, 163, 151], ⟨areaIndex (4, 5, 7), true, ((mkRat (66873) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [46, 44, 176], ⟨areaIndex (4, 6, 7), true, ((mkRat (20961) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [3, 14, 183, 15, 179], ⟨areaIndex (0, 1, 5), true, ((mkRat (54757) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 6⟩), [184, 14, 178, 165, 120], ⟨areaIndex (0, 2, 5), true, ((mkRat (101681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 14, 180, 165, 120], ⟨areaIndex (0, 3, 5), true, ((mkRat (164077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 15, 192, 185, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (195313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 15, 192, 150, 56], ⟨areaIndex (0, 5, 9), true, ((mkRat (117811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [30, 7, 160, 4, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (36723) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 192, 105, 7, 167], ⟨areaIndex (0, 3, 6), true, ((mkRat (22153) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [160, 196, 31, 9, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (135639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [39, 11, 152, 9, 57], ⟨areaIndex (3, 7, 9), true, ((mkRat (106699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [34, 185, 46, 7, 65], ⟨areaIndex (0, 4, 9), true, ((mkRat (180021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [105, 186, 197, 14, 169], ⟨areaIndex (5, 6, 7), true, ((mkRat (107143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 9⟩), [105, 187, 38, 14, 169], ⟨areaIndex (5, 6, 9), true, ((mkRat (50947) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [39, 150, 9, 51, 71], ⟨areaIndex (0, 7, 8), true, ((mkRat (32077) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [20, 15, 173, 3, 21, 9, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (66159) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [159, 186, 31, 3, 23, 185, 56], ⟨areaIndex (1, 4, 6), true, ((mkRat (225937) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [203, 186, 105, 3, 23, 15, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (18743) 200000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [200, 159, 189, 203, 188, 23, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (30333) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [159, 191, 7, 21, 1, 173, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (145829) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [202, 34, 51, 7, 19, 160, 66], ⟨areaIndex (0, 7, 9), true, ((mkRat (38429) 200000))⟩⟩,
    ⟨.relation (.six 5 9 0 3 7 8), [9, 168, 39, 194, 202, 162, 57], ⟨areaIndex (5, 7, 9), true, ((mkRat (137803) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 51, 160, 19, 9, 47, 59], ⟨areaIndex (3, 8, 9), true, ((mkRat (49847) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 191, 190], ⟨areaIndex (0, 1, 2), true, ((mkRat (60839) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [205, 190, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (296229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [207, 191, 193], ⟨areaIndex (0, 2, 4), true, ((mkRat (442823) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [160, 7, 56], ⟨areaIndex (0, 4, 7), true, ((mkRat (470561) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [206, 193, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (219989) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [15, 14, 200], ⟨areaIndex (0, 6, 7), true, ((mkRat (293143) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [194, 14, 201], ⟨areaIndex (0, 6, 9), true, ((mkRat (62541) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 23, 204], ⟨areaIndex (1, 3, 4), true, ((mkRat (411937) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 198, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (199699) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [105, 197, 200], ⟨areaIndex (3, 5, 7), true, ((mkRat (172579) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [105, 38, 201], ⟨areaIndex (3, 5, 9), true, ((mkRat (29727) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 191, 190, 196, 23, 29], ⟨areaIndex (3, 5, 6), true, ((mkRat (102507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 203, 192, 190, 199, 25, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (21137) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [55, 31, 215, 196, 9, 219], ⟨areaIndex (3, 6, 7), true, ((mkRat (68379) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [56, 220, 15, 192, 7, 214], ⟨areaIndex (0, 4, 5), true, ((mkRat (98473) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [56, 220, 15, 192, 11, 208], ⟨areaIndex (0, 5, 9), true, ((mkRat (59153) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [56, 220, 15, 192, 55, 219], ⟨areaIndex (3, 4, 5), false, ((mkRat (148887) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [56, 224, 216, 196, 56], ⟨areaIndex (0, 3, 6), false, ((mkRat (382129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [123, 221, 226, 192, 202, 39, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (23403) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [123, 38, 217, 196, 202, 39, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (100513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, false⟩, [120, 206, 14, 225, 213, 178], ⟨areaIndex (0, 2, 5), true, ((mkRat (103367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [120, 206, 14, 225, 7, 196], ⟨areaIndex (0, 3, 5), true, ((mkRat (4121) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [120, 206, 14, 225, 4, 195, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (100023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [120, 206, 14, 225, 60, 181], ⟨areaIndex (4, 5, 8), false, ((mkRat (626181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [60, 47, 19, 199, 216, 189, 230], ⟨areaIndex (6, 7, 9), true, ((mkRat (150803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 1, true⟩, [179, 200, 15, 14, 212, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (54891) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [62, 31, 204, 23, 211, 4, 213], ⟨areaIndex (0, 2, 6), true, ((mkRat (167719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 7, false⟩, [62, 31, 204, 23, 3, 56, 214], ⟨areaIndex (0, 6, 7), false, ((mkRat (494551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [227, 206, 222, 31, 7, 232], ⟨areaIndex (0, 3, 6), true, ((mkRat (89417) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [227, 206, 222, 31, 66, 234], ⟨areaIndex (4, 6, 8), false, ((mkRat (283461) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [65, 46, 198, 34, 7, 214], ⟨areaIndex (0, 4, 9), true, ((mkRat (181097) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [205, 236, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (296497) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [207, 231, 225], ⟨areaIndex (0, 2, 4), true, ((mkRat (223071) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [226, 14, 201], ⟨areaIndex (0, 6, 9), true, ((mkRat (783) 2500))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [222, 224, 200], ⟨areaIndex (3, 5, 7), true, ((mkRat (43301) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [46, 223, 209], ⟨areaIndex (4, 5, 7), true, ((mkRat (42061) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [46, 44, 235], ⟨areaIndex (4, 6, 7), true, ((mkRat (336803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [3, 14, 242, 15, 238], ⟨areaIndex (0, 1, 5), true, ((mkRat (110123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 6⟩), [243, 14, 237, 225, 120], ⟨areaIndex (0, 2, 5), true, ((mkRat (104439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 14, 239, 225, 120], ⟨areaIndex (0, 3, 5), true, ((mkRat (41321) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 15, 250, 214, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (98823) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 15, 250, 208, 56], ⟨areaIndex (0, 5, 9), true, ((mkRat (1853) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [30, 7, 219, 4, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (18451) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 250, 222, 7, 227], ⟨areaIndex (0, 3, 6), true, ((mkRat (178903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [219, 254, 31, 9, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (34359) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [39, 11, 210, 9, 57], ⟨areaIndex (3, 7, 9), true, ((mkRat (42923) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [222, 216, 255, 14, 228], ⟨areaIndex (5, 6, 7), true, ((mkRat (28021) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 9⟩), [222, 244, 38, 14, 228], ⟨areaIndex (5, 6, 9), true, ((mkRat (2133) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [39, 208, 9, 51, 71], ⟨areaIndex (0, 7, 8), true, ((mkRat (16083) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [20, 15, 233, 3, 21, 9, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (132407) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [218, 216, 31, 3, 23, 214, 56], ⟨areaIndex (1, 4, 6), true, ((mkRat (235713) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [260, 216, 222, 3, 23, 15, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (47473) 500000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [257, 218, 247, 260, 246, 23, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (19609) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [218, 249, 7, 21, 1, 233, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (148779) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [259, 34, 51, 7, 19, 219, 66], ⟨areaIndex (0, 7, 9), true, ((mkRat (48259) 250000))⟩⟩,
    ⟨.relation (.six 5 7 0 3 8 9), [210, 15, 19, 245, 11, 229, 57], ⟨areaIndex (5, 7, 9), true, ((mkRat (5583) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 51, 219, 19, 9, 47, 59], ⟨areaIndex (3, 8, 9), true, ((mkRat (200019) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 249, 248], ⟨areaIndex (0, 1, 2), true, ((mkRat (153781) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [264, 249, 251], ⟨areaIndex (0, 2, 4), true, ((mkRat (28179) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [219, 7, 56], ⟨areaIndex (0, 4, 7), true, ((mkRat (119203) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [263, 251, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (223759) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [15, 14, 257], ⟨areaIndex (0, 6, 7), true, ((mkRat (74521) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [252, 14, 258], ⟨areaIndex (0, 6, 9), true, ((mkRat (159121) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 23, 261], ⟨areaIndex (1, 3, 4), true, ((mkRat (421713) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 256, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (80123) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [222, 255, 257], ⟨areaIndex (3, 5, 7), true, ((mkRat (352027) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [222, 38, 258], ⟨areaIndex (3, 5, 9), true, ((mkRat (302157) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [269], ⟨areaIndex (0, 1, 3), true, ((mkRat (28179) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 249, 248, 254, 23, 29], ⟨areaIndex (3, 5, 6), true, ((mkRat (12837) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 260, 250, 248, 241, 25, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (105851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [55, 31, 271, 254, 9, 275], ⟨areaIndex (3, 6, 7), true, ((mkRat (17207) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [56, 276, 15, 250, 278, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (27621) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [56, 276, 15, 250, 56], ⟨areaIndex (0, 3, 5), false, ((mkRat (367003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [56, 276, 15, 250, 7, 270], ⟨areaIndex (0, 4, 5), true, ((mkRat (99459) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [56, 276, 15, 250, 11, 265], ⟨areaIndex (0, 5, 9), true, ((mkRat (118773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [56, 276, 15, 250, 55, 275], ⟨areaIndex (3, 4, 5), false, ((mkRat (148309) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [56, 281, 272, 254, 56], ⟨areaIndex (0, 3, 6), false, ((mkRat (37629) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [123, 277, 285, 250, 259, 39, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (117571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [123, 38, 273, 254, 259, 39, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (50281) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, false⟩, [120, 263, 14, 284, 269, 237], ⟨areaIndex (0, 2, 5), true, ((mkRat (52759) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [120, 263, 14, 284, 7, 254], ⟨areaIndex (0, 3, 5), true, ((mkRat (165797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [120, 263, 14, 284, 4, 253, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (100117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [120, 263, 14, 284, 60, 240], ⟨areaIndex (4, 5, 8), false, ((mkRat (312583) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [60, 47, 19, 241, 272, 247, 289], ⟨areaIndex (6, 7, 9), true, ((mkRat (15159) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [62, 31, 261, 23, 268, 4, 269], ⟨areaIndex (0, 2, 6), true, ((mkRat (84619) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 7, false⟩, [62, 31, 261, 23, 3, 56, 270], ⟨areaIndex (0, 6, 7), false, ((mkRat (246859) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [286, 263, 279, 31, 7, 291], ⟨areaIndex (0, 3, 6), true, ((mkRat (44991) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [286, 263, 279, 31, 66, 293], ⟨areaIndex (4, 6, 8), false, ((mkRat (141507) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [65, 46, 256, 34, 7, 270], ⟨areaIndex (0, 4, 9), true, ((mkRat (181929) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [262, 282, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (29843) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [264, 290, 284], ⟨areaIndex (0, 2, 4), true, ((mkRat (90643) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [279, 281, 257], ⟨areaIndex (3, 5, 7), true, ((mkRat (88109) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [279, 38, 258], ⟨areaIndex (3, 5, 9), true, ((mkRat (151173) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [46, 280, 266], ⟨areaIndex (4, 5, 7), true, ((mkRat (169213) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [46, 44, 294], ⟨areaIndex (4, 6, 7), true, ((mkRat (33759) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [3, 14, 300, 15, 296], ⟨areaIndex (0, 1, 5), true, ((mkRat (110673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 6⟩), [301, 14, 295, 284, 120], ⟨areaIndex (0, 2, 5), true, ((mkRat (13281) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 14, 297, 284, 120], ⟨areaIndex (0, 3, 5), true, ((mkRat (166093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 15, 308, 270, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (199393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 15, 308, 265, 56], ⟨areaIndex (0, 5, 9), true, ((mkRat (59483) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [29, 278, 23, 4, 287], ⟨areaIndex (1, 2, 3), true, ((mkRat (26883) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [30, 7, 275, 4, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (147747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 308, 279, 7, 286], ⟨areaIndex (0, 3, 6), true, ((mkRat (18001) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [275, 313, 31, 9, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (17263) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [39, 11, 267, 9, 57], ⟨areaIndex (3, 7, 9), true, ((mkRat (107539) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [303, 14, 279, 310, 283], ⟨areaIndex (5, 6, 9), true, ((mkRat (21981) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [279, 272, 314, 14, 287], ⟨areaIndex (5, 6, 7), true, ((mkRat (28871) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [39, 265, 9, 51, 71], ⟨areaIndex (0, 7, 8), true, ((mkRat (5031) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [311, 15, 292, 3, 21, 9, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (6631) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [274, 272, 31, 3, 23, 270, 56], ⟨areaIndex (1, 4, 6), true, ((mkRat (60631) 250000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [317, 274, 305, 319, 304, 23, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (160581) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [274, 307, 7, 21, 1, 292, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (75377) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [318, 34, 51, 7, 19, 275, 66], ⟨areaIndex (0, 7, 9), true, ((mkRat (9661) 50000))⟩⟩,
    ⟨.relation (.six 5 7 0 3 8 9), [267, 15, 19, 302, 11, 288, 57], ⟨areaIndex (5, 7, 9), true, ((mkRat (70319) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 51, 275, 19, 9, 47, 59], ⟨areaIndex (3, 8, 9), true, ((mkRat (100071) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 307, 306], ⟨areaIndex (0, 1, 2), true, ((mkRat (309921) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [322, 307, 309], ⟨areaIndex (0, 2, 4), true, ((mkRat (91279) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [275, 7, 56], ⟨areaIndex (0, 4, 7), true, ((mkRat (478029) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [321, 309, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (226487) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [15, 14, 317], ⟨areaIndex (0, 6, 7), true, ((mkRat (75371) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [310, 14, 316], ⟨areaIndex (0, 6, 9), true, ((mkRat (321871) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 23, 320], ⟨areaIndex (1, 3, 4), true, ((mkRat (107131) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 315, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (200539) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [279, 314, 317], ⟨areaIndex (3, 5, 7), true, ((mkRat (89071) 250000))⟩⟩,
    ⟨.relation (.contact 0), [327], ⟨areaIndex (0, 1, 3), true, ((mkRat (91279) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 307, 306, 313, 23, 29], ⟨areaIndex (3, 5, 6), true, ((mkRat (102821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 319, 308, 306, 299, 25, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (105993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [55, 31, 329, 313, 9, 333], ⟨areaIndex (3, 6, 7), true, ((mkRat (34547) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [56, 334, 15, 308, 56], ⟨areaIndex (0, 3, 5), false, ((mkRat (181373) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [56, 334, 15, 308, 7, 328], ⟨areaIndex (0, 4, 5), true, ((mkRat (99821) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [56, 334, 15, 308, 55, 333], ⟨areaIndex (3, 4, 5), false, ((mkRat (147939) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [56, 338, 330, 313, 56], ⟨areaIndex (0, 3, 6), false, ((mkRat (186179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [123, 38, 331, 313, 318, 39, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (5029) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, false⟩, [120, 321, 14, 340, 327, 295], ⟨areaIndex (0, 2, 5), true, ((mkRat (53417) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [120, 321, 14, 340, 7, 313], ⟨areaIndex (0, 3, 5), true, ((mkRat (166289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [120, 321, 14, 340, 4, 312, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (20027) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [120, 321, 14, 340, 60, 298], ⟨areaIndex (4, 5, 8), false, ((mkRat (624689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [60, 47, 19, 299, 330, 305, 343], ⟨areaIndex (6, 7, 9), true, ((mkRat (4753) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [62, 31, 320, 23, 326, 4, 327], ⟨areaIndex (0, 2, 6), true, ((mkRat (170289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [341, 321, 336, 31, 7, 345], ⟨areaIndex (0, 3, 6), true, ((mkRat (180679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [341, 321, 336, 31, 66, 347], ⟨areaIndex (4, 6, 8), false, ((mkRat (282737) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [65, 46, 315, 34, 7, 328], ⟨areaIndex (0, 4, 9), true, ((mkRat (182091) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [322, 344, 340], ⟨areaIndex (0, 2, 4), true, ((mkRat (45723) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [336, 38, 316], ⟨areaIndex (3, 5, 9), true, ((mkRat (152863) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [46, 337, 324], ⟨areaIndex (4, 5, 7), true, ((mkRat (339631) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [46, 44, 348], ⟨areaIndex (4, 6, 7), true, ((mkRat (21131) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [345, 3, 335, 15, 56], ⟨areaIndex (0, 1, 5), true, ((mkRat (4459) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 6⟩), [353, 14, 349, 340, 120], ⟨areaIndex (0, 2, 5), true, ((mkRat (107237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 14, 350, 340, 120], ⟨areaIndex (0, 3, 5), true, ((mkRat (41619) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 15, 359, 328, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (199867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 15, 359, 323, 56], ⟨areaIndex (0, 5, 9), true, ((mkRat (59547) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [29, 335, 23, 4, 342], ⟨areaIndex (1, 2, 3), true, ((mkRat (2144) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [30, 7, 333, 4, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (739) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 359, 336, 7, 341], ⟨areaIndex (0, 3, 6), true, ((mkRat (180709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [333, 364, 31, 9, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (17309) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [39, 11, 325, 9, 57], ⟨areaIndex (3, 7, 9), true, ((mkRat (215169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [354, 14, 336, 361, 339], ⟨areaIndex (5, 6, 9), true, ((mkRat (56069) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [336, 330, 365, 14, 342], ⟨areaIndex (5, 6, 7), true, ((mkRat (58917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [39, 323, 9, 51, 71], ⟨areaIndex (0, 7, 8), true, ((mkRat (6441) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [362, 15, 346, 3, 21, 9, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (132953) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [332, 330, 31, 3, 23, 328, 56], ⟨areaIndex (1, 4, 6), true, ((mkRat (123479) 500000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [368, 332, 356, 370, 355, 23, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (81631) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [332, 358, 7, 21, 1, 346, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (7601) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [369, 34, 51, 7, 19, 333, 66], ⟨areaIndex (0, 7, 9), true, ((mkRat (96643) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 51, 333, 19, 9, 47, 59], ⟨areaIndex (3, 8, 9), true, ((mkRat (50047) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 358, 357], ⟨areaIndex (0, 1, 2), true, ((mkRat (9741) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [373, 358, 360], ⟨areaIndex (0, 2, 4), true, ((mkRat (114781) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [333, 7, 56], ⟨areaIndex (0, 4, 7), true, ((mkRat (119623) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [56, 359, 15], ⟨areaIndex (3, 5, 7), false, ((mkRat (276277) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [372, 360, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (456129) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [15, 14, 368], ⟨areaIndex (0, 6, 7), true, ((mkRat (151917) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [361, 14, 367], ⟨areaIndex (0, 6, 9), true, ((mkRat (40529) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 23, 371], ⟨areaIndex (1, 3, 4), true, ((mkRat (216479) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 366, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (401169) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [336, 365, 368], ⟨areaIndex (3, 5, 7), true, ((mkRat (359127) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [336, 38, 367], ⟨areaIndex (3, 5, 9), true, ((mkRat (307959) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 8, 7, 3) false)) ⟨areaIndex (3, 5, 9), areaIndex (3, 5, 7), areaIndex (5, 7, 9), (mkRat (1023) 1000)⟩, [386, 379], ⟨areaIndex (5, 7, 9), true, ((mkRat (7081) 50000))⟩⟩,
    ⟨.relation (.contact 0), [377], ⟨areaIndex (0, 1, 3), true, ((mkRat (114781) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 358, 357, 364, 23, 29], ⟨areaIndex (3, 5, 6), true, ((mkRat (1029) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 370, 359, 357, 352, 25, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (106049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [55, 31, 380, 364, 9, 384], ⟨areaIndex (3, 6, 7), true, ((mkRat (17311) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [56, 385, 15, 359, 56], ⟨areaIndex (0, 3, 5), false, ((mkRat (359903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [56, 385, 15, 359, 7, 378], ⟨areaIndex (0, 4, 5), true, ((mkRat (99981) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [56, 385, 15, 359, 55, 384], ⟨areaIndex (3, 4, 5), false, ((mkRat (591081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [56, 391, 381, 364, 56], ⟨areaIndex (0, 3, 6), false, ((mkRat (92427) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [123, 38, 382, 364, 369, 39, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (12573) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, false⟩, [120, 372, 14, 393, 377, 349], ⟨areaIndex (0, 2, 5), true, ((mkRat (2689) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [120, 372, 14, 393, 7, 364], ⟨areaIndex (0, 3, 5), true, ((mkRat (33313) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [120, 372, 14, 393, 4, 363, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (50071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [120, 372, 14, 393, 60, 351], ⟨areaIndex (4, 5, 8), false, ((mkRat (624433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [60, 47, 19, 352, 381, 356, 396], ⟨areaIndex (6, 7, 9), true, ((mkRat (30487) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [62, 31, 371, 23, 376, 4, 377], ⟨areaIndex (0, 2, 6), true, ((mkRat (170891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [394, 372, 389, 31, 7, 398], ⟨areaIndex (0, 3, 6), true, ((mkRat (22631) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [394, 372, 389, 31, 66, 400], ⟨areaIndex (4, 6, 8), false, ((mkRat (565189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [65, 46, 366, 34, 7, 378], ⟨areaIndex (0, 4, 9), true, ((mkRat (182153) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [373, 397, 393], ⟨areaIndex (0, 2, 4), true, ((mkRat (229771) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [389, 38, 367], ⟨areaIndex (3, 5, 9), true, ((mkRat (154019) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [46, 390, 387], ⟨areaIndex (4, 5, 7), true, ((mkRat (340669) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [46, 44, 401], ⟨areaIndex (4, 6, 7), true, ((mkRat (67687) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [398, 3, 388, 15, 56], ⟨areaIndex (0, 1, 5), true, ((mkRat (55943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 6⟩), [406, 14, 402, 393, 120], ⟨areaIndex (0, 2, 5), true, ((mkRat (107783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 14, 403, 393, 120], ⟨areaIndex (0, 3, 5), true, ((mkRat (8333) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 15, 412, 378, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (200071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 15, 412, 374, 56], ⟨areaIndex (0, 5, 9), true, ((mkRat (7447) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [29, 388, 23, 4, 395], ⟨areaIndex (1, 2, 3), true, ((mkRat (69443) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [30, 7, 384, 4, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (147811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 412, 389, 7, 394], ⟨areaIndex (0, 3, 6), true, ((mkRat (181063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [384, 417, 31, 9, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (17329) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [39, 11, 375, 9, 57], ⟨areaIndex (3, 7, 9), true, ((mkRat (107601) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [407, 14, 389, 414, 392], ⟨areaIndex (5, 6, 9), true, ((mkRat (1776) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [389, 381, 418, 14, 395], ⟨areaIndex (5, 6, 7), true, ((mkRat (59719) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [39, 374, 9, 51, 71], ⟨areaIndex (0, 7, 8), true, ((mkRat (161037) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [415, 15, 399, 3, 21, 9, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (2663) 20000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [383, 381, 31, 3, 23, 378, 56], ⟨areaIndex (1, 4, 6), true, ((mkRat (24991) 100000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [421, 383, 409, 423, 408, 23, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (165093) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [383, 411, 7, 21, 1, 399, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (30561) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [422, 34, 51, 7, 19, 384, 66], ⟨areaIndex (0, 7, 9), true, ((mkRat (1933) 10000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 51, 384, 19, 9, 47, 59], ⟨areaIndex (3, 8, 9), true, ((mkRat (100099) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 411, 410], ⟨areaIndex (0, 1, 2), true, ((mkRat (312669) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [426, 411, 413], ⟨areaIndex (0, 2, 4), true, ((mkRat (460659) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [384, 7, 56], ⟨areaIndex (0, 4, 7), true, ((mkRat (478583) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [56, 412, 15], ⟨areaIndex (3, 5, 7), false, ((mkRat (55237) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [425, 413, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (114541) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [15, 14, 421], ⟨areaIndex (0, 6, 7), true, ((mkRat (152719) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [414, 14, 420], ⟨areaIndex (0, 6, 9), true, ((mkRat (40727) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 23, 424], ⟨areaIndex (1, 3, 4), true, ((mkRat (43591) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 419, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (200601) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [389, 418, 421], ⟨areaIndex (3, 5, 7), true, ((mkRat (36097) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [389, 38, 420], ⟨areaIndex (3, 5, 9), true, ((mkRat (77391) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 8, 7, 3) false)) ⟨areaIndex (3, 5, 9), areaIndex (3, 5, 7), areaIndex (5, 7, 9), (mkRat (1023) 1000)⟩, [439, 432], ⟨areaIndex (5, 7, 9), true, ((mkRat (71207) 500000))⟩⟩,
    ⟨.relation (.contact 0), [430], ⟨areaIndex (0, 1, 3), true, ((mkRat (460659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 411, 410, 417, 23, 29], ⟨areaIndex (3, 5, 6), true, ((mkRat (5147) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 423, 412, 410, 405, 25, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (53039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [55, 31, 433, 417, 9, 437], ⟨areaIndex (3, 6, 7), true, ((mkRat (69319) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [56, 438, 15, 412, 56], ⟨areaIndex (0, 3, 5), false, ((mkRat (17903) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [56, 438, 15, 412, 7, 431], ⟨areaIndex (0, 4, 5), true, ((mkRat (200089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [56, 438, 15, 412, 55, 437], ⟨areaIndex (3, 4, 5), false, ((mkRat (14769) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [56, 444, 434, 417, 56], ⟨areaIndex (0, 3, 6), false, ((mkRat (183977) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [123, 38, 435, 417, 422, 39, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (20117) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, false⟩, [120, 425, 14, 446, 430, 402], ⟨areaIndex (0, 2, 5), true, ((mkRat (107959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [120, 425, 14, 446, 7, 417], ⟨areaIndex (0, 3, 5), true, ((mkRat (166697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [120, 425, 14, 446, 4, 416, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (100143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [120, 425, 14, 446, 60, 404], ⟨areaIndex (4, 5, 8), false, ((mkRat (624313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [60, 47, 19, 405, 434, 409, 449], ⟨areaIndex (6, 7, 9), true, ((mkRat (30533) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [62, 31, 424, 23, 429, 4, 430], ⟨areaIndex (0, 2, 6), true, ((mkRat (171223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [447, 425, 442, 31, 7, 451], ⟨areaIndex (0, 3, 6), true, ((mkRat (181227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [447, 425, 442, 31, 66, 453], ⟨areaIndex (4, 6, 8), false, ((mkRat (11301) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [65, 46, 419, 34, 7, 431], ⟨areaIndex (0, 4, 9), true, ((mkRat (36433) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [426, 450, 446], ⟨areaIndex (0, 2, 4), true, ((mkRat (460853) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [442, 38, 420], ⟨areaIndex (3, 5, 9), true, ((mkRat (77401) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [46, 443, 440], ⟨areaIndex (4, 5, 7), true, ((mkRat (85373) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [46, 44, 454], ⟨areaIndex (4, 6, 7), true, ((mkRat (67733) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [451, 3, 441, 15, 56], ⟨areaIndex (0, 1, 5), true, ((mkRat (112109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 6⟩), [459, 14, 455, 446, 120], ⟨areaIndex (0, 2, 5), true, ((mkRat (54039) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 14, 456, 446, 120], ⟨areaIndex (0, 3, 5), true, ((mkRat (166743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 15, 465, 431, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (100069) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 15, 465, 427, 56], ⟨areaIndex (0, 5, 9), true, ((mkRat (59587) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [29, 441, 23, 4, 448], ⟨areaIndex (1, 2, 3), true, ((mkRat (4373) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [30, 7, 437, 4, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (73907) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 465, 442, 7, 447], ⟨areaIndex (0, 3, 6), true, ((mkRat (36247) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [437, 470, 31, 9, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (34677) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [39, 11, 428, 9, 57], ⟨areaIndex (3, 7, 9), true, ((mkRat (21521) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [460, 14, 442, 467, 445], ⟨areaIndex (5, 6, 9), true, ((mkRat (28669) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [442, 434, 471, 14, 448], ⟨areaIndex (5, 6, 7), true, ((mkRat (30127) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [39, 427, 9, 51, 71], ⟨areaIndex (0, 7, 8), true, ((mkRat (2013) 12500))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [468, 15, 452, 3, 21, 9, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (16659) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [436, 434, 31, 3, 23, 431, 56], ⟨areaIndex (1, 4, 6), true, ((mkRat (125943) 500000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [474, 436, 462, 476, 461, 23, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (166337) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [436, 464, 7, 21, 1, 452, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (76649) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [475, 34, 51, 7, 19, 437, 66], ⟨areaIndex (0, 7, 9), true, ((mkRat (24163) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 51, 437, 19, 9, 47, 59], ⟨areaIndex (3, 8, 9), true, ((mkRat (200201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 464, 463], ⟨areaIndex (0, 1, 2), true, ((mkRat (313187) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [479, 464, 466], ⟨areaIndex (0, 2, 4), true, ((mkRat (230757) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [437, 7, 56], ⟨areaIndex (0, 4, 7), true, ((mkRat (59827) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [56, 465, 15], ⟨areaIndex (3, 5, 7), false, ((mkRat (552287) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [478, 466, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (18379) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [15, 14, 474], ⟨areaIndex (0, 6, 7), true, ((mkRat (76627) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [467, 14, 473], ⟨areaIndex (0, 6, 9), true, ((mkRat (6537) 20000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 23, 477], ⟨areaIndex (1, 3, 4), true, ((mkRat (218943) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 472, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (40121) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [442, 471, 474], ⟨areaIndex (3, 5, 7), true, ((mkRat (90539) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [442, 38, 473], ⟨areaIndex (3, 5, 9), true, ((mkRat (38827) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 8, 7, 3) false)) ⟨areaIndex (3, 5, 9), areaIndex (3, 5, 7), areaIndex (5, 7, 9), (mkRat (1023) 1000)⟩, [492, 485], ⟨areaIndex (5, 7, 9), true, ((mkRat (142923) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [483], ⟨areaIndex (0, 1, 3), true, ((mkRat (230757) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 464, 463, 470, 23, 29], ⟨areaIndex (3, 5, 6), true, ((mkRat (1287) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 476, 465, 463, 458, 25, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (106091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [55, 31, 486, 470, 9, 490], ⟨areaIndex (3, 6, 7), true, ((mkRat (138709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [56, 491, 15, 465, 56], ⟨areaIndex (0, 3, 5), false, ((mkRat (178437) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [56, 491, 15, 465, 7, 484], ⟨areaIndex (0, 4, 5), true, ((mkRat (40029) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [56, 491, 15, 465, 55, 490], ⟨areaIndex (3, 4, 5), false, ((mkRat (73827) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [56, 497, 487, 470, 56], ⟨areaIndex (0, 3, 6), false, ((mkRat (366813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [123, 38, 488, 470, 475, 39, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (50293) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, false⟩, [120, 478, 14, 499, 483, 455], ⟨areaIndex (0, 2, 5), true, ((mkRat (108177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [120, 478, 14, 499, 7, 470], ⟨areaIndex (0, 3, 5), true, ((mkRat (166759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [120, 478, 14, 499, 4, 469, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (6259) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [120, 478, 14, 499, 60, 457], ⟨areaIndex (4, 5, 8), false, ((mkRat (9754) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [60, 47, 19, 458, 487, 462, 502], ⟨areaIndex (6, 7, 9), true, ((mkRat (152819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [62, 31, 477, 23, 482, 4, 483], ⟨areaIndex (0, 2, 6), true, ((mkRat (85703) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [500, 478, 495, 31, 7, 504], ⟨areaIndex (0, 3, 6), true, ((mkRat (181311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [500, 478, 495, 31, 66, 506], ⟨areaIndex (4, 6, 8), false, ((mkRat (112997) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [65, 46, 472, 34, 7, 484], ⟨areaIndex (0, 4, 9), true, ((mkRat (18217) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [479, 503, 499], ⟨areaIndex (0, 2, 4), true, ((mkRat (23081) 50000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [495, 497, 474], ⟨areaIndex (3, 5, 7), true, ((mkRat (362177) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [495, 38, 473], ⟨areaIndex (3, 5, 9), true, ((mkRat (77659) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [46, 496, 493], ⟨areaIndex (4, 5, 7), true, ((mkRat (171007) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [46, 44, 507], ⟨areaIndex (4, 6, 7), true, ((mkRat (338819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [504, 3, 494, 15, 56], ⟨areaIndex (0, 1, 5), true, ((mkRat (112229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 6⟩), [512, 14, 508, 499, 120], ⟨areaIndex (0, 2, 5), true, ((mkRat (54121) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 14, 509, 499, 120], ⟨areaIndex (0, 3, 5), true, ((mkRat (166781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 15, 519, 484, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (25021) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 15, 519, 480, 56], ⟨areaIndex (0, 5, 9), true, ((mkRat (7449) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [29, 494, 23, 4, 501], ⟨areaIndex (1, 2, 3), true, ((mkRat (35147) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 519, 495, 7, 500], ⟨areaIndex (0, 3, 6), true, ((mkRat (36263) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [490, 523, 31, 9, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (69371) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [39, 11, 481, 9, 57], ⟨areaIndex (3, 7, 9), true, ((mkRat (53803) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [513, 14, 495, 15, 498], ⟨areaIndex (5, 6, 7), true, ((mkRat (30303) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [514, 14, 495, 521, 498], ⟨areaIndex (5, 6, 9), true, ((mkRat (23067) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [522, 15, 505, 3, 21, 9, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (33337) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [489, 487, 31, 3, 23, 484, 56], ⟨areaIndex (1, 4, 6), true, ((mkRat (25321) 100000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [526, 489, 516, 528, 515, 23, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (167161) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [489, 518, 7, 21, 1, 505, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (38403) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 51, 490, 19, 9, 47, 59], ⟨areaIndex (3, 8, 9), true, ((mkRat (100101) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 518, 517], ⟨areaIndex (0, 1, 2), true, ((mkRat (313471) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [531, 518, 520], ⟨areaIndex (0, 2, 4), true, ((mkRat (231011) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [490, 7, 56], ⟨areaIndex (0, 4, 7), true, ((mkRat (14957) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [56, 519, 15], ⟨areaIndex (3, 5, 7), false, ((mkRat (552249) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [15, 14, 526], ⟨areaIndex (0, 6, 7), true, ((mkRat (76803) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 23, 529], ⟨areaIndex (1, 3, 4), true, ((mkRat (43921) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 525, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (100303) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 532, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (193101) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [495, 524, 526], ⟨areaIndex (3, 5, 7), true, ((mkRat (181457) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [495, 38, 527], ⟨areaIndex (3, 5, 9), true, ((mkRat (62259) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 8, 7, 3) false)) ⟨areaIndex (3, 5, 9), areaIndex (3, 5, 7), areaIndex (5, 7, 9), (mkRat (1023) 1000)⟩, [542, 536], ⟨areaIndex (5, 7, 9), true, ((mkRat (143247) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [534], ⟨areaIndex (0, 1, 3), true, ((mkRat (231011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 518, 517, 523, 23, 29], ⟨areaIndex (3, 5, 6), true, ((mkRat (102969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 528, 519, 517, 511, 25, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (1061) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [56, 541, 15, 519, 56], ⟨areaIndex (0, 3, 5), false, ((mkRat (89029) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [56, 541, 15, 519, 7, 535], ⟨areaIndex (0, 4, 5), true, ((mkRat (200169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [56, 541, 15, 519, 55, 539], ⟨areaIndex (3, 4, 5), false, ((mkRat (11811) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [56, 524, 537, 523, 56], ⟨areaIndex (0, 3, 6), false, ((mkRat (91519) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [56, 524, 537, 523, 19, 532, 51], ⟨areaIndex (6, 8, 9), true, ((mkRat (133557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, false⟩, [120, 530, 14, 548, 534, 508], ⟨areaIndex (0, 2, 5), true, ((mkRat (1083) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [120, 530, 14, 548, 7, 523], ⟨areaIndex (0, 3, 5), true, ((mkRat (41697) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [120, 530, 14, 548, 60, 510], ⟨areaIndex (4, 5, 8), false, ((mkRat (62423) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [60, 47, 19, 511, 537, 516, 502], ⟨areaIndex (6, 7, 9), true, ((mkRat (152919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [62, 31, 529, 23, 533, 4, 534], ⟨areaIndex (0, 2, 6), true, ((mkRat (21439) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [549, 530, 545, 31, 7, 553], ⟨areaIndex (0, 3, 6), true, ((mkRat (3627) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [549, 530, 545, 31, 66, 554], ⟨areaIndex (4, 6, 8), false, ((mkRat (141239) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [65, 46, 525, 34, 7, 535], ⟨areaIndex (0, 4, 9), true, ((mkRat (182171) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [531, 552, 548], ⟨areaIndex (0, 2, 4), true, ((mkRat (462081) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [47, 559, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (368171) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [545, 524, 526], ⟨areaIndex (3, 5, 7), true, ((mkRat (362923) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [46, 546, 543], ⟨areaIndex (4, 5, 7), true, ((mkRat (342347) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [46, 44, 555], ⟨areaIndex (4, 6, 7), true, ((mkRat (338919) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [47, 44, 551], ⟨areaIndex (4, 6, 8), true, ((mkRat (319557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [10, 1, 561, 544, 55], ⟨areaIndex (0, 1, 8), true, ((mkRat (237131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [553, 3, 544, 15, 56], ⟨areaIndex (0, 1, 5), true, ((mkRat (112297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 6⟩), [560, 14, 556, 548, 120], ⟨areaIndex (0, 2, 5), true, ((mkRat (54169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 14, 557, 548, 120], ⟨areaIndex (0, 3, 5), true, ((mkRat (83399) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 15, 569, 535, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (200179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [29, 544, 23, 4, 550], ⟨areaIndex (1, 2, 3), true, ((mkRat (141) 1000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 569, 545, 7, 549], ⟨areaIndex (0, 3, 6), true, ((mkRat (181351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [539, 572, 31, 9, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (34689) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [39, 11, 532, 9, 57], ⟨areaIndex (3, 7, 9), true, ((mkRat (215213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [562, 14, 545, 15, 547], ⟨areaIndex (5, 6, 7), true, ((mkRat (30417) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [571, 15, 505, 3, 21, 9, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (33349) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [538, 537, 31, 3, 23, 535, 56], ⟨areaIndex (1, 4, 6), true, ((mkRat (63523) 250000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [575, 538, 564, 576, 563, 23, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (83851) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [538, 568, 7, 21, 1, 505, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (19227) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [539, 568, 535, 505, 9, 579, 55], ⟨areaIndex (2, 5, 7), true, ((mkRat (40049) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [579, 568, 570], ⟨areaIndex (0, 2, 4), true, ((mkRat (462333) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [580, 568, 15], ⟨areaIndex (0, 2, 7), true, ((mkRat (401583) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [539, 7, 56], ⟨areaIndex (0, 4, 7), true, ((mkRat (239313) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [578, 570, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (460881) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [15, 14, 575], ⟨areaIndex (0, 6, 7), true, ((mkRat (76917) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 23, 577], ⟨areaIndex (1, 3, 4), true, ((mkRat (110023) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 574, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (401213) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [545, 573, 575], ⟨areaIndex (3, 5, 7), true, ((mkRat (363393) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [581], ⟨areaIndex (0, 1, 3), true, ((mkRat (462333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 568, 567, 572, 23, 29], ⟨areaIndex (3, 5, 6), true, ((mkRat (102973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [55, 31, 584, 572, 9, 587], ⟨areaIndex (3, 6, 7), true, ((mkRat (138757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [56, 588, 15, 569, 56], ⟨areaIndex (0, 3, 5), false, ((mkRat (355637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [56, 588, 15, 569, 7, 583], ⟨areaIndex (0, 4, 5), true, ((mkRat (10009) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [56, 588, 15, 569, 55, 587], ⟨areaIndex (3, 4, 5), false, ((mkRat (590521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [56, 591, 585, 572, 19, 532, 51], ⟨areaIndex (6, 8, 9), true, ((mkRat (133617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [120, 578, 14, 593, 7, 572], ⟨areaIndex (0, 3, 5), true, ((mkRat (166801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [120, 578, 14, 593, 60, 558], ⟨areaIndex (4, 5, 8), false, ((mkRat (624219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 8, false⟩, [62, 31, 577, 23, 566, 57, 561], ⟨areaIndex (0, 6, 8), false, ((mkRat (613023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [594, 578, 590, 31, 66, 597], ⟨areaIndex (4, 6, 8), false, ((mkRat (564943) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 582 (0, 2, 7) true, [((mkRat (-401583) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 581 (0, 2, 4) true, [((mkRat (-462333) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 9 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 589 (0, 1, 3) false, [((mkRat (-462333) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 39 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 587 (3, 4, 7) false, [((mkRat (-1401213) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 540 (3, 4, 8) false, [((mkRat (-693101) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 586 (1, 3, 4) true, [((mkRat (139977) 250000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 45 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 21 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 588 (3, 5, 7) false, [((mkRat (-363393) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 591 (3, 6, 7) false, [((mkRat (-138757) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 51 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 34 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 46 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 532 (3, 8, 9) true, [((mkRat (-100101) 500000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 14 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 590 (3, 5, 6) false, [((mkRat (-102973) 1000000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 15 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 23 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 596 (0, 3, 5) true, [((mkRat (-166801) 1000000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 592 (0, 3, 5) true, [((mkRat (355637) 1000000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 11 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 595 (6, 8, 9) true, [((mkRat (-133617) 1000000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 585 (0, 6, 7) true, [((mkRat (-76917) 250000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.pentagon ⟨⟨(0, 6, 7, 8, 4), true, ((mkRat (2773) 5000), (mkRat (3171) 10000), (mkRat (3049) 10000)), ⟨.record 585, (mkRat (76917) 250000)⟩, ⟨.record 502, (mkRat (50293) 500000)⟩, ⟨.record 45, (mkRat (93) 1000)⟩, ⟨.record 584, (mkRat (460881) 1000000)⟩, ⟨.record 598, (mkRat (613023) 1000000)⟩, ⟨.record 561, (mkRat (368171) 1000000)⟩, ⟨.record 599, (mkRat (564943) 1000000)⟩⟩, true, ⟨.record 120, (mkRat (713551) 1000000)⟩⟩, [((mkRat (34609689) 25000000), [3, 7]), ((mkRat (-713551) 1000000), [3, 11]), ((mkRat (-34609689) 25000000), [6]), ((mkRat (34609689) 25000000), [6, 11]), ((mkRat (-34609689) 25000000), [7, 10]), ((mkRat (713551) 1000000), [10])]⟩,
    ⟨.endpoint 502 (6, 7, 8) true, [((mkRat (-50293) 500000), []), (1, [6, 9]), (-1, [6, 11]), (-1, [7, 8]), (1, [7, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 565 (4, 6, 8) true, [((mkRat (-319557) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩],
    [⟨0, 2, true, ((mkRat (5123) 50000))⟩,
    ⟨1, 1, true, ((mkRat (456097) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (462333) 1000000))⟩,
    ⟨3, 2, false, ((mkRat (278963) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (76249) 100000))⟩,
    ⟨4, 0, true, ((mkRat (462333) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (5123) 50000))⟩,
    ⟨6, 10, false, ((mkRat (440233) 500000))⟩,
    ⟨7, 8, true, ((mkRat (334499) 500000))⟩,
    ⟨8, 10, true, ((mkRat (532749) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (172007) 200000))⟩,
    ⟨10, 9, false, ((mkRat (55029) 62500))⟩,
    ⟨11, 5, false, ((mkRat (526439) 1000000))⟩,
    ⟨12, 4, false, ((mkRat (532917) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (821651) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (878601) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (168233) 500000))⟩,
    ⟨16, 13, false, ((mkRat (869467) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (693579) 1000000))⟩,
    ⟨18, 5, true, ((mkRat (185267) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (25819) 100000))⟩,
    ⟨20, 4, true, ((mkRat (61599) 250000))⟩,
    ⟨21, 7, true, ((mkRat (129821) 500000))⟩,
    ⟨22, 5, true, ((mkRat (96023) 500000))⟩,
    ⟨23, 5, false, ((mkRat (252151) 500000))⟩,
    ⟨24, 13, true, ((mkRat (364237) 500000))⟩,
    ⟨25, 12, false, ((mkRat (689621) 1000000))⟩,
    ⟨26, 6, true, ((mkRat (3417) 6250))⟩,
    ⟨27, 1, false, ((mkRat (172007) 200000))⟩,
    ⟨28, 3, false, ((mkRat (396123) 1000000))⟩,
    ⟨29, 7, false, ((mkRat (128857) 250000))⟩,
    ⟨0, 2, true, ((mkRat (21627) 200000))⟩,
    ⟨3, 2, false, ((mkRat (139361) 500000))⟩,
    ⟨3, 9, true, ((mkRat (383171) 500000))⟩,
    ⟨5, 3, true, ((mkRat (21627) 200000))⟩,
    ⟨6, 10, false, ((mkRat (175917) 200000))⟩,
    ⟨7, 8, true, ((mkRat (677529) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (270581) 500000))⟩,
    ⟨9, 0, false, ((mkRat (13379) 15625))⟩,
    ⟨10, 9, false, ((mkRat (109931) 125000))⟩,
    ⟨11, 5, false, ((mkRat (62851) 125000))⟩,
    ⟨12, 4, false, ((mkRat (105773) 200000))⟩,
    ⟨13, 6, false, ((mkRat (820103) 1000000))⟩,
    ⟨30, 8, true, ((mkRat (84741) 125000))⟩,
    ⟨14, 11, true, ((mkRat (440157) 500000))⟩,
    ⟨15, 12, true, ((mkRat (342943) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (866573) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (132403) 500000))⟩,
    ⟨20, 4, true, ((mkRat (63447) 250000))⟩,
    ⟨21, 7, true, ((mkRat (132427) 500000))⟩,
    ⟨22, 5, true, ((mkRat (48561) 250000))⟩,
    ⟨24, 13, true, ((mkRat (182771) 250000))⟩,
    ⟨25, 12, false, ((mkRat (343517) 500000))⟩,
    ⟨26, 6, true, ((mkRat (277003) 500000))⟩,
    ⟨27, 1, false, ((mkRat (13379) 15625))⟩,
    ⟨28, 3, false, ((mkRat (392281) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (27153) 250000))⟩,
    ⟨3, 2, false, ((mkRat (17097) 62500))⟩,
    ⟨3, 9, true, ((mkRat (767631) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (27153) 250000))⟩,
    ⟨6, 10, false, ((mkRat (109919) 125000))⟩,
    ⟨7, 8, true, ((mkRat (679263) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (541871) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (851219) 1000000))⟩,
    ⟨10, 9, false, ((mkRat (879337) 1000000))⟩,
    ⟨11, 1, true, ((mkRat (470381) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (61289) 125000))⟩,
    ⟨12, 4, false, ((mkRat (105701) 200000))⟩,
    ⟨13, 6, false, ((mkRat (409983) 500000))⟩,
    ⟨30, 8, true, ((mkRat (680687) 1000000))⟩,
    ⟨31, 10, true, ((mkRat (543297) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (110471) 125000))⟩,
    ⟨15, 12, true, ((mkRat (34637) 100000))⟩,
    ⟨16, 13, false, ((mkRat (216131) 250000))⟩,
    ⟨18, 5, true, ((mkRat (97697) 500000))⟩,
    ⟨19, 7, true, ((mkRat (267543) 1000000))⟩,
    ⟨20, 4, true, ((mkRat (128507) 500000))⟩,
    ⟨24, 13, true, ((mkRat (731619) 1000000))⟩,
    ⟨25, 12, false, ((mkRat (137189) 200000))⟩,
    ⟨26, 6, true, ((mkRat (556989) 1000000))⟩,
    ⟨27, 0, true, ((mkRat (470381) 1000000))⟩,
    ⟨27, 1, false, ((mkRat (851219) 1000000))⟩,
    ⟨28, 3, false, ((mkRat (97989) 250000))⟩],
    [((mkRat (470381) 1000000), (mkRat (851219) 1000000)), ((mkRat (470381) 1000000), (mkRat (851219) 1000000)), ((mkRat (27153) 250000), (mkRat (17097) 62500)), ((mkRat (27153) 250000), (mkRat (97989) 250000)), ((mkRat (128507) 500000), (mkRat (105701) 200000)), ((mkRat (97697) 500000), (mkRat (61289) 125000)), ((mkRat (556989) 1000000), (mkRat (409983) 500000)), ((mkRat (267543) 1000000), (mkRat (128857) 250000)), ((mkRat (680687) 1000000), 1), ((mkRat (767631) 1000000), (mkRat (879337) 1000000)), ((mkRat (543297) 1000000), (mkRat (109919) 125000)), ((mkRat (110471) 125000), 1), ((mkRat (34637) 100000), (mkRat (137189) 200000)), ((mkRat (731619) 1000000), (mkRat (216131) 250000))]⟩⟩

def bittt_node_rmmppppmpppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-635255003) 12500000000)),
    .box (0, 3, 6) true ((mkRat (-1351239399) 31250000000)),
    .box (0, 3, 9) true ((mkRat (-6799717167) 12500000000)),
    .box (0, 4, 6) false ((mkRat (-22185243927) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-469664441) 62500000000)),
    .box (0, 6, 7) true ((mkRat (87865976941) 1000000000000)),
    .box (0, 6, 8) true ((mkRat (-4875801487) 125000000000)),
    .box (0, 6, 9) true ((mkRat (-53948475731) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-19303093263) 100000000000)),
    .box (1, 3, 9) true ((mkRat (-8048651879) 100000000000)),
    .box (1, 5, 7) true ((mkRat (-112932823) 2000000000)),
    .box (1, 5, 8) true ((mkRat (-44359940853) 500000000000)),
    .box (1, 5, 9) true ((mkRat (-53470253537) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-482071921) 4000000000)),
    .box (1, 6, 8) true ((mkRat (-190639842199) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-1823999507) 100000000000)),
    .box (2, 5, 6) false ((mkRat (28962314029) 500000000000)),
    .box (2, 5, 7) false ((mkRat (1252256653) 125000000000)),
    .box (2, 5, 8) false ((mkRat (5484581387) 125000000000)),
    .box (2, 7, 9) true ((mkRat (17844767827) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-4002109273) 50000000000)),
    .box (3, 5, 8) false ((mkRat (-2358985633) 12500000000)),
    .box (3, 5, 9) false ((mkRat (-8850822893) 200000000000)),
    .box (3, 6, 8) false ((mkRat (5779956543) 125000000000)),
    .box (4, 5, 7) true ((mkRat (-115432971347) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (14665185257) 200000000000)),
    .box (4, 6, 7) true ((mkRat (-20227351221) 500000000000)),
    .box (5, 7, 9) true ((mkRat (16545075127) 250000000000)),
    .box (6, 7, 9) true ((mkRat (671538563) 31250000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 8), [6], 9, ((5, 8, 9), true)⟩ false ((mkRat (81477341229) 125000000000)),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 5, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (470381) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (60447251167) 500000000000))),
    (.floor (0, 1, 7) false, ((mkRat (320182231747) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (470381) 1000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (13949682067) 15625000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (84006396707) 250000000000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (162436353589) 1000000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (460002983997) 1000000000000))),
    (.floor (1, 2, 8) true, ((mkRat (112501494151) 250000000000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 4, 6) false, ((mkRat (119340312501) 1000000000000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (49665618239) 250000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (724573785961) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (851219) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (748508361803) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (61762714591) 62500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (201351555889) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (235247856559) 250000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (20672601539) 25000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (197726904921) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (229156515457) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (24480130937) 31250000000))),
    (.cap (0, 6, 7) true .box, ((mkRat (538913400501) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (167854132541) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (30829) 40000))),
    (.cap (3, 4, 7) false .box, ((mkRat (6870150163) 10000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (8587854839) 12500000000))),
    (.cap (4, 6, 7) true .box, ((mkRat (119760173273) 200000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [21, 6, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (153447) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [31, 24, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (15267) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [62, 34, 44], ⟨areaIndex (3, 7, 9), false, ((mkRat (62627) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 12, 5, 9, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (90491) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [5, 14, 6, 12, 51], ⟨areaIndex (0, 4, 5), true, ((mkRat (100193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 13, 8, 69, 56], ⟨areaIndex (0, 3, 5), true, ((mkRat (2919) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 14, 70, 12, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (75901) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 13, 8, 14, 59], ⟨areaIndex (0, 3, 5), true, ((mkRat (33953) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [10, 14, 72, 17, 53], ⟨areaIndex (0, 5, 8), true, ((mkRat (47909) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 14, 72, 18, 53], ⟨areaIndex (0, 5, 9), true, ((mkRat (47909) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 7, 8, 9⟩), [9, 19, 11, 17, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (68589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [31, 0, 24, 7, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (37763) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [32, 76, 31, 9, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (5931) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [33, 9, 38, 7, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (294003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 11, 39, 9, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (68589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [38, 75, 9, 48, 67], ⟨areaIndex (0, 7, 8), true, ((mkRat (30857) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [20, 14, 29, 3, 21, 9, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (146191) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [20, 15, 30, 3, 24, 68, 53], ⟨areaIndex (1, 2, 6), true, ((mkRat (33759) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [66, 15, 31, 3, 24, 12, 53], ⟨areaIndex (1, 4, 6), true, ((mkRat (22693) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [81, 15, 35, 3, 24, 14, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (98351) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 7), [13, 22, 15, 21, 14, 82, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (14023) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 8), [13, 23, 16, 21, 73, 82, 49], ⟨areaIndex (5, 6, 8), true, ((mkRat (55713) 500000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [85, 66, 41, 81, 40, 24, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (13103) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [80, 34, 48, 7, 19, 78, 63], ⟨areaIndex (0, 7, 9), true, ((mkRat (90767) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [10, 44, 19, 78, 11, 43, 57], ⟨areaIndex (3, 8, 9), true, ((mkRat (85327) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 44, 9, 27, 3, 34, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (35827) 200000))⟩⟩,
    ⟨.relation (.six 5 9 0 3 7 8), [9, 46, 38, 74, 80, 36, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (30951) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 8 9), [89, 15, 19, 77, 11, 47, 54], ⟨areaIndex (6, 7, 9), true, ((mkRat (13091) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 48, 78, 19, 9, 45, 57], ⟨areaIndex (3, 8, 9), true, ((mkRat (95411) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [84, 2, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (62449) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 52, 76], ⟨areaIndex (0, 4, 6), false, ((mkRat (706389) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [87, 71, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (46979) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [44, 90, 88], ⟨areaIndex (0, 4, 7), true, ((mkRat (453669) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 13, 85], ⟨areaIndex (0, 6, 7), true, ((mkRat (37273) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 24, 83], ⟨areaIndex (1, 3, 4), true, ((mkRat (45943) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 79, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (161589) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 93, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (188411) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 77, 85], ⟨areaIndex (3, 5, 7), true, ((mkRat (80951) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [44, 42, 92], ⟨areaIndex (4, 6, 7), true, ((mkRat (31691) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [49, 21, 6, 2, 76, 24, 30], ⟨areaIndex (3, 5, 6), true, ((mkRat (105297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 81, 72, 2, 90, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (107793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, false⟩, [52, 31, 96, 76, 53, 97], ⟨areaIndex (0, 6, 7), false, ((mkRat (6113) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [52, 31, 96, 76, 9, 100], ⟨areaIndex (3, 6, 7), true, ((mkRat (127061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [52, 31, 96, 76, 10, 101], ⟨areaIndex (3, 6, 8), true, ((mkRat (137311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [53, 102, 14, 72, 7, 97], ⟨areaIndex (0, 4, 5), true, ((mkRat (179589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [53, 107, 98, 76, 53], ⟨areaIndex (0, 3, 6), false, ((mkRat (190081) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 9, true⟩, [53, 107, 98, 76, 11, 88], ⟨areaIndex (0, 6, 9), true, ((mkRat (37437) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [53, 107, 98, 76, 1, 99, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (194643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 8, true⟩, [53, 107, 98, 76, 54, 38], ⟨areaIndex (3, 6, 8), false, ((mkRat (350207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [55, 37, 111, 76, 80, 38, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (24973) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [95, 87, 13, 109, 4, 28, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (106911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [58, 45, 19, 90, 9, 100, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (47919) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [58, 45, 19, 90, 98, 103, 114], ⟨areaIndex (6, 7, 9), true, ((mkRat (149197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 3, false⟩, [106, 85, 14, 13, 76, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (167883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 3, 8, true⟩, [106, 85, 14, 13, 54, 113, 38], ⟨areaIndex (3, 5, 8), false, ((mkRat (632011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [106, 85, 14, 13, 57, 64], ⟨areaIndex (4, 5, 7), false, ((mkRat (681873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [60, 31, 112, 24, 65, 4, 5], ⟨areaIndex (0, 2, 6), true, ((mkRat (174899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 4, false⟩, [60, 31, 112, 24, 1, 52], ⟨areaIndex (0, 4, 6), false, ((mkRat (175391) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 7, false⟩, [60, 31, 112, 24, 3, 53, 97], ⟨areaIndex (0, 6, 7), false, ((mkRat (4751) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [62, 44, 116, 34, 7, 97], ⟨areaIndex (0, 4, 9), true, ((mkRat (91133) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [119, 86, 108, 104, 62, 120, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (555943) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [44, 124, 88], ⟨areaIndex (0, 4, 7), true, ((mkRat (571) 1250))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [31, 24, 112], ⟨areaIndex (1, 3, 4), true, ((mkRat (380643) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 116, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (94419) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [44, 105, 91], ⟨areaIndex (4, 5, 7), true, ((mkRat (324597) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 42, 117], ⟨areaIndex (4, 6, 7), true, ((mkRat (335197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [3, 13, 94, 14, 123], ⟨areaIndex (0, 1, 5), true, ((mkRat (30949) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 126, 5, 9, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (37333) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 7⟩), [132, 13, 121, 14, 123], ⟨areaIndex (0, 2, 5), true, ((mkRat (53657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 14, 118, 126, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (99153) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 13, 76, 14, 123], ⟨areaIndex (0, 3, 5), true, ((mkRat (172809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 14, 135, 88, 53], ⟨areaIndex (0, 5, 9), true, ((mkRat (59543) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 7, 8, 9⟩), [9, 19, 11, 80, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (182377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [128, 76, 31, 9, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (68737) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 11, 93, 9, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (52331) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [34, 126, 44, 7, 62], ⟨areaIndex (0, 4, 9), true, ((mkRat (18269) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [104, 98, 138, 13, 110], ⟨areaIndex (5, 6, 7), true, ((mkRat (116221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 9⟩), [104, 111, 37, 13, 110], ⟨areaIndex (5, 6, 9), true, ((mkRat (21141) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [38, 137, 9, 48, 67], ⟨areaIndex (0, 7, 8), true, ((mkRat (6507) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [20, 14, 115, 3, 21, 9, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (76071) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [127, 98, 31, 3, 24, 126, 53], ⟨areaIndex (1, 4, 6), true, ((mkRat (115321) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [144, 98, 104, 3, 24, 14, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (4357) 40000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [141, 127, 130, 144, 129, 24, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (81367) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [127, 133, 7, 21, 1, 115, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (157209) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [128, 133, 126, 115, 9, 148, 52], ⟨areaIndex (2, 5, 7), true, ((mkRat (200839) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [143, 34, 48, 7, 19, 128, 63], ⟨areaIndex (0, 7, 9), true, ((mkRat (48499) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 48, 128, 19, 9, 45, 57], ⟨areaIndex (3, 8, 9), true, ((mkRat (199311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 133, 131], ⟨areaIndex (0, 1, 2), true, ((mkRat (32411) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [146, 131, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (325721) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [53, 135, 14], ⟨areaIndex (3, 5, 7), false, ((mkRat (269799) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [147, 134, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (11351) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [44, 140, 150], ⟨areaIndex (0, 4, 7), true, ((mkRat (234843) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 13, 141], ⟨areaIndex (0, 6, 7), true, ((mkRat (302221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [136, 13, 142], ⟨areaIndex (0, 6, 9), true, ((mkRat (317791) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 24, 145], ⟨areaIndex (1, 3, 4), true, ((mkRat (208321) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 139, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (98831) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [104, 138, 141], ⟨areaIndex (3, 5, 7), true, ((mkRat (22437) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [104, 37, 142], ⟨areaIndex (3, 5, 9), true, ((mkRat (152001) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 8, 7, 3) false)) ⟨areaIndex (3, 5, 9), areaIndex (3, 5, 7), areaIndex (5, 7, 9), (mkRat (1023) 1000)⟩, [162, 154], ⟨areaIndex (5, 7, 9), true, ((mkRat (143651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 144, 135, 131, 140, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (10903) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [52, 31, 155, 76, 9, 160], ⟨areaIndex (3, 6, 7), true, ((mkRat (70423) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [53, 161, 14, 135, 7, 156], ⟨areaIndex (0, 4, 5), true, ((mkRat (40773) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [53, 161, 14, 135, 11, 150], ⟨areaIndex (0, 5, 9), true, ((mkRat (121759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [53, 161, 14, 135, 52, 160], ⟨areaIndex (3, 4, 5), false, ((mkRat (115449) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [53, 165, 157, 76, 53], ⟨areaIndex (0, 3, 6), false, ((mkRat (18117) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [55, 37, 158, 76, 143, 38, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (25209) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 2, false⟩, [122, 147, 13, 166, 5, 121], ⟨areaIndex (0, 2, 5), true, ((mkRat (113177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [122, 147, 13, 166, 7, 76], ⟨areaIndex (0, 3, 5), true, ((mkRat (86607) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [122, 147, 13, 166, 4, 28, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (53503) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [58, 45, 19, 140, 157, 130, 170], ⟨areaIndex (6, 7, 9), true, ((mkRat (152567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 1, true⟩, [123, 141, 14, 13, 153, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (63217) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [123, 141, 14, 13, 57, 125], ⟨areaIndex (4, 5, 7), false, ((mkRat (166649) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [60, 31, 145, 24, 152, 4, 5], ⟨areaIndex (0, 2, 6), true, ((mkRat (177283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 7, false⟩, [60, 31, 145, 24, 3, 53, 156], ⟨areaIndex (0, 6, 7), false, ((mkRat (472881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [168, 147, 104, 31, 7, 172], ⟨areaIndex (0, 3, 6), true, ((mkRat (190761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [62, 44, 139, 34, 7, 156], ⟨areaIndex (0, 4, 9), true, ((mkRat (92217) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 4, true⟩, [154, 141, 165, 104, 168, 160], ⟨areaIndex (3, 4, 6), false, ((mkRat (263129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [154, 141, 165, 104, 62, 176], ⟨areaIndex (4, 6, 7), false, ((mkRat (273811) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [146, 175, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (328359) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [149, 171, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (50877) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [44, 180, 150], ⟨areaIndex (0, 4, 7), true, ((mkRat (47143) 100000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [167, 13, 142], ⟨areaIndex (0, 6, 9), true, ((mkRat (20029) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [44, 164, 163], ⟨areaIndex (4, 5, 7), true, ((mkRat (345681) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 42, 174], ⟨areaIndex (4, 6, 7), true, ((mkRat (338567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [3, 13, 183, 14, 178], ⟨areaIndex (0, 1, 5), true, ((mkRat (63773) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 7⟩), [184, 13, 177, 14, 178], ⟨areaIndex (0, 2, 5), true, ((mkRat (3591) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 13, 179, 166, 122], ⟨areaIndex (0, 3, 5), true, ((mkRat (8689) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 14, 191, 185, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (204807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 13, 179, 14, 178], ⟨areaIndex (0, 3, 5), true, ((mkRat (174003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 14, 193, 150, 53], ⟨areaIndex (0, 5, 9), true, ((mkRat (122047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 193, 104, 7, 168], ⟨areaIndex (0, 3, 6), true, ((mkRat (23861) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [160, 195, 31, 9, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (5667) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 11, 151, 9, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (43117) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [34, 185, 44, 7, 62], ⟨areaIndex (0, 4, 9), true, ((mkRat (18467) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [104, 157, 196, 13, 169], ⟨areaIndex (5, 6, 7), true, ((mkRat (124189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 9⟩), [104, 186, 37, 13, 169], ⟨areaIndex (5, 6, 9), true, ((mkRat (116997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [38, 150, 9, 48, 67], ⟨areaIndex (0, 7, 8), true, ((mkRat (5151) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [20, 14, 173, 3, 21, 9, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (76091) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [159, 157, 31, 3, 24, 185, 53], ⟨areaIndex (1, 4, 6), true, ((mkRat (61937) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [202, 157, 104, 3, 24, 14, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (109703) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [199, 159, 188, 202, 187, 24, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (175697) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [159, 190, 7, 21, 1, 173, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (165477) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [160, 190, 185, 173, 9, 206, 52], ⟨areaIndex (2, 5, 7), true, ((mkRat (213229) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [201, 34, 48, 7, 19, 160, 63], ⟨areaIndex (0, 7, 9), true, ((mkRat (196677) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 48, 160, 19, 9, 45, 57], ⟨areaIndex (3, 8, 9), true, ((mkRat (100551) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 190, 189], ⟨areaIndex (0, 1, 2), true, ((mkRat (167729) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [204, 189, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (330249) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [206, 190, 192], ⟨areaIndex (0, 2, 4), true, ((mkRat (121299) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [207, 190, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (421141) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [160, 7, 53], ⟨areaIndex (0, 4, 7), true, ((mkRat (482697) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [53, 193, 14], ⟨areaIndex (3, 5, 7), false, ((mkRat (134601) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [205, 192, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (14797) 31250))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 13, 199], ⟨areaIndex (0, 6, 7), true, ((mkRat (310189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [194, 13, 200], ⟨areaIndex (0, 6, 9), true, ((mkRat (83011) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 24, 203], ⟨areaIndex (1, 3, 4), true, ((mkRat (108437) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 197, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (80317) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [104, 196, 199], ⟨areaIndex (3, 5, 7), true, ((mkRat (371161) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [104, 37, 200], ⟨areaIndex (3, 5, 9), true, ((mkRat (157647) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 8, 7, 3) false)) ⟨areaIndex (3, 5, 9), areaIndex (3, 5, 7), areaIndex (5, 7, 9), (mkRat (1023) 1000)⟩, [222, 215], ⟨areaIndex (5, 7, 9), true, ((mkRat (29871) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [49, 21, 190, 189, 195, 24, 30], ⟨areaIndex (3, 5, 6), true, ((mkRat (26391) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 202, 193, 189, 198, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (27347) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [52, 31, 216, 195, 9, 220], ⟨areaIndex (3, 6, 7), true, ((mkRat (28577) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [53, 221, 14, 193, 7, 214], ⟨areaIndex (0, 4, 5), true, ((mkRat (51843) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 9, true⟩, [53, 221, 14, 193, 11, 208], ⟨areaIndex (0, 5, 9), true, ((mkRat (61313) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [53, 226, 217, 195, 53], ⟨areaIndex (0, 3, 6), false, ((mkRat (352333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 7, false⟩, [53, 226, 217, 195, 53], ⟨areaIndex (0, 6, 7), false, ((mkRat (235817) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [55, 37, 218, 195, 201, 38, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (50539) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [122, 205, 13, 227, 7, 195], ⟨areaIndex (0, 3, 5), true, ((mkRat (174771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [58, 45, 19, 198, 217, 188, 231], ⟨areaIndex (6, 7, 9), true, ((mkRat (154097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 1, true⟩, [230, 199, 14, 13, 211, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (2004) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 2, false⟩, [230, 199, 14, 13, 177, 213], ⟨areaIndex (0, 2, 5), true, ((mkRat (118001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 3, 4, true⟩, [230, 199, 14, 13, 52, 181, 220], ⟨areaIndex (3, 4, 5), false, ((mkRat (571181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [230, 199, 14, 13, 57, 182], ⟨areaIndex (4, 5, 7), false, ((mkRat (663117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [60, 31, 203, 24, 210, 4, 212], ⟨areaIndex (0, 2, 6), true, ((mkRat (180907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [236, 205, 224, 31, 7, 232], ⟨areaIndex (0, 3, 6), true, ((mkRat (193457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [62, 44, 197, 34, 7, 214], ⟨areaIndex (0, 4, 9), true, ((mkRat (37239) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 4, true⟩, [215, 199, 226, 224, 236, 220], ⟨areaIndex (3, 4, 6), false, ((mkRat (248703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [215, 199, 226, 224, 62, 237], ⟨areaIndex (4, 6, 7), false, ((mkRat (545971) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [204, 234, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (330959) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [207, 235, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (42423) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [53, 226, 239], ⟨areaIndex (0, 6, 7), false, ((mkRat (93813) 200000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [228, 13, 200], ⟨areaIndex (0, 6, 9), true, ((mkRat (332623) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [44, 225, 223], ⟨areaIndex (4, 5, 7), true, ((mkRat (351743) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 42, 233], ⟨areaIndex (4, 6, 7), true, ((mkRat (340097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [3, 13, 243, 14, 245], ⟨areaIndex (0, 1, 5), true, ((mkRat (129099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 7⟩), [244, 13, 238, 14, 245], ⟨areaIndex (0, 2, 5), true, ((mkRat (59989) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 13, 239, 227, 122], ⟨areaIndex (0, 3, 5), true, ((mkRat (17553) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 14, 251, 214, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (208287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 13, 239, 14, 245], ⟨areaIndex (0, 3, 5), true, ((mkRat (175953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 14, 253, 208, 53], ⟨areaIndex (0, 5, 9), true, ((mkRat (61551) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 253, 224, 7, 236], ⟨areaIndex (0, 3, 6), true, ((mkRat (193649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [220, 255, 31, 9, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (144007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 11, 209, 9, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (108453) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [224, 217, 256, 13, 229], ⟨areaIndex (5, 6, 7), true, ((mkRat (32737) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 9⟩), [224, 246, 37, 13, 229], ⟨areaIndex (5, 6, 9), true, ((mkRat (62103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [38, 208, 9, 48, 67], ⟨areaIndex (0, 7, 8), true, ((mkRat (165329) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [219, 217, 31, 3, 24, 214, 53], ⟨areaIndex (1, 4, 6), true, ((mkRat (259759) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [202, 217, 224, 3, 24, 14, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (22263) 200000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [258, 219, 248, 202, 247, 24, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (183291) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [219, 250, 7, 21, 1, 173, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (170367) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [220, 250, 214, 173, 9, 264, 52], ⟨areaIndex (2, 5, 7), true, ((mkRat (22067) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [260, 34, 48, 7, 19, 220, 63], ⟨areaIndex (0, 7, 9), true, ((mkRat (24699) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 8 9), [209, 217, 19, 256, 11, 231, 54], ⟨areaIndex (6, 7, 9), true, ((mkRat (15507) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 48, 220, 19, 9, 45, 57], ⟨areaIndex (3, 8, 9), true, ((mkRat (201737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 250, 249], ⟨areaIndex (0, 1, 2), true, ((mkRat (342077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [262, 249, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (166707) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [264, 250, 252], ⟨areaIndex (0, 2, 4), true, ((mkRat (62329) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [265, 250, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (27103) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [220, 7, 53], ⟨areaIndex (0, 4, 7), true, ((mkRat (244479) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [53, 253, 14], ⟨areaIndex (3, 5, 7), false, ((mkRat (268227) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [263, 252, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (242289) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 13, 258], ⟨areaIndex (0, 6, 7), true, ((mkRat (79237) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [254, 13, 259], ⟨areaIndex (0, 6, 9), true, ((mkRat (85077) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 24, 261], ⟨areaIndex (1, 3, 4), true, ((mkRat (445759) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 257, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (201453) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [224, 256, 258], ⟨areaIndex (3, 5, 7), true, ((mkRat (380519) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [224, 37, 259], ⟨areaIndex (3, 5, 9), true, ((mkRat (32277) 100000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [44, 42, 267], ⟨areaIndex (4, 6, 7), true, ((mkRat (34107) 100000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 8, 7, 3) false)) ⟨areaIndex (3, 5, 9), areaIndex (3, 5, 7), areaIndex (5, 7, 9), (mkRat (1023) 1000)⟩, [281, 274], ⟨areaIndex (5, 7, 9), true, ((mkRat (153511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [49, 21, 250, 249, 255, 24, 30], ⟨areaIndex (3, 5, 6), true, ((mkRat (52959) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 202, 253, 249, 240, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (109661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [52, 31, 275, 255, 9, 279], ⟨areaIndex (3, 6, 7), true, ((mkRat (72133) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [53, 280, 14, 253, 53], ⟨areaIndex (0, 3, 5), false, ((mkRat (20743) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [53, 280, 14, 253, 7, 273], ⟨areaIndex (0, 4, 5), true, ((mkRat (209909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [53, 286, 276, 255, 53], ⟨areaIndex (0, 3, 6), false, ((mkRat (344193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 7, false⟩, [53, 286, 276, 255, 53], ⟨areaIndex (0, 6, 7), false, ((mkRat (116873) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [55, 37, 277, 255, 260, 38, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (50567) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [58, 45, 19, 240, 276, 282, 291], ⟨areaIndex (6, 7, 9), true, ((mkRat (3881) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 1, true⟩, [290, 258, 14, 13, 270, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (65011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 2, false⟩, [290, 258, 14, 13, 238, 272], ⟨areaIndex (0, 2, 5), true, ((mkRat (24451) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 3, false⟩, [290, 258, 14, 13, 255, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (176583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 3, 4, true⟩, [290, 258, 14, 13, 52, 241, 279], ⟨areaIndex (3, 4, 5), false, ((mkRat (564353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [290, 258, 14, 13, 57, 242], ⟨areaIndex (4, 5, 7), false, ((mkRat (660543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [60, 31, 261, 24, 269, 4, 271], ⟨areaIndex (0, 2, 6), true, ((mkRat (36737) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [296, 263, 284, 31, 7, 295], ⟨areaIndex (0, 3, 6), true, ((mkRat (12291) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [62, 44, 257, 34, 7, 273], ⟨areaIndex (0, 4, 9), true, ((mkRat (187043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 4, true⟩, [274, 258, 286, 284, 296, 279], ⟨areaIndex (3, 4, 6), false, ((mkRat (235619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [274, 258, 286, 284, 62, 297], ⟨areaIndex (4, 6, 7), false, ((mkRat (136063) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [262, 293, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (334337) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [265, 294, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (17437) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [52, 31, 299], ⟨areaIndex (0, 4, 6), false, ((mkRat (174637) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [53, 286, 299], ⟨areaIndex (0, 6, 7), false, ((mkRat (92897) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [284, 37, 259], ⟨areaIndex (3, 5, 9), true, ((mkRat (80781) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [44, 285, 283], ⟨areaIndex (4, 5, 7), true, ((mkRat (89043) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 42, 292], ⟨areaIndex (4, 6, 7), true, ((mkRat (8531) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [3, 13, 303, 14, 306], ⟨areaIndex (0, 1, 5), true, ((mkRat (16381) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 7⟩), [304, 13, 298, 14, 306], ⟨areaIndex (0, 2, 5), true, ((mkRat (124059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 13, 299, 288, 305], ⟨areaIndex (0, 3, 5), true, ((mkRat (5561) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 14, 312, 273, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (105561) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 13, 299, 14, 306], ⟨areaIndex (0, 3, 5), true, ((mkRat (22291) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 14, 314, 266, 53], ⟨areaIndex (0, 5, 9), true, ((mkRat (24777) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 314, 284, 7, 296], ⟨areaIndex (0, 3, 6), true, ((mkRat (12309) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [279, 316, 31, 9, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (145609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 11, 268, 9, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (108687) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [307, 13, 284, 315, 287], ⟨areaIndex (5, 6, 9), true, ((mkRat (813) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [284, 276, 317, 13, 289], ⟨areaIndex (5, 6, 7), true, ((mkRat (136877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [38, 266, 9, 48, 67], ⟨areaIndex (0, 7, 8), true, ((mkRat (165499) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [278, 276, 31, 3, 24, 273, 53], ⟨areaIndex (1, 4, 6), true, ((mkRat (16803) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [202, 276, 284, 3, 24, 14, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (28183) 250000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [320, 278, 309, 202, 308, 24, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (189521) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [278, 311, 7, 21, 1, 173, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (174197) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [279, 311, 273, 173, 9, 325, 52], ⟨areaIndex (2, 5, 7), true, ((mkRat (112931) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [321, 34, 48, 7, 19, 279, 63], ⟨areaIndex (0, 7, 9), true, ((mkRat (98897) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 8 9), [268, 276, 19, 317, 11, 291, 54], ⟨areaIndex (6, 7, 9), true, ((mkRat (2452) 15625))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 48, 279, 19, 9, 45, 57], ⟨areaIndex (3, 8, 9), true, ((mkRat (201871) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 311, 310], ⟨areaIndex (0, 1, 2), true, ((mkRat (348107) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [323, 310, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (16839) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [325, 311, 313], ⟨areaIndex (0, 2, 4), true, ((mkRat (254689) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [326, 311, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (442921) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 52, 316], ⟨areaIndex (0, 4, 6), false, ((mkRat (34913) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [279, 7, 53], ⟨areaIndex (0, 4, 7), true, ((mkRat (490279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [53, 314, 14], ⟨areaIndex (3, 5, 7), false, ((mkRat (534079) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [324, 313, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (493643) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 13, 320], ⟨areaIndex (0, 6, 7), true, ((mkRat (322877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [315, 13, 319], ⟨areaIndex (0, 6, 9), true, ((mkRat (69393) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 24, 322], ⟨areaIndex (1, 3, 4), true, ((mkRat (7107) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 318, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (201687) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [284, 317, 320], ⟨areaIndex (3, 5, 7), true, ((mkRat (97101) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [284, 37, 319], ⟨areaIndex (3, 5, 9), true, ((mkRat (164499) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [44, 42, 328], ⟨areaIndex (4, 6, 7), true, ((mkRat (21433) 62500))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 8, 7, 3) false)) ⟨areaIndex (3, 5, 9), areaIndex (3, 5, 7), areaIndex (5, 7, 9), (mkRat (1023) 1000)⟩, [343, 336], ⟨areaIndex (5, 7, 9), true, ((mkRat (157237) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [332], ⟨areaIndex (0, 1, 3), true, ((mkRat (254689) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [49, 21, 311, 310, 316, 24, 30], ⟨areaIndex (3, 5, 6), true, ((mkRat (106341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 202, 314, 310, 300, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (109813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [52, 31, 337, 316, 9, 341], ⟨areaIndex (3, 6, 7), true, ((mkRat (72851) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [53, 342, 14, 314, 53], ⟨areaIndex (0, 3, 5), false, ((mkRat (324003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [53, 342, 14, 314, 7, 335], ⟨areaIndex (0, 4, 5), true, ((mkRat (211643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [53, 349, 338, 316, 53], ⟨areaIndex (0, 3, 6), false, ((mkRat (84207) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 7, false⟩, [53, 349, 338, 316, 53], ⟨areaIndex (0, 6, 7), false, ((mkRat (462761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 7, true⟩, [53, 349, 338, 316, 53], ⟨areaIndex (3, 6, 7), false, ((mkRat (142793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [55, 37, 339, 316, 321, 38, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (101153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 7, false⟩, [334, 324, 13, 351, 335, 353], ⟨areaIndex (0, 5, 7), false, ((mkRat (105113) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [334, 324, 13, 351, 4, 28, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (1673) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 1, true⟩, [353, 320, 14, 13, 331, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (33007) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 2, false⟩, [353, 320, 14, 13, 298, 333], ⟨areaIndex (0, 2, 5), true, ((mkRat (125927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 3, false⟩, [353, 320, 14, 13, 316, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (3581) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 3, 4, true⟩, [353, 320, 14, 13, 52, 301, 341], ⟨areaIndex (3, 4, 5), false, ((mkRat (557297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [353, 320, 14, 13, 57, 302], ⟨areaIndex (4, 5, 7), false, ((mkRat (657579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [60, 31, 322, 24, 330, 4, 332], ⟨areaIndex (0, 2, 6), true, ((mkRat (186009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [361, 324, 347, 31, 7, 360], ⟨areaIndex (0, 3, 6), true, ((mkRat (40047) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, false⟩, [361, 324, 347, 31, 53, 335, 356], ⟨areaIndex (0, 6, 7), false, ((mkRat (14339) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [62, 44, 318, 34, 7, 335], ⟨areaIndex (0, 4, 9), true, ((mkRat (93611) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 4, true⟩, [336, 320, 349, 347, 361, 341], ⟨areaIndex (3, 4, 6), false, ((mkRat (22319) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [336, 320, 349, 347, 62, 362], ⟨areaIndex (4, 6, 7), false, ((mkRat (542193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 3, 7, true⟩, [368, 328, 44, 42, 62, 354], ⟨areaIndex (3, 7, 9), false, ((mkRat (500319) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [323, 358, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (2111) 6250))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [326, 359, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (444789) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [52, 31, 364], ⟨areaIndex (0, 4, 6), false, ((mkRat (694969) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [347, 37, 319], ⟨areaIndex (3, 5, 9), true, ((mkRat (329421) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [44, 348, 345], ⟨areaIndex (4, 5, 7), true, ((mkRat (7201) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [3, 13, 370, 14, 365], ⟨areaIndex (0, 1, 5), true, ((mkRat (16669) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 7⟩), [371, 13, 363, 14, 365], ⟨areaIndex (0, 2, 5), true, ((mkRat (127851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 13, 364, 351, 372], ⟨areaIndex (0, 3, 5), true, ((mkRat (180449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 14, 377, 335, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (106467) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 13, 364, 14, 365], ⟨areaIndex (0, 3, 5), true, ((mkRat (45311) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 14, 379, 327, 53], ⟨areaIndex (0, 5, 9), true, ((mkRat (62323) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [30, 346, 24, 4, 352], ⟨areaIndex (1, 2, 3), true, ((mkRat (166319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 379, 347, 7, 361], ⟨areaIndex (0, 3, 6), true, ((mkRat (200601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [341, 382, 31, 9, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (29439) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 11, 329, 9, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (217473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [373, 13, 347, 380, 350], ⟨areaIndex (5, 6, 9), true, ((mkRat (27093) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [347, 338, 383, 13, 352], ⟨areaIndex (5, 6, 7), true, ((mkRat (142577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [38, 327, 9, 48, 369], ⟨areaIndex (0, 7, 8), true, ((mkRat (165767) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [381, 14, 357, 3, 21, 9, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (152693) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [340, 338, 31, 3, 24, 335, 53], ⟨areaIndex (1, 4, 6), true, ((mkRat (137963) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [388, 338, 347, 3, 24, 14, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (57113) 500000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [386, 340, 344, 388, 374, 24, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (195527) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [340, 376, 7, 21, 1, 357, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (35511) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [341, 376, 335, 357, 9, 392, 52], ⟨areaIndex (2, 5, 7), true, ((mkRat (230003) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [387, 34, 48, 7, 19, 341, 63], ⟨areaIndex (0, 7, 9), true, ((mkRat (197893) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 8 9), [329, 338, 19, 383, 11, 355, 54], ⟨areaIndex (6, 7, 9), true, ((mkRat (9901) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 48, 341, 19, 9, 45, 57], ⟨areaIndex (3, 8, 9), true, ((mkRat (201919) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 376, 375], ⟨areaIndex (0, 1, 2), true, ((mkRat (354203) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [390, 375, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (170289) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [392, 376, 378], ⟨areaIndex (0, 2, 4), true, ((mkRat (25917) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [393, 376, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (225427) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 52, 382], ⟨areaIndex (0, 4, 6), false, ((mkRat (694603) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [341, 7, 53], ⟨areaIndex (0, 4, 7), true, ((mkRat (490747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [53, 379, 14], ⟨areaIndex (3, 5, 7), false, ((mkRat (531163) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [391, 378, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (501461) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [368, 401, 338], ⟨areaIndex (0, 4, 7), false, ((mkRat (913919) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 13, 386], ⟨areaIndex (0, 6, 7), true, ((mkRat (328577) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [380, 13, 385], ⟨areaIndex (0, 6, 9), true, ((mkRat (353111) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 24, 389], ⟨areaIndex (1, 3, 4), true, ((mkRat (230963) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 384, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (403473) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [347, 383, 386], ⟨areaIndex (3, 5, 7), true, ((mkRat (396113) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [347, 37, 385], ⟨areaIndex (3, 5, 9), true, ((mkRat (167403) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [44, 42, 395], ⟨areaIndex (4, 6, 7), true, ((mkRat (10763) 31250))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 8, 7, 3) false)) ⟨areaIndex (3, 5, 9), areaIndex (3, 5, 7), areaIndex (5, 7, 9), (mkRat (1023) 1000)⟩, [411, 403], ⟨areaIndex (5, 7, 9), true, ((mkRat (160967) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [399], ⟨areaIndex (0, 1, 3), true, ((mkRat (25917) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [49, 21, 376, 375, 382, 24, 30], ⟨areaIndex (3, 5, 6), true, ((mkRat (10681) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 388, 379, 375, 366, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (109901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [52, 31, 404, 382, 9, 409], ⟨areaIndex (3, 6, 7), true, ((mkRat (29443) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [53, 410, 14, 379, 53], ⟨areaIndex (0, 3, 5), false, ((mkRat (158147) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [53, 410, 14, 379, 7, 402], ⟨areaIndex (0, 4, 5), true, ((mkRat (213523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [53, 417, 406, 382, 53], ⟨areaIndex (0, 3, 6), false, ((mkRat (65923) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 7, false⟩, [53, 417, 406, 382, 53], ⟨areaIndex (0, 6, 7), false, ((mkRat (457591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 7, true⟩, [53, 417, 406, 382, 53], ⟨areaIndex (3, 6, 7), false, ((mkRat (276229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [55, 37, 407, 382, 387, 38, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (101183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 7, false⟩, [401, 391, 13, 419, 402, 421], ⟨areaIndex (0, 5, 7), false, ((mkRat (20181) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [401, 391, 13, 419, 4, 28, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (107147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 1, true⟩, [421, 386, 14, 13, 398, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (134291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 2, false⟩, [421, 386, 14, 13, 363, 400], ⟨areaIndex (0, 2, 5), true, ((mkRat (64717) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 3, false⟩, [421, 386, 14, 13, 382, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (181817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 3, 4, true⟩, [421, 386, 14, 13, 52, 367, 409], ⟨areaIndex (3, 4, 5), false, ((mkRat (274941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [421, 386, 14, 13, 405, 368], ⟨areaIndex (4, 5, 7), false, ((mkRat (652627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [60, 31, 389, 24, 397, 4, 399], ⟨areaIndex (0, 2, 6), true, ((mkRat (37619) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [429, 391, 415, 31, 7, 428], ⟨areaIndex (0, 3, 6), true, ((mkRat (40833) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, false⟩, [429, 391, 415, 31, 53, 402, 424], ⟨areaIndex (0, 6, 7), false, ((mkRat (90311) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [62, 44, 384, 34, 7, 402], ⟨areaIndex (0, 4, 9), true, ((mkRat (37457) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 4, true⟩, [403, 386, 417, 415, 429, 409], ⟨areaIndex (3, 4, 6), false, ((mkRat (105287) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [403, 386, 417, 415, 62, 430], ⟨areaIndex (4, 6, 7), false, ((mkRat (107867) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 5, false⟩, [430, 413, 44, 416, 429, 403], ⟨areaIndex (3, 5, 9), false, ((mkRat (117093) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 3, 7, true⟩, [436, 395, 44, 42, 62, 422], ⟨areaIndex (3, 7, 9), false, ((mkRat (497717) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [390, 426, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (341517) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [393, 427, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (452437) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [52, 31, 432], ⟨areaIndex (0, 4, 6), false, ((mkRat (691039) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [415, 37, 385], ⟨areaIndex (3, 5, 9), true, ((mkRat (13411) 40000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [44, 416, 413], ⟨areaIndex (4, 5, 7), true, ((mkRat (90967) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [9, 1, 402, 414, 52], ⟨areaIndex (0, 1, 7), true, ((mkRat (161361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [444, 13, 439, 14, 433], ⟨areaIndex (0, 1, 5), true, ((mkRat (136803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 7⟩), [440, 13, 431, 14, 433], ⟨areaIndex (0, 2, 5), true, ((mkRat (1649) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 13, 432, 419, 441], ⟨areaIndex (0, 3, 5), true, ((mkRat (91617) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 14, 447, 402, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (13421) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 13, 432, 14, 433], ⟨areaIndex (0, 3, 5), true, ((mkRat (184981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 14, 449, 394, 53], ⟨areaIndex (0, 5, 9), true, ((mkRat (62793) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [30, 414, 24, 4, 420], ⟨areaIndex (1, 2, 3), true, ((mkRat (172487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 449, 415, 7, 429], ⟨areaIndex (0, 3, 6), true, ((mkRat (2047) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [409, 452, 31, 9, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (148889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 11, 396, 9, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (54377) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [442, 13, 415, 450, 418], ⟨areaIndex (5, 6, 9), true, ((mkRat (14099) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [415, 406, 453, 13, 420], ⟨areaIndex (5, 6, 7), true, ((mkRat (74241) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [38, 394, 9, 48, 438], ⟨areaIndex (0, 7, 8), true, ((mkRat (166653) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [451, 14, 425, 444, 21, 9, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (30771) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [408, 406, 31, 444, 24, 402, 53], ⟨areaIndex (1, 4, 6), true, ((mkRat (14119) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [458, 406, 415, 444, 24, 14, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (7269) 62500))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [456, 408, 412, 458, 443, 24, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (201651) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [408, 446, 7, 21, 1, 425, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (36167) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [409, 446, 402, 425, 9, 462, 52], ⟨areaIndex (2, 5, 7), true, ((mkRat (58517) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [414, 412, 408, 406, 1, 453, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (348257) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 8 9), [396, 406, 19, 453, 11, 423, 54], ⟨areaIndex (6, 7, 9), true, ((mkRat (31969) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 48, 409, 19, 9, 45, 405], ⟨areaIndex (3, 8, 9), true, ((mkRat (202527) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 446, 445], ⟨areaIndex (0, 1, 2), true, ((mkRat (361723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [460, 445, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (346107) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [462, 446, 448], ⟨areaIndex (0, 2, 4), true, ((mkRat (527491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [463, 446, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (114747) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 52, 452], ⟨areaIndex (0, 4, 6), false, ((mkRat (86313) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [409, 7, 53], ⟨areaIndex (0, 4, 7), true, ((mkRat (245423) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [53, 449, 14], ⟨areaIndex (3, 5, 7), false, ((mkRat (263713) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [37, 55, 452], ⟨areaIndex (0, 6, 9), false, ((mkRat (105841) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [461, 448, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (509387) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [436, 471, 406], ⟨areaIndex (0, 4, 7), false, ((mkRat (450631) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 13, 456], ⟨areaIndex (0, 6, 7), true, ((mkRat (167241) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [450, 13, 455], ⟨areaIndex (0, 6, 9), true, ((mkRat (44947) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 24, 459], ⟨areaIndex (1, 3, 4), true, ((mkRat (23419) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 454, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (100877) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [415, 453, 456], ⟨areaIndex (3, 5, 7), true, ((mkRat (404181) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [415, 37, 455], ⟨areaIndex (3, 5, 9), true, ((mkRat (213) 625))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [44, 42, 465], ⟨areaIndex (4, 6, 7), true, ((mkRat (69169) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (6, 7, 8, 9, 0) true)) ⟨areaIndex (0, 6, 7), areaIndex (0, 6, 9), areaIndex (6, 7, 9), (mkRat (1023) 1000)⟩, [477, 474], ⟨areaIndex (6, 7, 9), true, ((mkRat (40363) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 9, 8, 7, 6) false)) ⟨areaIndex (0, 6, 9), areaIndex (0, 6, 7), areaIndex (0, 7, 9), (mkRat (1023) 1000)⟩, [478, 433], ⟨areaIndex (0, 7, 9), true, ((mkRat (100429) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 7, 8, 9, 5) true)) ⟨areaIndex (3, 5, 7), areaIndex (3, 5, 9), areaIndex (3, 7, 9), (mkRat (1023) 1000)⟩, [481, 437], ⟨areaIndex (3, 7, 9), true, ((mkRat (21913) 100000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 8, 7, 3) false)) ⟨areaIndex (3, 5, 9), areaIndex (3, 5, 7), areaIndex (5, 7, 9), (mkRat (1023) 1000)⟩, [482, 473], ⟨areaIndex (5, 7, 9), true, ((mkRat (82547) 500000))⟩⟩,
    ⟨.relation (.contact 0), [469], ⟨areaIndex (0, 1, 3), true, ((mkRat (527491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [49, 21, 446, 445, 452, 24, 30], ⟨areaIndex (3, 5, 6), true, ((mkRat (13417) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 458, 449, 445, 434, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (110041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [52, 31, 475, 452, 9, 480], ⟨areaIndex (3, 6, 7), true, ((mkRat (4653) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [53, 481, 14, 449, 53], ⟨areaIndex (0, 3, 5), false, ((mkRat (154113) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [53, 481, 14, 449, 7, 472], ⟨areaIndex (0, 4, 5), true, ((mkRat (215823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [55, 37, 478, 452, 457, 38, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (101283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 7, false⟩, [471, 461, 13, 493, 472, 433], ⟨areaIndex (0, 5, 7), false, ((mkRat (192759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [471, 461, 13, 493, 4, 28, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (107231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 1, true⟩, [433, 456, 14, 13, 468, 444], ⟨areaIndex (0, 1, 5), true, ((mkRat (34437) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 2, false⟩, [433, 456, 14, 13, 431, 470], ⟨areaIndex (0, 2, 5), true, ((mkRat (133269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 3, false⟩, [433, 456, 14, 13, 452, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (185091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 3, 4, true⟩, [433, 456, 14, 13, 52, 435, 480], ⟨areaIndex (3, 4, 5), false, ((mkRat (541417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 6, false⟩, [433, 456, 14, 13, 471, 483], ⟨areaIndex (4, 5, 6), false, ((mkRat (334851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [433, 456, 14, 13, 476, 436], ⟨areaIndex (4, 5, 7), false, ((mkRat (320551) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [60, 31, 459, 24, 467, 4, 469], ⟨areaIndex (0, 2, 6), true, ((mkRat (47601) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [61, 491, 464, 24, 21, 496, 463], ⟨areaIndex (2, 5, 6), true, ((mkRat (29113) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [500, 461, 489, 31, 7, 499], ⟨areaIndex (0, 3, 6), true, ((mkRat (208787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, false⟩, [500, 461, 489, 31, 53, 472, 495], ⟨areaIndex (0, 6, 7), false, ((mkRat (443189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [500, 461, 489, 31, 480, 481], ⟨areaIndex (3, 6, 7), true, ((mkRat (74711) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [62, 44, 486, 34, 7, 472], ⟨areaIndex (0, 4, 9), true, ((mkRat (93649) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 4, true⟩, [473, 456, 507, 489, 500, 480], ⟨areaIndex (3, 4, 6), false, ((mkRat (24587) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [473, 456, 507, 489, 62, 502], ⟨areaIndex (4, 6, 7), false, ((mkRat (267097) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 5, false⟩, [502, 487, 44, 490, 500, 473], ⟨areaIndex (3, 5, 9), false, ((mkRat (460477) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [460, 497, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (86763) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [463, 498, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (460337) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [52, 31, 505], ⟨areaIndex (0, 4, 6), false, ((mkRat (686417) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [53, 507, 477], ⟨areaIndex (0, 3, 6), false, ((mkRat (321503) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 486, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (40513) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [489, 507, 456], ⟨areaIndex (3, 5, 7), true, ((mkRat (10131) 25000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [489, 37, 455], ⟨areaIndex (3, 5, 9), true, ((mkRat (170663) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [44, 490, 487], ⟨areaIndex (4, 5, 7), true, ((mkRat (73627) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 42, 484], ⟨areaIndex (4, 6, 7), true, ((mkRat (86863) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [9, 1, 472, 488, 52], ⟨areaIndex (0, 1, 7), true, ((mkRat (8183) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [521, 13, 512, 14, 506], ⟨areaIndex (0, 1, 5), true, ((mkRat (17689) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 7⟩), [513, 13, 503, 14, 506], ⟨areaIndex (0, 2, 5), true, ((mkRat (136553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 13, 505, 493, 514], ⟨areaIndex (0, 3, 5), true, ((mkRat (93303) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 14, 524, 472, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (216813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 13, 505, 14, 506], ⟨areaIndex (0, 3, 5), true, ((mkRat (189443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [11, 14, 526, 485, 53], ⟨areaIndex (0, 5, 9), true, ((mkRat (6369) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [30, 488, 24, 4, 515], ⟨areaIndex (1, 2, 3), true, ((mkRat (179487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 526, 489, 7, 500], ⟨areaIndex (0, 3, 6), true, ((mkRat (104767) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [518, 13, 489, 527, 492], ⟨areaIndex (5, 6, 9), true, ((mkRat (29469) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [31, 477, 520, 529, 514], ⟨areaIndex (3, 6, 7), true, ((mkRat (7569) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [489, 477, 531, 13, 515], ⟨areaIndex (5, 6, 7), true, ((mkRat (77729) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [31, 532, 489, 520, 501], ⟨areaIndex (3, 6, 7), true, ((mkRat (154551) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [528, 14, 496, 521, 21, 9, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (155419) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [479, 477, 31, 521, 24, 472, 53], ⟨areaIndex (1, 4, 6), true, ((mkRat (288989) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [534, 477, 489, 521, 24, 14, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (23781) 200000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [532, 479, 520, 534, 519, 24, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (208959) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [479, 523, 7, 21, 1, 496, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (92197) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 4 6 7), [520, 523, 477, 538, 472, 504, 514], ⟨areaIndex (2, 5, 7), true, ((mkRat (121123) 500000))⟩⟩,
    ⟨.relation (.six 5 7 0 1 3 4), [488, 519, 479, 14, 1, 517, 52], ⟨areaIndex (1, 5, 7), true, ((mkRat (139361) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [488, 520, 479, 477, 1, 533, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (71709) 200000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 8 9), [466, 477, 19, 533, 11, 494, 54], ⟨areaIndex (6, 7, 9), true, ((mkRat (80981) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [21, 523, 522], ⟨areaIndex (0, 1, 2), true, ((mkRat (74213) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [538, 523, 525], ⟨areaIndex (0, 2, 4), true, ((mkRat (3361) 6250))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [539, 523, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (471799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 52, 529], ⟨areaIndex (0, 4, 6), false, ((mkRat (68567) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [516, 7, 53], ⟨areaIndex (0, 4, 7), true, ((mkRat (492503) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [53, 526, 14], ⟨areaIndex (3, 5, 7), false, ((mkRat (130741) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [533, 53, 529], ⟨areaIndex (0, 6, 7), false, ((mkRat (220661) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [533, 529, 477], ⟨areaIndex (0, 3, 7), true, ((mkRat (698567) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [37, 55, 529], ⟨areaIndex (0, 6, 9), false, ((mkRat (524371) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [537, 546, 13], ⟨areaIndex (0, 4, 5), false, ((mkRat (383711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [510, 546, 477], ⟨areaIndex (0, 4, 7), false, ((mkRat (442691) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 13, 532], ⟨areaIndex (0, 6, 7), true, ((mkRat (170729) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 24, 535], ⟨areaIndex (1, 3, 4), true, ((mkRat (474989) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [489, 533, 532], ⟨areaIndex (3, 5, 7), true, ((mkRat (83469) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [489, 37, 530], ⟨areaIndex (3, 5, 9), true, ((mkRat (347681) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [44, 42, 542], ⟨areaIndex (4, 6, 7), true, ((mkRat (173981) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (6, 7, 8, 9, 0) true)) ⟨areaIndex (0, 6, 7), areaIndex (0, 6, 9), areaIndex (6, 7, 9), (mkRat (1023) 1000)⟩, [554, 551], ⟨areaIndex (6, 7, 9), true, ((mkRat (5201) 31250))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 7, 8, 9, 5) true)) ⟨areaIndex (3, 5, 7), areaIndex (3, 5, 9), areaIndex (3, 7, 9), (mkRat (1023) 1000)⟩, [556, 511], ⟨areaIndex (3, 7, 9), true, ((mkRat (229487) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 8, 7, 3) false)) ⟨areaIndex (3, 5, 9), areaIndex (3, 5, 7), areaIndex (5, 7, 9), (mkRat (1023) 1000)⟩, [557, 548], ⟨areaIndex (5, 7, 9), true, ((mkRat (21243) 125000))⟩⟩,
    ⟨.relation (.contact 0), [544], ⟨areaIndex (0, 1, 3), true, ((mkRat (3361) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [49, 21, 523, 522, 529, 24, 30], ⟨areaIndex (3, 5, 6), true, ((mkRat (107957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 534, 526, 522, 508, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (110217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [53, 556, 14, 526, 7, 547], ⟨areaIndex (0, 4, 5), true, ((mkRat (54733) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 7, true⟩, [53, 533, 554, 529, 53], ⟨areaIndex (3, 6, 7), false, ((mkRat (50883) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 7, false⟩, [546, 537, 13, 565, 547, 549], ⟨areaIndex (0, 5, 7), false, ((mkRat (180171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [546, 537, 13, 565, 4, 28, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (107331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 2, false⟩, [549, 532, 14, 13, 503, 545], ⟨areaIndex (0, 2, 5), true, ((mkRat (69773) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 3, false⟩, [549, 532, 14, 13, 529, 550], ⟨areaIndex (0, 3, 5), true, ((mkRat (47841) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 3, 4, true⟩, [549, 532, 14, 13, 52, 509, 516], ⟨areaIndex (3, 4, 5), false, ((mkRat (527791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 3, 7, true⟩, [549, 532, 14, 13, 53, 566], ⟨areaIndex (3, 5, 7), false, ((mkRat (129893) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 6, false⟩, [549, 532, 14, 13, 546, 558], ⟨areaIndex (4, 5, 6), false, ((mkRat (323361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 4, 7, false⟩, [549, 532, 14, 13, 553, 510], ⟨areaIndex (4, 5, 7), false, ((mkRat (781) 1250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 2, false⟩, [61, 533, 541, 24, 543, 4, 545], ⟨areaIndex (0, 2, 6), true, ((mkRat (194467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [571, 537, 563, 31, 7, 570], ⟨areaIndex (0, 3, 6), true, ((mkRat (216333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, false⟩, [571, 537, 563, 31, 52, 552], ⟨areaIndex (0, 4, 6), false, ((mkRat (679557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, false⟩, [571, 537, 563, 31, 53, 547, 567], ⟨areaIndex (0, 6, 7), false, ((mkRat (107439) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [571, 537, 563, 31, 516, 556], ⟨areaIndex (3, 6, 7), true, ((mkRat (78203) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 7, false⟩, [572, 532, 579, 563, 62, 574], ⟨areaIndex (4, 6, 7), false, ((mkRat (525539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 5, false⟩, [574, 561, 44, 564, 571, 572], ⟨areaIndex (3, 5, 9), false, ((mkRat (447781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 6, true⟩, [580, 559, 44, 42, 577, 578], ⟨areaIndex (0, 6, 9), false, ((mkRat (515097) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [539, 569, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (59349) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [52, 31, 576], ⟨areaIndex (0, 4, 6), false, ((mkRat (678871) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [579, 576, 554], ⟨areaIndex (0, 3, 7), true, ((mkRat (714197) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [53, 579, 554], ⟨areaIndex (0, 3, 6), false, ((mkRat (307543) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [578, 14, 13], ⟨areaIndex (5, 6, 7), false, ((mkRat (60939) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 560, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (415487) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [44, 564, 561], ⟨areaIndex (4, 5, 7), true, ((mkRat (373161) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 42, 559], ⟨areaIndex (4, 6, 7), true, ((mkRat (22027) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [585, 1, 547, 562, 52], ⟨areaIndex (0, 1, 7), true, ((mkRat (335223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 7⟩), [583, 13, 575, 14, 578], ⟨areaIndex (0, 2, 5), true, ((mkRat (36207) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [585, 13, 576, 14, 578], ⟨areaIndex (0, 3, 5), true, ((mkRat (25171) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [30, 562, 24, 4, 586], ⟨areaIndex (1, 2, 3), true, ((mkRat (190739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 593, 563, 7, 571], ⟨areaIndex (0, 3, 6), true, ((mkRat (43619) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 6, 7⟩), [540, 13, 536, 14, 587], ⟨areaIndex (0, 1, 5), true, ((mkRat (75853) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [31, 554, 590, 595, 584], ⟨areaIndex (3, 6, 7), true, ((mkRat (159999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [563, 554, 597, 13, 586], ⟨areaIndex (5, 6, 7), true, ((mkRat (33649) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [31, 598, 563, 590, 573], ⟨areaIndex (3, 6, 7), true, ((mkRat (3321) 20000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [594, 14, 568, 591, 21, 585, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (20063) 125000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [598, 555, 590, 600, 589, 24, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (222109) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 52, 595], ⟨areaIndex (0, 4, 6), false, ((mkRat (677109) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [599, 53, 595], ⟨areaIndex (0, 6, 7), false, ((mkRat (210631) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [599, 595, 554], ⟨areaIndex (0, 3, 7), true, ((mkRat (725603) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [601, 602, 13], ⟨areaIndex (0, 4, 5), false, ((mkRat (181) 500))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 13, 598], ⟨areaIndex (0, 6, 7), true, ((mkRat (70849) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [563, 599, 598], ⟨areaIndex (3, 5, 7), true, ((mkRat (110563) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (6, 7, 8, 9, 0) true)) ⟨areaIndex (0, 6, 7), areaIndex (0, 6, 9), areaIndex (6, 7, 9), (mkRat (1023) 1000)⟩, [606, 582], ⟨areaIndex (6, 7, 9), true, ((mkRat (43969) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 7, 8, 9, 5) true)) ⟨areaIndex (3, 5, 7), areaIndex (3, 5, 9), areaIndex (3, 7, 9), (mkRat (1023) 1000)⟩, [607, 581], ⟨areaIndex (3, 7, 9), true, ((mkRat (7771) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [49, 21, 592, 596, 595, 24, 30], ⟨areaIndex (3, 5, 6), true, ((mkRat (1704) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 4, true⟩, [53, 599, 606, 595, 52, 588], ⟨areaIndex (3, 4, 6), false, ((mkRat (34691) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 7, true⟩, [53, 599, 606, 595, 53], ⟨areaIndex (3, 6, 7), false, ((mkRat (233067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 3, false⟩, [603, 598, 14, 13, 595, 604], ⟨areaIndex (0, 3, 5), true, ((mkRat (41667) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 3, 4, true⟩, [603, 598, 14, 13, 52, 611, 588], ⟨areaIndex (3, 4, 5), false, ((mkRat (9969) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 3, 7, true⟩, [603, 598, 14, 13, 53, 612], ⟨areaIndex (3, 5, 7), false, ((mkRat (7832) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [614, 601, 610, 31, 7, 613], ⟨areaIndex (0, 3, 6), true, ((mkRat (117101) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, false⟩, [614, 601, 610, 31, 52, 605], ⟨areaIndex (0, 4, 6), false, ((mkRat (655159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [614, 601, 610, 31, 588, 607], ⟨areaIndex (3, 6, 7), true, ((mkRat (173419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [614, 601, 610, 31, 614], ⟨areaIndex (4, 5, 6), false, ((mkRat (148197) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [618, 616, 606], ⟨areaIndex (0, 3, 7), true, ((mkRat (380933) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [53, 618, 606], ⟨areaIndex (0, 3, 6), false, ((mkRat (277743) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [53, 618, 616], ⟨areaIndex (0, 6, 7), false, ((mkRat (198893) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [622, 14, 13], ⟨areaIndex (5, 6, 7), false, ((mkRat (105893) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 609, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (27167) 62500))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 42, 608], ⟨areaIndex (4, 6, 7), true, ((mkRat (90469) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [620, 13, 616, 14, 622], ⟨areaIndex (0, 3, 5), true, ((mkRat (116437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 626, 610, 7, 614], ⟨areaIndex (0, 3, 6), true, ((mkRat (11939) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [624, 627, 31, 620, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (176729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 7⟩), [610, 620, 628, 626, 615], ⟨areaIndex (0, 3, 6), true, ((mkRat (30983) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [31, 606, 625, 629, 617], ⟨areaIndex (3, 6, 7), true, ((mkRat (23399) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [610, 606, 630, 13, 623], ⟨areaIndex (0, 3, 6), true, ((mkRat (264613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [610, 606, 630, 13, 621], ⟨areaIndex (5, 6, 7), true, ((mkRat (100887) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [31, 632, 610, 625, 619], ⟨areaIndex (3, 6, 7), true, ((mkRat (9823) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [633, 53, 606], ⟨areaIndex (0, 3, 6), false, ((mkRat (127351) 500000))⟩⟩]⟩, .interval 631 634⟩

def bittt_node_rmmppppmpppStage0Input : Box := [((mkRat (432507) 1000000), (mkRat (907669) 1000000)), ((mkRat (432507) 1000000), (mkRat (907669) 1000000)), ((mkRat (51197) 500000), (mkRat (34883) 125000)), ((mkRat (51197) 500000), (mkRat (49521) 125000)), ((mkRat (121969) 500000), (mkRat (297039) 500000)), ((mkRat (91091) 500000), (mkRat (561939) 1000000)), ((mkRat (502371) 1000000), (mkRat (417227) 500000)), ((mkRat (242787) 1000000), (mkRat (558301) 1000000)), ((mkRat (668463) 1000000), 1), ((mkRat (190607) 250000), (mkRat (220119) 250000)), ((mkRat (532337) 1000000), (mkRat (880479) 1000000)), ((mkRat (878397) 1000000), 1), ((mkRat (336151) 1000000), (mkRat (693929) 1000000)), ((mkRat (728419) 1000000), (mkRat (86961) 100000))]

def bittt_node_rmmppppmpppStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmmppppmpppStage0SignData1 : List SignStep := (bittt_node_rmmppppmpppStage0.signs.drop 0).take 8
def bittt_node_rmmppppmpppStage0Facts1 : List SFact := bittt_node_rmmppppmpppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpppStage0Facts0
theorem bittt_node_rmmppppmpppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts0 bittt_node_rmmppppmpppStage0SignData1 = some bittt_node_rmmppppmpppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0SignData2 : List SignStep := (bittt_node_rmmppppmpppStage0.signs.drop 8).take 8
def bittt_node_rmmppppmpppStage0Facts2 : List SFact := bittt_node_rmmppppmpppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpppStage0Facts1
theorem bittt_node_rmmppppmpppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts1 bittt_node_rmmppppmpppStage0SignData2 = some bittt_node_rmmppppmpppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0SignData3 : List SignStep := (bittt_node_rmmppppmpppStage0.signs.drop 16).take 8
def bittt_node_rmmppppmpppStage0Facts3 : List SFact := bittt_node_rmmppppmpppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpppStage0Facts2
theorem bittt_node_rmmppppmpppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts2 bittt_node_rmmppppmpppStage0SignData3 = some bittt_node_rmmppppmpppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0SignData4 : List SignStep := (bittt_node_rmmppppmpppStage0.signs.drop 24).take 8
def bittt_node_rmmppppmpppStage0Facts4 : List SFact := bittt_node_rmmppppmpppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpppStage0Facts3
theorem bittt_node_rmmppppmpppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts3 bittt_node_rmmppppmpppStage0SignData4 = some bittt_node_rmmppppmpppStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0SignData5 : List SignStep := (bittt_node_rmmppppmpppStage0.signs.drop 32).take 8
def bittt_node_rmmppppmpppStage0Facts5 : List SFact := bittt_node_rmmppppmpppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpppStage0Facts4
theorem bittt_node_rmmppppmpppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts4 bittt_node_rmmppppmpppStage0SignData5 = some bittt_node_rmmppppmpppStage0Facts5 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0SignData6 : List SignStep := (bittt_node_rmmppppmpppStage0.signs.drop 40).take 2
def bittt_node_rmmppppmpppStage0Facts6 : List SFact := bittt_node_rmmppppmpppStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpppStage0Facts5
theorem bittt_node_rmmppppmpppStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts5 bittt_node_rmmppppmpppStage0SignData6 = some bittt_node_rmmppppmpppStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts0 bittt_node_rmmppppmpppStage0.signs = some bittt_node_rmmppppmpppStage0Facts6 := by
  let chunks := bittt_node_rmmppppmpppStage0SignData1 ++ (bittt_node_rmmppppmpppStage0SignData2 ++ (bittt_node_rmmppppmpppStage0SignData3 ++ (bittt_node_rmmppppmpppStage0SignData4 ++ (bittt_node_rmmppppmpppStage0SignData5 ++ (bittt_node_rmmppppmpppStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmmppppmpppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts0 steps = some bittt_node_rmmppppmpppStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmmppppmpppStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmpppStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmpppStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmpppStage0Signs4_checked (replaySigns_compose bittt_node_rmmppppmpppStage0Signs5_checked (bittt_node_rmmppppmpppStage0Signs6_checked))))))

theorem bittt_node_rmmppppmpppStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmpppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmpppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmpppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmpppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmpppStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Seeds8_checked :
    (listSlice bittt_node_rmmppppmpppStage0.area.seeds (64,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Seeds_checked : bittt_node_rmmppppmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmpppStage0Seeds0_checked, bittt_node_rmmppppmpppStage0Seeds1_checked, bittt_node_rmmppppmpppStage0Seeds2_checked, bittt_node_rmmppppmpppStage0Seeds3_checked, bittt_node_rmmppppmpppStage0Seeds4_checked, bittt_node_rmmppppmpppStage0Seeds5_checked, bittt_node_rmmppppmpppStage0Seeds6_checked, bittt_node_rmmppppmpppStage0Seeds7_checked, bittt_node_rmmppppmpppStage0Seeds8_checked]

def bittt_node_rmmppppmpppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (432507) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (52752446283) 500000000000))⟩,
    ⟨17, true, ((mkRat (289114926741) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (432507) 1000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (13897558957) 15625000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (9988955751) 31250000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (132873663403) 1000000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (26988004293) 62500000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (72352816697) 500000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (823863013561) 1000000000000))⟩,
    ⟨13, false, ((mkRat (907669) 1000000))⟩,
    ⟨27, false, ((mkRat (199795192611) 250000000000))⟩,
    ⟨34, false, ((mkRat (247378867191) 250000000000))⟩,
    ⟨37, false, ((mkRat (406014699789) 500000000000))⟩,
    ⟨38, false, ((mkRat (472745942611) 500000000000))⟩,
    ⟨39, false, ((mkRat (417595077253) 500000000000))⟩,
    ⟨47, false, ((mkRat (115241493421) 125000000000))⟩,
    ⟨48, false, ((mkRat (395268208791) 500000000000))⟩,
    ⟨67, false, ((mkRat (572422593723) 1000000000000))⟩,
    ⟨134, false, ((mkRat (87284150873) 125000000000))⟩,
    ⟨137, false, ((mkRat (389041) 500000))⟩,
    ⟨148, false, ((mkRat (454009208487) 1000000000000))⟩,
    ⟨347, false, ((mkRat (174602767923) 250000000000))⟩,
    ⟨348, false, ((mkRat (69841376451) 100000000000))⟩,
    ⟨12, true, ((mkRat (18219) 62500))⟩,
    ⟨16, true, ((mkRat (18219) 62500))⟩,
    ⟨46, false, ((mkRat (200879) 250000))⟩,
    ⟨36, false, ((mkRat (44003) 100000))⟩,
    ⟨379, false, ((mkRat (128103) 250000))⟩,
    ⟨27, true, ((mkRat (166691) 500000))⟩,
    ⟨35, true, ((mkRat (113709) 1000000))⟩,
    ⟨45, true, ((mkRat (73313) 500000))⟩,
    ⟨35, true, ((mkRat (127861) 1000000))⟩,
    ⟨59, true, ((mkRat (753) 8000))⟩,
    ⟨79, true, ((mkRat (5461) 40000))⟩,
    ⟨134, true, ((mkRat (279393) 1000000))⟩,
    ⟨36, true, ((mkRat (2751) 15625))⟩,
    ⟨367, true, ((mkRat (28717) 250000))⟩,
    ⟨347, true, ((mkRat (11691) 40000))⟩,
    ⟨379, true, ((mkRat (5461) 40000))⟩,
    ⟨78, true, ((mkRat (30147) 200000))⟩,
    ⟨135, true, ((mkRat (64933) 500000))⟩,
    ⟨126, true, ((mkRat (58473) 500000))⟩,
    ⟨146, true, ((mkRat (33143) 200000))⟩,
    ⟨567, true, ((mkRat (93439) 1000000))⟩,
    ⟨456, true, ((mkRat (22693) 200000))⟩,
    ⟨79, true, ((mkRat (44357) 250000))⟩,
    ⟨389, true, ((mkRat (169497) 1000000))⟩,
    ⟨49, true, ((mkRat (169201) 1000000))⟩,
    ⟨579, true, ((mkRat (61) 500))⟩,
    ⟨679, true, ((mkRat (129577) 1000000))⟩,
    ⟨389, true, ((mkRat (189213) 1000000))⟩,
    ⟨46, false, ((mkRat (180113) 250000))⟩,
    ⟨46, true, ((mkRat (353091) 1000000))⟩,
    ⟨47, true, ((mkRat (439629) 1000000))⟩,
    ⟨67, true, ((mkRat (279439) 1000000))⟩,
    ⟨69, true, ((mkRat (2241) 8000))⟩,
    ⟨134, true, ((mkRat (70343) 200000))⟩,
    ⟨347, true, ((mkRat (12901) 40000))⟩,
    ⟨357, true, ((mkRat (301307) 1000000))⟩,
    ⟨457, true, ((mkRat (77) 250))⟩,
    ⟨467, true, ((mkRat (315577) 1000000))⟩,
    ⟨356, true, ((mkRat (12797) 125000))⟩,
    ⟨459, true, ((mkRat (51951) 500000))⟩,
    ⟨367, true, ((mkRat (30653) 250000))⟩,
    ⟨45, true, ((mkRat (171089) 1000000))⟩,
    ⟨59, true, ((mkRat (107419) 1000000))⟩,
    ⟨589, true, ((mkRat (104019) 1000000))⟩,
    ⟨36, false, ((mkRat (409979) 1000000))⟩,
    ⟨146, true, ((mkRat (18203) 100000))⟩,
    ⟨578, true, ((mkRat (56143) 500000))⟩,
    ⟨678, true, ((mkRat (24857) 250000))⟩,
    ⟨235, true, ((mkRat (49837) 500000))⟩,
    ⟨379, true, ((mkRat (11919) 62500))⟩,
    ⟨579, true, ((mkRat (6121) 50000))⟩,
    ⟨679, true, ((mkRat (9127) 62500))⟩,
    ⟨26, true, ((mkRat (32931) 200000))⟩,
    ⟨46, false, ((mkRat (713551) 1000000))⟩,
    ⟨67, false, ((mkRat (49867) 100000))⟩,
    ⟨468, false, ((mkRat (143211) 250000))⟩,
    ⟨39, false, ((mkRat (834119) 1000000))⟩,
    ⟨49, true, ((mkRat (88489) 500000))⟩,
    ⟨47, true, ((mkRat (223703) 500000))⟩,
    ⟨69, true, ((mkRat (293419) 1000000))⟩,
    ⟨134, true, ((mkRat (36803) 100000))⟩,
    ⟨347, true, ((mkRat (5886) 15625))⟩,
    ⟨359, true, ((mkRat (36047) 125000))⟩,
    ⟨457, true, ((mkRat (159661) 500000))⟩,
    ⟨467, true, ((mkRat (5188) 15625))⟩,
    ⟨15, true, ((mkRat (108283) 1000000))⟩,
    ⟨25, true, ((mkRat (95849) 1000000))⟩,
    ⟨35, true, ((mkRat (158139) 1000000))⟩,
    ⟨45, true, ((mkRat (47249) 250000))⟩,
    ⟨35, true, ((mkRat (162263) 1000000))⟩,
    ⟨59, true, ((mkRat (14367) 125000))⟩,
    ⟨79, true, ((mkRat (178903) 1000000))⟩,
    ⟨234, true, ((mkRat (145009) 1000000))⟩,
    ⟨367, true, ((mkRat (33063) 250000))⟩,
    ⟨379, true, ((mkRat (207147) 1000000))⟩,
    ⟨49, true, ((mkRat (89007) 500000))⟩,
    ⟨567, true, ((mkRat (49889) 500000))⟩,
    ⟨569, true, ((mkRat (18873) 200000))⟩,
    ⟨78, true, ((mkRat (158427) 1000000))⟩,
    ⟨135, true, ((mkRat (132281) 1000000))⟩,
    ⟨146, true, ((mkRat (211) 1000))⟩,
    ⟨456, true, ((mkRat (141809) 1000000))⟩,
    ⟨245, true, ((mkRat (8763) 62500))⟩,
    ⟨79, true, ((mkRat (94847) 500000))⟩,
    ⟨579, true, ((mkRat (16997) 125000))⟩,
    ⟨389, true, ((mkRat (19773) 100000))⟩,
    ⟨12, true, ((mkRat (74283) 250000))⟩,
    ⟨16, true, ((mkRat (294283) 1000000))⟩,
    ⟨46, true, ((mkRat (84761) 200000))⟩,
    ⟨47, true, ((mkRat (115177) 250000))⟩,
    ⟨67, true, ((mkRat (142889) 500000))⟩,
    ⟨69, true, ((mkRat (302301) 1000000))⟩,
    ⟨134, true, ((mkRat (397) 1000))⟩,
    ⟨347, true, ((mkRat (393147) 1000000))⟩,
    ⟨357, true, ((mkRat (167203) 500000))⟩,
    ⟨359, true, ((mkRat (289741) 1000000))⟩,
    ⟨459, true, ((mkRat (105389) 1000000))⟩,
    ⟨367, true, ((mkRat (67589) 500000))⟩,
    ⟨45, true, ((mkRat (96963) 500000))⟩,
    ⟨59, true, ((mkRat (117387) 1000000))⟩,
    ⟨345, false, ((mkRat (5999) 10000))⟩,
    ⟨589, true, ((mkRat (52497) 500000))⟩,
    ⟨36, false, ((mkRat (195537) 500000))⟩,
    ⟨678, true, ((mkRat (50147) 500000))⟩,
    ⟨25, true, ((mkRat (101119) 1000000))⟩,
    ⟨35, true, ((mkRat (81887) 500000))⟩,
    ⟨235, true, ((mkRat (49889) 500000))⟩,
    ⟨458, false, ((mkRat (31417) 50000))⟩,
    ⟨567, true, ((mkRat (100069) 1000000))⟩,
    ⟨679, true, ((mkRat (2334) 15625))⟩,
    ⟨15, true, ((mkRat (108801) 1000000))⟩,
    ⟨26, true, ((mkRat (41351) 250000))⟩,
    ⟨67, false, ((mkRat (495863) 1000000))⟩,
    ⟨36, true, ((mkRat (177177) 1000000))⟩,
    ⟨468, false, ((mkRat (568363) 1000000))⟩,
    ⟨49, true, ((mkRat (35957) 200000))⟩,
    ⟨16, true, ((mkRat (294801) 1000000))⟩,
    ⟨24, true, ((mkRat (435253) 1000000))⟩,
    ⟨47, true, ((mkRat (462479) 1000000))⟩,
    ⟨67, true, ((mkRat (286069) 1000000))⟩,
    ⟨69, true, ((mkRat (19047) 62500))⟩,
    ⟨457, true, ((mkRat (66873) 200000))⟩,
    ⟨467, true, ((mkRat (20961) 62500))⟩,
    ⟨15, true, ((mkRat (54757) 500000))⟩,
    ⟨25, true, ((mkRat (101681) 1000000))⟩,
    ⟨35, true, ((mkRat (164077) 1000000))⟩,
    ⟨45, true, ((mkRat (195313) 1000000))⟩,
    ⟨59, true, ((mkRat (117811) 1000000))⟩,
    ⟨234, true, ((mkRat (36723) 250000))⟩,
    ⟨36, true, ((mkRat (22153) 125000))⟩,
    ⟨367, true, ((mkRat (135639) 1000000))⟩,
    ⟨379, true, ((mkRat (106699) 500000))⟩,
    ⟨49, true, ((mkRat (180021) 1000000))⟩,
    ⟨567, true, ((mkRat (107143) 1000000))⟩,
    ⟨569, true, ((mkRat (50947) 500000))⟩,
    ⟨78, true, ((mkRat (32077) 200000))⟩,
    ⟨135, true, ((mkRat (66159) 500000))⟩,
    ⟨146, true, ((mkRat (225937) 1000000))⟩,
    ⟨156, true, ((mkRat (18743) 200000))⟩,
    ⟨456, true, ((mkRat (30333) 200000))⟩,
    ⟨245, true, ((mkRat (145829) 1000000))⟩,
    ⟨79, true, ((mkRat (38429) 200000))⟩,
    ⟨579, true, ((mkRat (137803) 1000000))⟩,
    ⟨389, true, ((mkRat (49847) 250000))⟩,
    ⟨12, true, ((mkRat (60839) 200000))⟩,
    ⟨16, true, ((mkRat (296229) 1000000))⟩,
    ⟨24, true, ((mkRat (442823) 1000000))⟩,
    ⟨47, true, ((mkRat (470561) 1000000))⟩,
    ⟨46, true, ((mkRat (219989) 500000))⟩,
    ⟨67, true, ((mkRat (293143) 1000000))⟩,
    ⟨69, true, ((mkRat (62541) 200000))⟩,
    ⟨134, true, ((mkRat (411937) 1000000))⟩,
    ⟨347, true, ((mkRat (199699) 500000))⟩,
    ⟨357, true, ((mkRat (172579) 500000))⟩,
    ⟨359, true, ((mkRat (29727) 100000))⟩,
    ⟨356, true, ((mkRat (102507) 1000000))⟩,
    ⟨459, true, ((mkRat (21137) 200000))⟩,
    ⟨367, true, ((mkRat (68379) 500000))⟩,
    ⟨45, true, ((mkRat (98473) 500000))⟩,
    ⟨59, true, ((mkRat (59153) 500000))⟩,
    ⟨345, false, ((mkRat (148887) 250000))⟩,
    ⟨36, false, ((mkRat (382129) 1000000))⟩,
    ⟨578, true, ((mkRat (23403) 200000))⟩,
    ⟨678, true, ((mkRat (100513) 1000000))⟩,
    ⟨25, true, ((mkRat (103367) 1000000))⟩,
    ⟨35, true, ((mkRat (4121) 25000))⟩,
    ⟨235, true, ((mkRat (100023) 1000000))⟩,
    ⟨458, false, ((mkRat (626181) 1000000))⟩,
    ⟨679, true, ((mkRat (150803) 1000000))⟩,
    ⟨15, true, ((mkRat (54891) 500000))⟩,
    ⟨26, true, ((mkRat (167719) 1000000))⟩,
    ⟨67, false, ((mkRat (494551) 1000000))⟩,
    ⟨36, true, ((mkRat (89417) 500000))⟩,
    ⟨468, false, ((mkRat (283461) 500000))⟩,
    ⟨49, true, ((mkRat (181097) 1000000))⟩,
    ⟨16, true, ((mkRat (296497) 1000000))⟩,
    ⟨24, true, ((mkRat (223071) 500000))⟩,
    ⟨69, true, ((mkRat (783) 2500))⟩,
    ⟨357, true, ((mkRat (43301) 125000))⟩,
    ⟨457, true, ((mkRat (42061) 125000))⟩,
    ⟨467, true, ((mkRat (336803) 1000000))⟩,
    ⟨15, true, ((mkRat (110123) 1000000))⟩,
    ⟨25, true, ((mkRat (104439) 1000000))⟩,
    ⟨35, true, ((mkRat (41321) 250000))⟩,
    ⟨45, true, ((mkRat (98823) 500000))⟩,
    ⟨59, true, ((mkRat (1853) 15625))⟩,
    ⟨234, true, ((mkRat (18451) 125000))⟩,
    ⟨36, true, ((mkRat (178903) 1000000))⟩,
    ⟨367, true, ((mkRat (34359) 250000))⟩,
    ⟨379, true, ((mkRat (42923) 200000))⟩,
    ⟨567, true, ((mkRat (28021) 250000))⟩,
    ⟨569, true, ((mkRat (2133) 20000))⟩,
    ⟨78, true, ((mkRat (16083) 100000))⟩,
    ⟨135, true, ((mkRat (132407) 1000000))⟩,
    ⟨146, true, ((mkRat (235713) 1000000))⟩,
    ⟨156, true, ((mkRat (47473) 500000))⟩,
    ⟨456, true, ((mkRat (19609) 125000))⟩,
    ⟨245, true, ((mkRat (148779) 1000000))⟩,
    ⟨79, true, ((mkRat (48259) 250000))⟩,
    ⟨579, true, ((mkRat (5583) 40000))⟩,
    ⟨389, true, ((mkRat (200019) 1000000))⟩,
    ⟨12, true, ((mkRat (153781) 500000))⟩,
    ⟨24, true, ((mkRat (28179) 62500))⟩,
    ⟨47, true, ((mkRat (119203) 250000))⟩,
    ⟨46, true, ((mkRat (223759) 500000))⟩,
    ⟨67, true, ((mkRat (74521) 250000))⟩,
    ⟨69, true, ((mkRat (159121) 500000))⟩,
    ⟨134, true, ((mkRat (421713) 1000000))⟩,
    ⟨347, true, ((mkRat (80123) 200000))⟩,
    ⟨357, true, ((mkRat (352027) 1000000))⟩,
    ⟨359, true, ((mkRat (302157) 1000000))⟩,
    ⟨13, true, ((mkRat (28179) 62500))⟩,
    ⟨356, true, ((mkRat (12837) 125000))⟩,
    ⟨459, true, ((mkRat (105851) 1000000))⟩,
    ⟨367, true, ((mkRat (17207) 125000))⟩,
    ⟨15, true, ((mkRat (27621) 250000))⟩,
    ⟨35, false, ((mkRat (367003) 1000000))⟩,
    ⟨45, true, ((mkRat (99459) 500000))⟩,
    ⟨59, true, ((mkRat (118773) 1000000))⟩,
    ⟨345, false, ((mkRat (148309) 250000))⟩,
    ⟨36, false, ((mkRat (37629) 100000))⟩,
    ⟨578, true, ((mkRat (117571) 1000000))⟩,
    ⟨678, true, ((mkRat (50281) 500000))⟩,
    ⟨25, true, ((mkRat (52759) 500000))⟩,
    ⟨35, true, ((mkRat (165797) 1000000))⟩,
    ⟨235, true, ((mkRat (100117) 1000000))⟩,
    ⟨458, false, ((mkRat (312583) 500000))⟩,
    ⟨679, true, ((mkRat (15159) 100000))⟩,
    ⟨26, true, ((mkRat (84619) 500000))⟩,
    ⟨67, false, ((mkRat (246859) 500000))⟩,
    ⟨36, true, ((mkRat (44991) 250000))⟩,
    ⟨468, false, ((mkRat (141507) 250000))⟩,
    ⟨49, true, ((mkRat (181929) 1000000))⟩,
    ⟨16, true, ((mkRat (29843) 100000))⟩,
    ⟨24, true, ((mkRat (90643) 200000))⟩,
    ⟨357, true, ((mkRat (88109) 250000))⟩,
    ⟨359, true, ((mkRat (151173) 500000))⟩,
    ⟨457, true, ((mkRat (169213) 500000))⟩,
    ⟨467, true, ((mkRat (33759) 100000))⟩,
    ⟨15, true, ((mkRat (110673) 1000000))⟩,
    ⟨25, true, ((mkRat (13281) 125000))⟩,
    ⟨35, true, ((mkRat (166093) 1000000))⟩,
    ⟨45, true, ((mkRat (199393) 1000000))⟩,
    ⟨59, true, ((mkRat (59483) 500000))⟩,
    ⟨123, true, ((mkRat (26883) 200000))⟩,
    ⟨234, true, ((mkRat (147747) 1000000))⟩,
    ⟨36, true, ((mkRat (18001) 100000))⟩,
    ⟨367, true, ((mkRat (17263) 125000))⟩,
    ⟨379, true, ((mkRat (107539) 500000))⟩,
    ⟨569, true, ((mkRat (21981) 200000))⟩,
    ⟨567, true, ((mkRat (28871) 250000))⟩,
    ⟨78, true, ((mkRat (5031) 31250))⟩,
    ⟨135, true, ((mkRat (6631) 50000))⟩,
    ⟨146, true, ((mkRat (60631) 250000))⟩,
    ⟨456, true, ((mkRat (160581) 1000000))⟩,
    ⟨245, true, ((mkRat (75377) 500000))⟩,
    ⟨79, true, ((mkRat (9661) 50000))⟩,
    ⟨579, true, ((mkRat (70319) 500000))⟩,
    ⟨389, true, ((mkRat (100071) 500000))⟩,
    ⟨12, true, ((mkRat (309921) 1000000))⟩,
    ⟨24, true, ((mkRat (91279) 200000))⟩,
    ⟨47, true, ((mkRat (478029) 1000000))⟩,
    ⟨46, true, ((mkRat (226487) 500000))⟩,
    ⟨67, true, ((mkRat (75371) 250000))⟩,
    ⟨69, true, ((mkRat (321871) 1000000))⟩,
    ⟨134, true, ((mkRat (107131) 250000))⟩,
    ⟨347, true, ((mkRat (200539) 500000))⟩,
    ⟨357, true, ((mkRat (89071) 250000))⟩,
    ⟨13, true, ((mkRat (91279) 200000))⟩,
    ⟨356, true, ((mkRat (102821) 1000000))⟩,
    ⟨459, true, ((mkRat (105993) 1000000))⟩,
    ⟨367, true, ((mkRat (34547) 250000))⟩,
    ⟨35, false, ((mkRat (181373) 500000))⟩,
    ⟨45, true, ((mkRat (99821) 500000))⟩,
    ⟨345, false, ((mkRat (147939) 250000))⟩,
    ⟨36, false, ((mkRat (186179) 500000))⟩,
    ⟨678, true, ((mkRat (5029) 50000))⟩,
    ⟨25, true, ((mkRat (53417) 500000))⟩,
    ⟨35, true, ((mkRat (166289) 1000000))⟩,
    ⟨235, true, ((mkRat (20027) 200000))⟩,
    ⟨458, false, ((mkRat (624689) 1000000))⟩,
    ⟨679, true, ((mkRat (4753) 31250))⟩,
    ⟨26, true, ((mkRat (170289) 1000000))⟩,
    ⟨36, true, ((mkRat (180679) 1000000))⟩,
    ⟨468, false, ((mkRat (282737) 500000))⟩,
    ⟨49, true, ((mkRat (182091) 1000000))⟩,
    ⟨24, true, ((mkRat (45723) 100000))⟩,
    ⟨359, true, ((mkRat (152863) 500000))⟩,
    ⟨457, true, ((mkRat (339631) 1000000))⟩,
    ⟨467, true, ((mkRat (21131) 62500))⟩,
    ⟨15, true, ((mkRat (4459) 40000))⟩,
    ⟨25, true, ((mkRat (107237) 1000000))⟩,
    ⟨35, true, ((mkRat (41619) 250000))⟩,
    ⟨45, true, ((mkRat (199867) 1000000))⟩,
    ⟨59, true, ((mkRat (59547) 500000))⟩,
    ⟨123, true, ((mkRat (2144) 15625))⟩,
    ⟨234, true, ((mkRat (739) 5000))⟩,
    ⟨36, true, ((mkRat (180709) 1000000))⟩,
    ⟨367, true, ((mkRat (17309) 125000))⟩,
    ⟨379, true, ((mkRat (215169) 1000000))⟩,
    ⟨569, true, ((mkRat (56069) 500000))⟩,
    ⟨567, true, ((mkRat (58917) 500000))⟩,
    ⟨78, true, ((mkRat (6441) 40000))⟩,
    ⟨135, true, ((mkRat (132953) 1000000))⟩,
    ⟨146, true, ((mkRat (123479) 500000))⟩,
    ⟨456, true, ((mkRat (81631) 500000))⟩,
    ⟨245, true, ((mkRat (7601) 50000))⟩,
    ⟨79, true, ((mkRat (96643) 500000))⟩,
    ⟨389, true, ((mkRat (50047) 250000))⟩,
    ⟨12, true, ((mkRat (9741) 31250))⟩,
    ⟨24, true, ((mkRat (114781) 250000))⟩,
    ⟨47, true, ((mkRat (119623) 250000))⟩,
    ⟨357, false, ((mkRat (276277) 500000))⟩,
    ⟨46, true, ((mkRat (456129) 1000000))⟩,
    ⟨67, true, ((mkRat (151917) 500000))⟩,
    ⟨69, true, ((mkRat (40529) 125000))⟩,
    ⟨134, true, ((mkRat (216479) 500000))⟩,
    ⟨347, true, ((mkRat (401169) 1000000))⟩,
    ⟨357, true, ((mkRat (359127) 1000000))⟩,
    ⟨359, true, ((mkRat (307959) 1000000))⟩,
    ⟨579, true, ((mkRat (7081) 50000))⟩,
    ⟨13, true, ((mkRat (114781) 250000))⟩,
    ⟨356, true, ((mkRat (1029) 10000))⟩,
    ⟨459, true, ((mkRat (106049) 1000000))⟩,
    ⟨367, true, ((mkRat (17311) 125000))⟩,
    ⟨35, false, ((mkRat (359903) 1000000))⟩,
    ⟨45, true, ((mkRat (99981) 500000))⟩,
    ⟨345, false, ((mkRat (591081) 1000000))⟩,
    ⟨36, false, ((mkRat (92427) 250000))⟩,
    ⟨678, true, ((mkRat (12573) 125000))⟩,
    ⟨25, true, ((mkRat (2689) 25000))⟩,
    ⟨35, true, ((mkRat (33313) 200000))⟩,
    ⟨235, true, ((mkRat (50071) 500000))⟩,
    ⟨458, false, ((mkRat (624433) 1000000))⟩,
    ⟨679, true, ((mkRat (30487) 200000))⟩,
    ⟨26, true, ((mkRat (170891) 1000000))⟩,
    ⟨36, true, ((mkRat (22631) 125000))⟩,
    ⟨468, false, ((mkRat (565189) 1000000))⟩,
    ⟨49, true, ((mkRat (182153) 1000000))⟩,
    ⟨24, true, ((mkRat (229771) 500000))⟩,
    ⟨359, true, ((mkRat (154019) 500000))⟩,
    ⟨457, true, ((mkRat (340669) 1000000))⟩,
    ⟨467, true, ((mkRat (67687) 200000))⟩,
    ⟨15, true, ((mkRat (55943) 500000))⟩,
    ⟨25, true, ((mkRat (107783) 1000000))⟩,
    ⟨35, true, ((mkRat (8333) 50000))⟩,
    ⟨45, true, ((mkRat (200071) 1000000))⟩,
    ⟨59, true, ((mkRat (7447) 62500))⟩,
    ⟨123, true, ((mkRat (69443) 500000))⟩,
    ⟨234, true, ((mkRat (147811) 1000000))⟩,
    ⟨36, true, ((mkRat (181063) 1000000))⟩,
    ⟨367, true, ((mkRat (17329) 125000))⟩,
    ⟨379, true, ((mkRat (107601) 500000))⟩,
    ⟨569, true, ((mkRat (1776) 15625))⟩,
    ⟨567, true, ((mkRat (59719) 500000))⟩,
    ⟨78, true, ((mkRat (161037) 1000000))⟩,
    ⟨135, true, ((mkRat (2663) 20000))⟩,
    ⟨146, true, ((mkRat (24991) 100000))⟩,
    ⟨456, true, ((mkRat (165093) 1000000))⟩,
    ⟨245, true, ((mkRat (30561) 200000))⟩,
    ⟨79, true, ((mkRat (1933) 10000))⟩,
    ⟨389, true, ((mkRat (100099) 500000))⟩,
    ⟨12, true, ((mkRat (312669) 1000000))⟩,
    ⟨24, true, ((mkRat (460659) 1000000))⟩,
    ⟨47, true, ((mkRat (478583) 1000000))⟩,
    ⟨357, false, ((mkRat (55237) 100000))⟩,
    ⟨46, true, ((mkRat (114541) 250000))⟩,
    ⟨67, true, ((mkRat (152719) 500000))⟩,
    ⟨69, true, ((mkRat (40727) 125000))⟩,
    ⟨134, true, ((mkRat (43591) 100000))⟩,
    ⟨347, true, ((mkRat (200601) 500000))⟩,
    ⟨357, true, ((mkRat (36097) 100000))⟩,
    ⟨359, true, ((mkRat (77391) 250000))⟩,
    ⟨579, true, ((mkRat (71207) 500000))⟩,
    ⟨13, true, ((mkRat (460659) 1000000))⟩,
    ⟨356, true, ((mkRat (5147) 50000))⟩,
    ⟨459, true, ((mkRat (53039) 500000))⟩,
    ⟨367, true, ((mkRat (69319) 500000))⟩,
    ⟨35, false, ((mkRat (17903) 50000))⟩,
    ⟨45, true, ((mkRat (200089) 1000000))⟩,
    ⟨345, false, ((mkRat (14769) 25000))⟩,
    ⟨36, false, ((mkRat (183977) 500000))⟩,
    ⟨678, true, ((mkRat (20117) 200000))⟩,
    ⟨25, true, ((mkRat (107959) 1000000))⟩,
    ⟨35, true, ((mkRat (166697) 1000000))⟩,
    ⟨235, true, ((mkRat (100143) 1000000))⟩,
    ⟨458, false, ((mkRat (624313) 1000000))⟩,
    ⟨679, true, ((mkRat (30533) 200000))⟩,
    ⟨26, true, ((mkRat (171223) 1000000))⟩,
    ⟨36, true, ((mkRat (181227) 1000000))⟩,
    ⟨468, false, ((mkRat (11301) 20000))⟩,
    ⟨49, true, ((mkRat (36433) 200000))⟩,
    ⟨24, true, ((mkRat (460853) 1000000))⟩,
    ⟨359, true, ((mkRat (77401) 250000))⟩,
    ⟨457, true, ((mkRat (85373) 250000))⟩,
    ⟨467, true, ((mkRat (67733) 200000))⟩,
    ⟨15, true, ((mkRat (112109) 1000000))⟩,
    ⟨25, true, ((mkRat (54039) 500000))⟩,
    ⟨35, true, ((mkRat (166743) 1000000))⟩,
    ⟨45, true, ((mkRat (100069) 500000))⟩,
    ⟨59, true, ((mkRat (59587) 500000))⟩,
    ⟨123, true, ((mkRat (4373) 31250))⟩,
    ⟨234, true, ((mkRat (73907) 500000))⟩,
    ⟨36, true, ((mkRat (36247) 200000))⟩,
    ⟨367, true, ((mkRat (34677) 250000))⟩,
    ⟨379, true, ((mkRat (21521) 100000))⟩,
    ⟨569, true, ((mkRat (28669) 250000))⟩,
    ⟨567, true, ((mkRat (30127) 250000))⟩,
    ⟨78, true, ((mkRat (2013) 12500))⟩,
    ⟨135, true, ((mkRat (16659) 125000))⟩,
    ⟨146, true, ((mkRat (125943) 500000))⟩,
    ⟨456, true, ((mkRat (166337) 1000000))⟩,
    ⟨245, true, ((mkRat (76649) 500000))⟩,
    ⟨79, true, ((mkRat (24163) 125000))⟩,
    ⟨389, true, ((mkRat (200201) 1000000))⟩,
    ⟨12, true, ((mkRat (313187) 1000000))⟩,
    ⟨24, true, ((mkRat (230757) 500000))⟩,
    ⟨47, true, ((mkRat (59827) 125000))⟩,
    ⟨357, false, ((mkRat (552287) 1000000))⟩,
    ⟨46, true, ((mkRat (18379) 40000))⟩,
    ⟨67, true, ((mkRat (76627) 250000))⟩,
    ⟨69, true, ((mkRat (6537) 20000))⟩,
    ⟨134, true, ((mkRat (218943) 500000))⟩,
    ⟨347, true, ((mkRat (40121) 100000))⟩,
    ⟨357, true, ((mkRat (90539) 250000))⟩,
    ⟨359, true, ((mkRat (38827) 125000))⟩,
    ⟨579, true, ((mkRat (142923) 1000000))⟩,
    ⟨13, true, ((mkRat (230757) 500000))⟩,
    ⟨356, true, ((mkRat (1287) 12500))⟩,
    ⟨459, true, ((mkRat (106091) 1000000))⟩,
    ⟨367, true, ((mkRat (138709) 1000000))⟩,
    ⟨35, false, ((mkRat (178437) 500000))⟩,
    ⟨45, true, ((mkRat (40029) 200000))⟩,
    ⟨345, false, ((mkRat (73827) 125000))⟩,
    ⟨36, false, ((mkRat (366813) 1000000))⟩,
    ⟨678, true, ((mkRat (50293) 500000))⟩,
    ⟨25, true, ((mkRat (108177) 1000000))⟩,
    ⟨35, true, ((mkRat (166759) 1000000))⟩,
    ⟨235, true, ((mkRat (6259) 62500))⟩,
    ⟨458, false, ((mkRat (9754) 15625))⟩,
    ⟨679, true, ((mkRat (152819) 1000000))⟩,
    ⟨26, true, ((mkRat (85703) 500000))⟩,
    ⟨36, true, ((mkRat (181311) 1000000))⟩,
    ⟨468, false, ((mkRat (112997) 200000))⟩,
    ⟨49, true, ((mkRat (18217) 100000))⟩,
    ⟨24, true, ((mkRat (23081) 50000))⟩,
    ⟨357, true, ((mkRat (362177) 1000000))⟩,
    ⟨359, true, ((mkRat (77659) 250000))⟩,
    ⟨457, true, ((mkRat (171007) 500000))⟩,
    ⟨467, true, ((mkRat (338819) 1000000))⟩,
    ⟨15, true, ((mkRat (112229) 1000000))⟩,
    ⟨25, true, ((mkRat (54121) 500000))⟩,
    ⟨35, true, ((mkRat (166781) 1000000))⟩,
    ⟨45, true, ((mkRat (25021) 125000))⟩,
    ⟨59, true, ((mkRat (7449) 62500))⟩,
    ⟨123, true, ((mkRat (35147) 250000))⟩,
    ⟨36, true, ((mkRat (36263) 200000))⟩,
    ⟨367, true, ((mkRat (69371) 500000))⟩,
    ⟨379, true, ((mkRat (53803) 250000))⟩,
    ⟨567, true, ((mkRat (30303) 250000))⟩,
    ⟨569, true, ((mkRat (23067) 200000))⟩,
    ⟨135, true, ((mkRat (33337) 250000))⟩,
    ⟨146, true, ((mkRat (25321) 100000))⟩,
    ⟨456, true, ((mkRat (167161) 1000000))⟩,
    ⟨245, true, ((mkRat (38403) 250000))⟩,
    ⟨389, true, ((mkRat (100101) 500000))⟩,
    ⟨12, true, ((mkRat (313471) 1000000))⟩,
    ⟨24, true, ((mkRat (231011) 500000))⟩,
    ⟨47, true, ((mkRat (14957) 31250))⟩,
    ⟨357, false, ((mkRat (552249) 1000000))⟩,
    ⟨67, true, ((mkRat (76803) 250000))⟩,
    ⟨134, true, ((mkRat (43921) 100000))⟩,
    ⟨347, true, ((mkRat (100303) 250000))⟩,
    ⟨348, true, ((mkRat (193101) 500000))⟩,
    ⟨357, true, ((mkRat (181457) 500000))⟩,
    ⟨359, true, ((mkRat (62259) 200000))⟩,
    ⟨579, true, ((mkRat (143247) 1000000))⟩,
    ⟨13, true, ((mkRat (231011) 500000))⟩,
    ⟨356, true, ((mkRat (102969) 1000000))⟩,
    ⟨459, true, ((mkRat (1061) 10000))⟩,
    ⟨35, false, ((mkRat (89029) 250000))⟩,
    ⟨45, true, ((mkRat (200169) 1000000))⟩,
    ⟨345, false, ((mkRat (11811) 20000))⟩,
    ⟨36, false, ((mkRat (91519) 250000))⟩,
    ⟨689, true, ((mkRat (133557) 1000000))⟩,
    ⟨25, true, ((mkRat (1083) 10000))⟩,
    ⟨35, true, ((mkRat (41697) 250000))⟩,
    ⟨458, false, ((mkRat (62423) 100000))⟩,
    ⟨679, true, ((mkRat (152919) 1000000))⟩,
    ⟨26, true, ((mkRat (21439) 125000))⟩,
    ⟨36, true, ((mkRat (3627) 20000))⟩,
    ⟨468, false, ((mkRat (141239) 250000))⟩,
    ⟨49, true, ((mkRat (182171) 1000000))⟩,
    ⟨24, true, ((mkRat (462081) 1000000))⟩,
    ⟨48, true, ((mkRat (368171) 1000000))⟩,
    ⟨357, true, ((mkRat (362923) 1000000))⟩,
    ⟨457, true, ((mkRat (342347) 1000000))⟩,
    ⟨467, true, ((mkRat (338919) 1000000))⟩,
    ⟨468, true, ((mkRat (319557) 1000000))⟩,
    ⟨18, true, ((mkRat (237131) 1000000))⟩,
    ⟨15, true, ((mkRat (112297) 1000000))⟩,
    ⟨25, true, ((mkRat (54169) 500000))⟩,
    ⟨35, true, ((mkRat (83399) 500000))⟩,
    ⟨45, true, ((mkRat (200179) 1000000))⟩,
    ⟨123, true, ((mkRat (141) 1000))⟩,
    ⟨36, true, ((mkRat (181351) 1000000))⟩,
    ⟨367, true, ((mkRat (34689) 250000))⟩,
    ⟨379, true, ((mkRat (215213) 1000000))⟩,
    ⟨567, true, ((mkRat (30417) 250000))⟩,
    ⟨135, true, ((mkRat (33349) 250000))⟩,
    ⟨146, true, ((mkRat (63523) 250000))⟩,
    ⟨456, true, ((mkRat (83851) 500000))⟩,
    ⟨245, true, ((mkRat (19227) 125000))⟩,
    ⟨257, true, ((mkRat (40049) 200000))⟩,
    ⟨24, true, ((mkRat (462333) 1000000))⟩,
    ⟨27, true, ((mkRat (401583) 1000000))⟩,
    ⟨47, true, ((mkRat (239313) 500000))⟩,
    ⟨46, true, ((mkRat (460881) 1000000))⟩,
    ⟨67, true, ((mkRat (76917) 250000))⟩,
    ⟨134, true, ((mkRat (110023) 250000))⟩,
    ⟨347, true, ((mkRat (401213) 1000000))⟩,
    ⟨357, true, ((mkRat (363393) 1000000))⟩,
    ⟨13, true, ((mkRat (462333) 1000000))⟩,
    ⟨356, true, ((mkRat (102973) 1000000))⟩,
    ⟨367, true, ((mkRat (138757) 1000000))⟩,
    ⟨35, false, ((mkRat (355637) 1000000))⟩,
    ⟨45, true, ((mkRat (10009) 50000))⟩,
    ⟨345, false, ((mkRat (590521) 1000000))⟩,
    ⟨689, true, ((mkRat (133617) 1000000))⟩,
    ⟨35, true, ((mkRat (166801) 1000000))⟩,
    ⟨458, false, ((mkRat (624219) 1000000))⟩,
    ⟨68, false, ((mkRat (613023) 1000000))⟩,
    ⟨468, false, ((mkRat (564943) 1000000))⟩]
theorem bittt_node_rmmppppmpppStage0Records_eq : bittt_node_rmmppppmpppStage0Records = bittt_node_rmmppppmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmpppStage0Area0_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area1_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area2_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area3_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area4_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area5_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area6_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area7_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area8_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area9_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area10_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area11_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area12_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area13_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area14_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area15_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area16_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area17_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area18_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area19_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area20_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area21_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area22_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area23_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area24_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area25_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area26_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area27_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area28_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area29_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area30_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area31_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area32_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area33_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area34_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area35_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area36_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area37_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area38_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area39_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area40_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area41_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area42_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area43_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area44_checked :
    bittt_node_rmmppppmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records (528,5) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Area_checked :
    bittt_node_rmmppppmpppStage0.area.check .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmpppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 5)] bittt_node_rmmppppmpppStage0Records_eq (by decide +kernel) bittt_node_rmmppppmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmpppStage0Area0_checked, bittt_node_rmmppppmpppStage0Area1_checked, bittt_node_rmmppppmpppStage0Area2_checked, bittt_node_rmmppppmpppStage0Area3_checked, bittt_node_rmmppppmpppStage0Area4_checked, bittt_node_rmmppppmpppStage0Area5_checked, bittt_node_rmmppppmpppStage0Area6_checked, bittt_node_rmmppppmpppStage0Area7_checked, bittt_node_rmmppppmpppStage0Area8_checked, bittt_node_rmmppppmpppStage0Area9_checked, bittt_node_rmmppppmpppStage0Area10_checked, bittt_node_rmmppppmpppStage0Area11_checked, bittt_node_rmmppppmpppStage0Area12_checked, bittt_node_rmmppppmpppStage0Area13_checked, bittt_node_rmmppppmpppStage0Area14_checked, bittt_node_rmmppppmpppStage0Area15_checked, bittt_node_rmmppppmpppStage0Area16_checked, bittt_node_rmmppppmpppStage0Area17_checked, bittt_node_rmmppppmpppStage0Area18_checked, bittt_node_rmmppppmpppStage0Area19_checked, bittt_node_rmmppppmpppStage0Area20_checked, bittt_node_rmmppppmpppStage0Area21_checked, bittt_node_rmmppppmpppStage0Area22_checked, bittt_node_rmmppppmpppStage0Area23_checked, bittt_node_rmmppppmpppStage0Area24_checked, bittt_node_rmmppppmpppStage0Area25_checked, bittt_node_rmmppppmpppStage0Area26_checked, bittt_node_rmmppppmpppStage0Area27_checked, bittt_node_rmmppppmpppStage0Area28_checked, bittt_node_rmmppppmpppStage0Area29_checked, bittt_node_rmmppppmpppStage0Area30_checked, bittt_node_rmmppppmpppStage0Area31_checked, bittt_node_rmmppppmpppStage0Area32_checked, bittt_node_rmmppppmpppStage0Area33_checked, bittt_node_rmmppppmpppStage0Area34_checked, bittt_node_rmmppppmpppStage0Area35_checked, bittt_node_rmmppppmpppStage0Area36_checked, bittt_node_rmmppppmpppStage0Area37_checked, bittt_node_rmmppppmpppStage0Area38_checked, bittt_node_rmmppppmpppStage0Area39_checked, bittt_node_rmmppppmpppStage0Area40_checked, bittt_node_rmmppppmpppStage0Area41_checked, bittt_node_rmmppppmpppStage0Area42_checked, bittt_node_rmmppppmpppStage0Area43_checked, bittt_node_rmmppppmpppStage0Area44_checked]

theorem bittt_node_rmmppppmpppStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmpppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmpppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Factors3_checked :
    (listSlice bittt_node_rmmppppmpppStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Factors_checked : bittt_node_rmmppppmpppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmpppStage0Factors0_checked, bittt_node_rmmppppmpppStage0Factors1_checked, bittt_node_rmmppppmpppStage0Factors2_checked, bittt_node_rmmppppmpppStage0Factors3_checked]

def bittt_node_rmmppppmpppStage0CutData1 : List Cut := (bittt_node_rmmppppmpppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmpppStage0CutBox1 : Box := [((mkRat (432507) 1000000), (mkRat (907669) 1000000)), ((mkRat (462333) 1000000), (mkRat (907669) 1000000)), ((mkRat (5123) 50000), (mkRat (278963) 1000000)), ((mkRat (51197) 500000), (mkRat (49521) 125000)), ((mkRat (121969) 500000), (mkRat (297039) 500000)), ((mkRat (91091) 500000), (mkRat (561939) 1000000)), ((mkRat (502371) 1000000), (mkRat (417227) 500000)), ((mkRat (242787) 1000000), (mkRat (558301) 1000000)), ((mkRat (668463) 1000000), 1), ((mkRat (76249) 100000), (mkRat (220119) 250000)), ((mkRat (532337) 1000000), (mkRat (880479) 1000000)), ((mkRat (878397) 1000000), 1), ((mkRat (336151) 1000000), (mkRat (693929) 1000000)), ((mkRat (728419) 1000000), (mkRat (86961) 100000))]
theorem bittt_node_rmmppppmpppStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0CutData1 = some bittt_node_rmmppppmpppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0CutData2 : List Cut := (bittt_node_rmmppppmpppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmpppStage0CutBox2 : Box := [((mkRat (462333) 1000000), (mkRat (907669) 1000000)), ((mkRat (462333) 1000000), (mkRat (907669) 1000000)), ((mkRat (5123) 50000), (mkRat (278963) 1000000)), ((mkRat (5123) 50000), (mkRat (49521) 125000)), ((mkRat (121969) 500000), (mkRat (297039) 500000)), ((mkRat (91091) 500000), (mkRat (561939) 1000000)), ((mkRat (502371) 1000000), (mkRat (417227) 500000)), ((mkRat (242787) 1000000), (mkRat (558301) 1000000)), ((mkRat (334499) 500000), 1), ((mkRat (76249) 100000), (mkRat (220119) 250000)), ((mkRat (532749) 1000000), (mkRat (440233) 500000)), ((mkRat (878397) 1000000), 1), ((mkRat (336151) 1000000), (mkRat (693929) 1000000)), ((mkRat (728419) 1000000), (mkRat (86961) 100000))]
theorem bittt_node_rmmppppmpppStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0CutBox1 bittt_node_rmmppppmpppStage0CutData2 = some bittt_node_rmmppppmpppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0CutData3 : List Cut := (bittt_node_rmmppppmpppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmpppStage0CutBox3 : Box := [((mkRat (462333) 1000000), (mkRat (172007) 200000)), ((mkRat (462333) 1000000), (mkRat (907669) 1000000)), ((mkRat (5123) 50000), (mkRat (278963) 1000000)), ((mkRat (5123) 50000), (mkRat (49521) 125000)), ((mkRat (121969) 500000), (mkRat (532917) 1000000)), ((mkRat (91091) 500000), (mkRat (526439) 1000000)), ((mkRat (502371) 1000000), (mkRat (821651) 1000000)), ((mkRat (242787) 1000000), (mkRat (558301) 1000000)), ((mkRat (334499) 500000), 1), ((mkRat (76249) 100000), (mkRat (55029) 62500)), ((mkRat (532749) 1000000), (mkRat (440233) 500000)), ((mkRat (878397) 1000000), 1), ((mkRat (336151) 1000000), (mkRat (693929) 1000000)), ((mkRat (728419) 1000000), (mkRat (86961) 100000))]
theorem bittt_node_rmmppppmpppStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0CutBox2 bittt_node_rmmppppmpppStage0CutData3 = some bittt_node_rmmppppmpppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0CutData4 : List Cut := (bittt_node_rmmppppmpppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmpppStage0CutBox4 : Box := [((mkRat (462333) 1000000), (mkRat (172007) 200000)), ((mkRat (462333) 1000000), (mkRat (907669) 1000000)), ((mkRat (5123) 50000), (mkRat (278963) 1000000)), ((mkRat (5123) 50000), (mkRat (49521) 125000)), ((mkRat (121969) 500000), (mkRat (532917) 1000000)), ((mkRat (185267) 1000000), (mkRat (526439) 1000000)), ((mkRat (502371) 1000000), (mkRat (821651) 1000000)), ((mkRat (242787) 1000000), (mkRat (558301) 1000000)), ((mkRat (334499) 500000), 1), ((mkRat (76249) 100000), (mkRat (55029) 62500)), ((mkRat (532749) 1000000), (mkRat (440233) 500000)), ((mkRat (878601) 1000000), 1), ((mkRat (168233) 500000), (mkRat (693579) 1000000)), ((mkRat (728419) 1000000), (mkRat (869467) 1000000))]
theorem bittt_node_rmmppppmpppStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0CutBox3 bittt_node_rmmppppmpppStage0CutData4 = some bittt_node_rmmppppmpppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0CutData5 : List Cut := (bittt_node_rmmppppmpppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmpppStage0CutBox5 : Box := [((mkRat (462333) 1000000), (mkRat (172007) 200000)), ((mkRat (462333) 1000000), (mkRat (907669) 1000000)), ((mkRat (5123) 50000), (mkRat (278963) 1000000)), ((mkRat (5123) 50000), (mkRat (49521) 125000)), ((mkRat (61599) 250000), (mkRat (532917) 1000000)), ((mkRat (96023) 500000), (mkRat (252151) 500000)), ((mkRat (502371) 1000000), (mkRat (821651) 1000000)), ((mkRat (129821) 500000), (mkRat (558301) 1000000)), ((mkRat (334499) 500000), 1), ((mkRat (76249) 100000), (mkRat (55029) 62500)), ((mkRat (532749) 1000000), (mkRat (440233) 500000)), ((mkRat (878601) 1000000), 1), ((mkRat (168233) 500000), (mkRat (693579) 1000000)), ((mkRat (728419) 1000000), (mkRat (869467) 1000000))]
theorem bittt_node_rmmppppmpppStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0CutBox4 bittt_node_rmmppppmpppStage0CutData5 = some bittt_node_rmmppppmpppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0CutData6 : List Cut := (bittt_node_rmmppppmpppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmpppStage0CutBox6 : Box := [((mkRat (462333) 1000000), (mkRat (172007) 200000)), ((mkRat (462333) 1000000), (mkRat (172007) 200000)), ((mkRat (5123) 50000), (mkRat (278963) 1000000)), ((mkRat (5123) 50000), (mkRat (396123) 1000000)), ((mkRat (61599) 250000), (mkRat (532917) 1000000)), ((mkRat (96023) 500000), (mkRat (252151) 500000)), ((mkRat (3417) 6250), (mkRat (821651) 1000000)), ((mkRat (129821) 500000), (mkRat (558301) 1000000)), ((mkRat (334499) 500000), 1), ((mkRat (76249) 100000), (mkRat (55029) 62500)), ((mkRat (532749) 1000000), (mkRat (440233) 500000)), ((mkRat (878601) 1000000), 1), ((mkRat (168233) 500000), (mkRat (689621) 1000000)), ((mkRat (364237) 500000), (mkRat (869467) 1000000))]
theorem bittt_node_rmmppppmpppStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0CutBox5 bittt_node_rmmppppmpppStage0CutData6 = some bittt_node_rmmppppmpppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0CutData7 : List Cut := (bittt_node_rmmppppmpppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmpppStage0CutBox7 : Box := [((mkRat (462333) 1000000), (mkRat (172007) 200000)), ((mkRat (462333) 1000000), (mkRat (172007) 200000)), ((mkRat (21627) 200000), (mkRat (139361) 500000)), ((mkRat (21627) 200000), (mkRat (396123) 1000000)), ((mkRat (61599) 250000), (mkRat (532917) 1000000)), ((mkRat (96023) 500000), (mkRat (252151) 500000)), ((mkRat (3417) 6250), (mkRat (821651) 1000000)), ((mkRat (129821) 500000), (mkRat (128857) 250000)), ((mkRat (334499) 500000), 1), ((mkRat (383171) 500000), (mkRat (55029) 62500)), ((mkRat (532749) 1000000), (mkRat (440233) 500000)), ((mkRat (878601) 1000000), 1), ((mkRat (168233) 500000), (mkRat (689621) 1000000)), ((mkRat (364237) 500000), (mkRat (869467) 1000000))]
theorem bittt_node_rmmppppmpppStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0CutBox6 bittt_node_rmmppppmpppStage0CutData7 = some bittt_node_rmmppppmpppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0CutData8 : List Cut := (bittt_node_rmmppppmpppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmpppStage0CutBox8 : Box := [((mkRat (462333) 1000000), (mkRat (13379) 15625)), ((mkRat (462333) 1000000), (mkRat (172007) 200000)), ((mkRat (21627) 200000), (mkRat (139361) 500000)), ((mkRat (21627) 200000), (mkRat (396123) 1000000)), ((mkRat (61599) 250000), (mkRat (532917) 1000000)), ((mkRat (96023) 500000), (mkRat (252151) 500000)), ((mkRat (3417) 6250), (mkRat (821651) 1000000)), ((mkRat (129821) 500000), (mkRat (128857) 250000)), ((mkRat (677529) 1000000), 1), ((mkRat (383171) 500000), (mkRat (109931) 125000)), ((mkRat (270581) 500000), (mkRat (175917) 200000)), ((mkRat (878601) 1000000), 1), ((mkRat (168233) 500000), (mkRat (689621) 1000000)), ((mkRat (364237) 500000), (mkRat (869467) 1000000))]
theorem bittt_node_rmmppppmpppStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0CutBox7 bittt_node_rmmppppmpppStage0CutData8 = some bittt_node_rmmppppmpppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0CutData9 : List Cut := (bittt_node_rmmppppmpppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmpppStage0CutBox9 : Box := [((mkRat (462333) 1000000), (mkRat (13379) 15625)), ((mkRat (462333) 1000000), (mkRat (172007) 200000)), ((mkRat (21627) 200000), (mkRat (139361) 500000)), ((mkRat (21627) 200000), (mkRat (396123) 1000000)), ((mkRat (61599) 250000), (mkRat (105773) 200000)), ((mkRat (96023) 500000), (mkRat (62851) 125000)), ((mkRat (3417) 6250), (mkRat (820103) 1000000)), ((mkRat (129821) 500000), (mkRat (128857) 250000)), ((mkRat (84741) 125000), 1), ((mkRat (383171) 500000), (mkRat (109931) 125000)), ((mkRat (270581) 500000), (mkRat (175917) 200000)), ((mkRat (440157) 500000), 1), ((mkRat (168233) 500000), (mkRat (689621) 1000000)), ((mkRat (364237) 500000), (mkRat (869467) 1000000))]
theorem bittt_node_rmmppppmpppStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0CutBox8 bittt_node_rmmppppmpppStage0CutData9 = some bittt_node_rmmppppmpppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0CutData10 : List Cut := (bittt_node_rmmppppmpppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmpppStage0CutBox10 : Box := [((mkRat (462333) 1000000), (mkRat (13379) 15625)), ((mkRat (462333) 1000000), (mkRat (172007) 200000)), ((mkRat (21627) 200000), (mkRat (139361) 500000)), ((mkRat (21627) 200000), (mkRat (396123) 1000000)), ((mkRat (63447) 250000), (mkRat (105773) 200000)), ((mkRat (96023) 500000), (mkRat (62851) 125000)), ((mkRat (3417) 6250), (mkRat (820103) 1000000)), ((mkRat (132427) 500000), (mkRat (128857) 250000)), ((mkRat (84741) 125000), 1), ((mkRat (383171) 500000), (mkRat (109931) 125000)), ((mkRat (270581) 500000), (mkRat (175917) 200000)), ((mkRat (440157) 500000), 1), ((mkRat (342943) 1000000), (mkRat (689621) 1000000)), ((mkRat (364237) 500000), (mkRat (866573) 1000000))]
theorem bittt_node_rmmppppmpppStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0CutBox9 bittt_node_rmmppppmpppStage0CutData10 = some bittt_node_rmmppppmpppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0CutData11 : List Cut := (bittt_node_rmmppppmpppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmpppStage0CutBox11 : Box := [((mkRat (462333) 1000000), (mkRat (13379) 15625)), ((mkRat (462333) 1000000), (mkRat (13379) 15625)), ((mkRat (21627) 200000), (mkRat (139361) 500000)), ((mkRat (21627) 200000), (mkRat (396123) 1000000)), ((mkRat (63447) 250000), (mkRat (105773) 200000)), ((mkRat (48561) 250000), (mkRat (62851) 125000)), ((mkRat (277003) 500000), (mkRat (820103) 1000000)), ((mkRat (132427) 500000), (mkRat (128857) 250000)), ((mkRat (84741) 125000), 1), ((mkRat (383171) 500000), (mkRat (109931) 125000)), ((mkRat (270581) 500000), (mkRat (175917) 200000)), ((mkRat (440157) 500000), 1), ((mkRat (342943) 1000000), (mkRat (343517) 500000)), ((mkRat (182771) 250000), (mkRat (866573) 1000000))]
theorem bittt_node_rmmppppmpppStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0CutBox10 bittt_node_rmmppppmpppStage0CutData11 = some bittt_node_rmmppppmpppStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0CutData12 : List Cut := (bittt_node_rmmppppmpppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmpppStage0CutBox12 : Box := [((mkRat (462333) 1000000), (mkRat (13379) 15625)), ((mkRat (462333) 1000000), (mkRat (13379) 15625)), ((mkRat (27153) 250000), (mkRat (17097) 62500)), ((mkRat (27153) 250000), (mkRat (392281) 1000000)), ((mkRat (63447) 250000), (mkRat (105773) 200000)), ((mkRat (48561) 250000), (mkRat (62851) 125000)), ((mkRat (277003) 500000), (mkRat (820103) 1000000)), ((mkRat (132427) 500000), (mkRat (128857) 250000)), ((mkRat (84741) 125000), 1), ((mkRat (767631) 1000000), (mkRat (109931) 125000)), ((mkRat (270581) 500000), (mkRat (175917) 200000)), ((mkRat (440157) 500000), 1), ((mkRat (342943) 1000000), (mkRat (343517) 500000)), ((mkRat (182771) 250000), (mkRat (866573) 1000000))]
theorem bittt_node_rmmppppmpppStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0CutBox11 bittt_node_rmmppppmpppStage0CutData12 = some bittt_node_rmmppppmpppStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0CutData13 : List Cut := (bittt_node_rmmppppmpppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmpppStage0CutBox13 : Box := [((mkRat (462333) 1000000), (mkRat (851219) 1000000)), ((mkRat (462333) 1000000), (mkRat (13379) 15625)), ((mkRat (27153) 250000), (mkRat (17097) 62500)), ((mkRat (27153) 250000), (mkRat (392281) 1000000)), ((mkRat (63447) 250000), (mkRat (105773) 200000)), ((mkRat (48561) 250000), (mkRat (62851) 125000)), ((mkRat (277003) 500000), (mkRat (820103) 1000000)), ((mkRat (132427) 500000), (mkRat (128857) 250000)), ((mkRat (679263) 1000000), 1), ((mkRat (767631) 1000000), (mkRat (879337) 1000000)), ((mkRat (541871) 1000000), (mkRat (109919) 125000)), ((mkRat (440157) 500000), 1), ((mkRat (342943) 1000000), (mkRat (343517) 500000)), ((mkRat (182771) 250000), (mkRat (866573) 1000000))]
theorem bittt_node_rmmppppmpppStage0Cut13_checked : fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0CutBox12 bittt_node_rmmppppmpppStage0CutData13 = some bittt_node_rmmppppmpppStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0CutData14 : List Cut := (bittt_node_rmmppppmpppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmpppStage0CutBox14 : Box := [((mkRat (462333) 1000000), (mkRat (851219) 1000000)), ((mkRat (470381) 1000000), (mkRat (13379) 15625)), ((mkRat (27153) 250000), (mkRat (17097) 62500)), ((mkRat (27153) 250000), (mkRat (392281) 1000000)), ((mkRat (63447) 250000), (mkRat (105701) 200000)), ((mkRat (48561) 250000), (mkRat (61289) 125000)), ((mkRat (277003) 500000), (mkRat (409983) 500000)), ((mkRat (132427) 500000), (mkRat (128857) 250000)), ((mkRat (680687) 1000000), 1), ((mkRat (767631) 1000000), (mkRat (879337) 1000000)), ((mkRat (541871) 1000000), (mkRat (109919) 125000)), ((mkRat (440157) 500000), 1), ((mkRat (342943) 1000000), (mkRat (343517) 500000)), ((mkRat (182771) 250000), (mkRat (866573) 1000000))]
theorem bittt_node_rmmppppmpppStage0Cut14_checked : fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0CutBox13 bittt_node_rmmppppmpppStage0CutData14 = some bittt_node_rmmppppmpppStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0CutData15 : List Cut := (bittt_node_rmmppppmpppStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmmppppmpppStage0CutBox15 : Box := [((mkRat (462333) 1000000), (mkRat (851219) 1000000)), ((mkRat (470381) 1000000), (mkRat (13379) 15625)), ((mkRat (27153) 250000), (mkRat (17097) 62500)), ((mkRat (27153) 250000), (mkRat (392281) 1000000)), ((mkRat (63447) 250000), (mkRat (105701) 200000)), ((mkRat (97697) 500000), (mkRat (61289) 125000)), ((mkRat (277003) 500000), (mkRat (409983) 500000)), ((mkRat (132427) 500000), (mkRat (128857) 250000)), ((mkRat (680687) 1000000), 1), ((mkRat (767631) 1000000), (mkRat (879337) 1000000)), ((mkRat (543297) 1000000), (mkRat (109919) 125000)), ((mkRat (110471) 125000), 1), ((mkRat (34637) 100000), (mkRat (343517) 500000)), ((mkRat (182771) 250000), (mkRat (216131) 250000))]
theorem bittt_node_rmmppppmpppStage0Cut15_checked : fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0CutBox14 bittt_node_rmmppppmpppStage0CutData15 = some bittt_node_rmmppppmpppStage0CutBox15 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0CutData16 : List Cut := (bittt_node_rmmppppmpppStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmmppppmpppStage0CutBox16 : Box := [((mkRat (462333) 1000000), (mkRat (851219) 1000000)), ((mkRat (470381) 1000000), (mkRat (13379) 15625)), ((mkRat (27153) 250000), (mkRat (17097) 62500)), ((mkRat (27153) 250000), (mkRat (392281) 1000000)), ((mkRat (128507) 500000), (mkRat (105701) 200000)), ((mkRat (97697) 500000), (mkRat (61289) 125000)), ((mkRat (556989) 1000000), (mkRat (409983) 500000)), ((mkRat (267543) 1000000), (mkRat (128857) 250000)), ((mkRat (680687) 1000000), 1), ((mkRat (767631) 1000000), (mkRat (879337) 1000000)), ((mkRat (543297) 1000000), (mkRat (109919) 125000)), ((mkRat (110471) 125000), 1), ((mkRat (34637) 100000), (mkRat (137189) 200000)), ((mkRat (731619) 1000000), (mkRat (216131) 250000))]
theorem bittt_node_rmmppppmpppStage0Cut16_checked : fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0CutBox15 bittt_node_rmmppppmpppStage0CutData16 = some bittt_node_rmmppppmpppStage0CutBox16 := by
  decide +kernel

def bittt_node_rmmppppmpppStage0CutData17 : List Cut := (bittt_node_rmmppppmpppStage0.coordinate.updates.drop 80).take 3
def bittt_node_rmmppppmpppStage0CutBox17 : Box := [((mkRat (470381) 1000000), (mkRat (851219) 1000000)), ((mkRat (470381) 1000000), (mkRat (851219) 1000000)), ((mkRat (27153) 250000), (mkRat (17097) 62500)), ((mkRat (27153) 250000), (mkRat (97989) 250000)), ((mkRat (128507) 500000), (mkRat (105701) 200000)), ((mkRat (97697) 500000), (mkRat (61289) 125000)), ((mkRat (556989) 1000000), (mkRat (409983) 500000)), ((mkRat (267543) 1000000), (mkRat (128857) 250000)), ((mkRat (680687) 1000000), 1), ((mkRat (767631) 1000000), (mkRat (879337) 1000000)), ((mkRat (543297) 1000000), (mkRat (109919) 125000)), ((mkRat (110471) 125000), 1), ((mkRat (34637) 100000), (mkRat (137189) 200000)), ((mkRat (731619) 1000000), (mkRat (216131) 250000))]
theorem bittt_node_rmmppppmpppStage0Cut17_checked : fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0CutBox16 bittt_node_rmmppppmpppStage0CutData17 = some bittt_node_rmmppppmpppStage0CutBox17 := by
  decide +kernel

theorem bittt_node_rmmppppmpppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0.coordinate.updates = some bittt_node_rmmppppmpppStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmpppStage0CutData1 ++ (bittt_node_rmmppppmpppStage0CutData2 ++ (bittt_node_rmmppppmpppStage0CutData3 ++ (bittt_node_rmmppppmpppStage0CutData4 ++ (bittt_node_rmmppppmpppStage0CutData5 ++ (bittt_node_rmmppppmpppStage0CutData6 ++ (bittt_node_rmmppppmpppStage0CutData7 ++ (bittt_node_rmmppppmpppStage0CutData8 ++ (bittt_node_rmmppppmpppStage0CutData9 ++ (bittt_node_rmmppppmpppStage0CutData10 ++ (bittt_node_rmmppppmpppStage0CutData11 ++ (bittt_node_rmmppppmpppStage0CutData12 ++ (bittt_node_rmmppppmpppStage0CutData13 ++ (bittt_node_rmmppppmpppStage0CutData14 ++ (bittt_node_rmmppppmpppStage0CutData15 ++ (bittt_node_rmmppppmpppStage0CutData16 ++ (bittt_node_rmmppppmpppStage0CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmpppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmpppStage0CutBox17 = bittt_node_rmmppppmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0Input updates = some bittt_node_rmmppppmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmpppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmpppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmpppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmpppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmpppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmpppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmpppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmpppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmpppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmpppStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmpppStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmpppStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmpppStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmpppStage0Cut14_checked (fastRefineBox_compose bittt_node_rmmppppmpppStage0Cut15_checked (fastRefineBox_compose bittt_node_rmmppppmpppStage0Cut16_checked (bittt_node_rmmppppmpppStage0Cut17_checked))))))))))))))))))

theorem bittt_node_rmmppppmpppStage0Coordinate_checked :
    bittt_node_rmmppppmpppStage0.coordinate.check .bittt bittt_node_rmmppppmpppStage0Input bittt_node_rmmppppmpppStage0Facts6 bittt_node_rmmppppmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmpppStage0Factors_checked bittt_node_rmmppppmpppStage0Cuts_checked

theorem bittt_node_rmmppppmpppStage0_checked : bittt_node_rmmppppmpppStage0.check .bittt bittt_node_rmmppppmpppStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmpppStage0Signs_checked bittt_node_rmmppppmpppStage0Area_checked (bittt_node_rmmppppmpppStage0Records_eq ▸ bittt_node_rmmppppmpppStage0Coordinate_checked)

def bittt_node_rmmppppmpppEndInput : Box := [((mkRat (470381) 1000000), (mkRat (851219) 1000000)), ((mkRat (470381) 1000000), (mkRat (851219) 1000000)), ((mkRat (27153) 250000), (mkRat (17097) 62500)), ((mkRat (27153) 250000), (mkRat (97989) 250000)), ((mkRat (128507) 500000), (mkRat (105701) 200000)), ((mkRat (97697) 500000), (mkRat (61289) 125000)), ((mkRat (556989) 1000000), (mkRat (409983) 500000)), ((mkRat (267543) 1000000), (mkRat (128857) 250000)), ((mkRat (680687) 1000000), 1), ((mkRat (767631) 1000000), (mkRat (879337) 1000000)), ((mkRat (543297) 1000000), (mkRat (109919) 125000)), ((mkRat (110471) 125000), 1), ((mkRat (34637) 100000), (mkRat (137189) 200000)), ((mkRat (731619) 1000000), (mkRat (216131) 250000))]

def bittt_node_rmmppppmpppEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmmppppmpppEndSignData1 : List SignStep := (bittt_node_rmmppppmpppEnd.signs.drop 0).take 8
def bittt_node_rmmppppmpppEndFacts1 : List SFact := bittt_node_rmmppppmpppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpppEndFacts0
theorem bittt_node_rmmppppmpppEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts0 bittt_node_rmmppppmpppEndSignData1 = some bittt_node_rmmppppmpppEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmpppEndSignData2 : List SignStep := (bittt_node_rmmppppmpppEnd.signs.drop 8).take 8
def bittt_node_rmmppppmpppEndFacts2 : List SFact := bittt_node_rmmppppmpppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpppEndFacts1
theorem bittt_node_rmmppppmpppEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts1 bittt_node_rmmppppmpppEndSignData2 = some bittt_node_rmmppppmpppEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmpppEndSignData3 : List SignStep := (bittt_node_rmmppppmpppEnd.signs.drop 16).take 8
def bittt_node_rmmppppmpppEndFacts3 : List SFact := bittt_node_rmmppppmpppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpppEndFacts2
theorem bittt_node_rmmppppmpppEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts2 bittt_node_rmmppppmpppEndSignData3 = some bittt_node_rmmppppmpppEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmpppEndSignData4 : List SignStep := (bittt_node_rmmppppmpppEnd.signs.drop 24).take 8
def bittt_node_rmmppppmpppEndFacts4 : List SFact := bittt_node_rmmppppmpppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpppEndFacts3
theorem bittt_node_rmmppppmpppEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts3 bittt_node_rmmppppmpppEndSignData4 = some bittt_node_rmmppppmpppEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmpppEndSignData5 : List SignStep := (bittt_node_rmmppppmpppEnd.signs.drop 32).take 8
def bittt_node_rmmppppmpppEndFacts5 : List SFact := bittt_node_rmmppppmpppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpppEndFacts4
theorem bittt_node_rmmppppmpppEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts4 bittt_node_rmmppppmpppEndSignData5 = some bittt_node_rmmppppmpppEndFacts5 := by
  decide +kernel

def bittt_node_rmmppppmpppEndSignData6 : List SignStep := (bittt_node_rmmppppmpppEnd.signs.drop 40).take 2
def bittt_node_rmmppppmpppEndFacts6 : List SFact := bittt_node_rmmppppmpppEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpppEndFacts5
theorem bittt_node_rmmppppmpppEndSigns6_checked :
    replaySigns .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts5 bittt_node_rmmppppmpppEndSignData6 = some bittt_node_rmmppppmpppEndFacts6 := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts0 bittt_node_rmmppppmpppEnd.signs = some bittt_node_rmmppppmpppEndFacts6 := by
  let chunks := bittt_node_rmmppppmpppEndSignData1 ++ (bittt_node_rmmppppmpppEndSignData2 ++ (bittt_node_rmmppppmpppEndSignData3 ++ (bittt_node_rmmppppmpppEndSignData4 ++ (bittt_node_rmmppppmpppEndSignData5 ++ (bittt_node_rmmppppmpppEndSignData6)))))
  have hSteps : chunks = bittt_node_rmmppppmpppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts0 steps = some bittt_node_rmmppppmpppEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmmppppmpppEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmpppEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmpppEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmpppEndSigns4_checked (replaySigns_compose bittt_node_rmmppppmpppEndSigns5_checked (bittt_node_rmmppppmpppEndSigns6_checked))))))

theorem bittt_node_rmmppppmpppEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmpppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmpppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndSeeds2_checked :
    (listSlice bittt_node_rmmppppmpppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndSeeds3_checked :
    (listSlice bittt_node_rmmppppmpppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndSeeds4_checked :
    (listSlice bittt_node_rmmppppmpppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndSeeds5_checked :
    (listSlice bittt_node_rmmppppmpppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndSeeds6_checked :
    (listSlice bittt_node_rmmppppmpppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndSeeds7_checked :
    (listSlice bittt_node_rmmppppmpppEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndSeeds8_checked :
    (listSlice bittt_node_rmmppppmpppEnd.area.seeds (64,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndSeeds_checked : bittt_node_rmmppppmpppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmpppEndSeeds0_checked, bittt_node_rmmppppmpppEndSeeds1_checked, bittt_node_rmmppppmpppEndSeeds2_checked, bittt_node_rmmppppmpppEndSeeds3_checked, bittt_node_rmmppppmpppEndSeeds4_checked, bittt_node_rmmppppmpppEndSeeds5_checked, bittt_node_rmmppppmpppEndSeeds6_checked, bittt_node_rmmppppmpppEndSeeds7_checked, bittt_node_rmmppppmpppEndSeeds8_checked]

def bittt_node_rmmppppmpppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (470381) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (60447251167) 500000000000))⟩,
    ⟨17, true, ((mkRat (320182231747) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (470381) 1000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (13949682067) 15625000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (84006396707) 250000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (162436353589) 1000000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (460002983997) 1000000000000))⟩,
    ⟨128, true, ((mkRat (112501494151) 250000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (119340312501) 1000000000000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (49665618239) 250000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (724573785961) 1000000000000))⟩,
    ⟨13, false, ((mkRat (851219) 1000000))⟩,
    ⟨27, false, ((mkRat (748508361803) 1000000000000))⟩,
    ⟨34, false, ((mkRat (61762714591) 62500000000))⟩,
    ⟨37, false, ((mkRat (201351555889) 250000000000))⟩,
    ⟨38, false, ((mkRat (235247856559) 250000000000))⟩,
    ⟨39, false, ((mkRat (20672601539) 25000000000))⟩,
    ⟨46, false, ((mkRat (197726904921) 250000000000))⟩,
    ⟨47, false, ((mkRat (229156515457) 250000000000))⟩,
    ⟨48, false, ((mkRat (24480130937) 31250000000))⟩,
    ⟨67, false, ((mkRat (538913400501) 1000000000000))⟩,
    ⟨134, false, ((mkRat (167854132541) 250000000000))⟩,
    ⟨137, false, ((mkRat (30829) 40000))⟩,
    ⟨347, false, ((mkRat (6870150163) 10000000000))⟩,
    ⟨348, false, ((mkRat (8587854839) 12500000000))⟩,
    ⟨467, false, ((mkRat (119760173273) 200000000000))⟩,
    ⟨12, true, ((mkRat (153447) 500000))⟩,
    ⟨134, true, ((mkRat (15267) 50000))⟩,
    ⟨379, false, ((mkRat (62627) 125000))⟩,
    ⟨27, true, ((mkRat (90491) 250000))⟩,
    ⟨45, true, ((mkRat (100193) 1000000))⟩,
    ⟨35, true, ((mkRat (2919) 25000))⟩,
    ⟨45, true, ((mkRat (75901) 500000))⟩,
    ⟨35, true, ((mkRat (33953) 250000))⟩,
    ⟨58, true, ((mkRat (47909) 500000))⟩,
    ⟨59, true, ((mkRat (47909) 500000))⟩,
    ⟨79, true, ((mkRat (68589) 500000))⟩,
    ⟨36, true, ((mkRat (37763) 200000))⟩,
    ⟨367, true, ((mkRat (5931) 50000))⟩,
    ⟨347, true, ((mkRat (294003) 1000000))⟩,
    ⟨379, true, ((mkRat (68589) 500000))⟩,
    ⟨78, true, ((mkRat (30857) 200000))⟩,
    ⟨135, true, ((mkRat (146191) 1000000))⟩,
    ⟨126, true, ((mkRat (33759) 250000))⟩,
    ⟨146, true, ((mkRat (22693) 125000))⟩,
    ⟨156, true, ((mkRat (98351) 1000000))⟩,
    ⟨567, true, ((mkRat (14023) 125000))⟩,
    ⟨568, true, ((mkRat (55713) 500000))⟩,
    ⟨456, true, ((mkRat (13103) 100000))⟩,
    ⟨79, true, ((mkRat (90767) 500000))⟩,
    ⟨389, true, ((mkRat (85327) 500000))⟩,
    ⟨49, true, ((mkRat (35827) 200000))⟩,
    ⟨579, true, ((mkRat (30951) 250000))⟩,
    ⟨679, true, ((mkRat (13091) 100000))⟩,
    ⟨389, true, ((mkRat (95411) 500000))⟩,
    ⟨16, true, ((mkRat (62449) 200000))⟩,
    ⟨46, false, ((mkRat (706389) 1000000))⟩,
    ⟨46, true, ((mkRat (46979) 125000))⟩,
    ⟨47, true, ((mkRat (453669) 1000000))⟩,
    ⟨67, true, ((mkRat (37273) 125000))⟩,
    ⟨134, true, ((mkRat (45943) 125000))⟩,
    ⟨347, true, ((mkRat (161589) 500000))⟩,
    ⟨348, true, ((mkRat (188411) 500000))⟩,
    ⟨357, true, ((mkRat (80951) 250000))⟩,
    ⟨467, true, ((mkRat (31691) 100000))⟩,
    ⟨356, true, ((mkRat (105297) 1000000))⟩,
    ⟨459, true, ((mkRat (107793) 1000000))⟩,
    ⟨67, false, ((mkRat (6113) 12500))⟩,
    ⟨367, true, ((mkRat (127061) 1000000))⟩,
    ⟨368, true, ((mkRat (137311) 1000000))⟩,
    ⟨45, true, ((mkRat (179589) 1000000))⟩,
    ⟨36, false, ((mkRat (190081) 500000))⟩,
    ⟨69, true, ((mkRat (37437) 125000))⟩,
    ⟨146, true, ((mkRat (194643) 1000000))⟩,
    ⟨368, false, ((mkRat (350207) 1000000))⟩,
    ⟨678, true, ((mkRat (24973) 250000))⟩,
    ⟨235, true, ((mkRat (106911) 1000000))⟩,
    ⟨379, true, ((mkRat (47919) 250000))⟩,
    ⟨679, true, ((mkRat (149197) 1000000))⟩,
    ⟨35, true, ((mkRat (167883) 1000000))⟩,
    ⟨358, false, ((mkRat (632011) 1000000))⟩,
    ⟨457, false, ((mkRat (681873) 1000000))⟩,
    ⟨26, true, ((mkRat (174899) 1000000))⟩,
    ⟨46, false, ((mkRat (175391) 250000))⟩,
    ⟨67, false, ((mkRat (4751) 10000))⟩,
    ⟨49, true, ((mkRat (91133) 500000))⟩,
    ⟨467, false, ((mkRat (555943) 1000000))⟩,
    ⟨47, true, ((mkRat (571) 1250))⟩,
    ⟨134, true, ((mkRat (380643) 1000000))⟩,
    ⟨347, true, ((mkRat (94419) 250000))⟩,
    ⟨457, true, ((mkRat (324597) 1000000))⟩,
    ⟨467, true, ((mkRat (335197) 1000000))⟩,
    ⟨15, true, ((mkRat (30949) 250000))⟩,
    ⟨27, true, ((mkRat (37333) 100000))⟩,
    ⟨25, true, ((mkRat (53657) 500000))⟩,
    ⟨45, true, ((mkRat (99153) 500000))⟩,
    ⟨35, true, ((mkRat (172809) 1000000))⟩,
    ⟨59, true, ((mkRat (59543) 500000))⟩,
    ⟨79, true, ((mkRat (182377) 1000000))⟩,
    ⟨367, true, ((mkRat (68737) 500000))⟩,
    ⟨379, true, ((mkRat (52331) 250000))⟩,
    ⟨49, true, ((mkRat (18269) 100000))⟩,
    ⟨567, true, ((mkRat (116221) 1000000))⟩,
    ⟨569, true, ((mkRat (21141) 200000))⟩,
    ⟨78, true, ((mkRat (6507) 40000))⟩,
    ⟨135, true, ((mkRat (76071) 500000))⟩,
    ⟨146, true, ((mkRat (115321) 500000))⟩,
    ⟨156, true, ((mkRat (4357) 40000))⟩,
    ⟨456, true, ((mkRat (81367) 500000))⟩,
    ⟨245, true, ((mkRat (157209) 1000000))⟩,
    ⟨257, true, ((mkRat (200839) 1000000))⟩,
    ⟨79, true, ((mkRat (48499) 250000))⟩,
    ⟨389, true, ((mkRat (199311) 1000000))⟩,
    ⟨12, true, ((mkRat (32411) 100000))⟩,
    ⟨16, true, ((mkRat (325721) 1000000))⟩,
    ⟨357, false, ((mkRat (269799) 500000))⟩,
    ⟨46, true, ((mkRat (11351) 25000))⟩,
    ⟨47, true, ((mkRat (234843) 500000))⟩,
    ⟨67, true, ((mkRat (302221) 1000000))⟩,
    ⟨69, true, ((mkRat (317791) 1000000))⟩,
    ⟨134, true, ((mkRat (208321) 500000))⟩,
    ⟨347, true, ((mkRat (98831) 250000))⟩,
    ⟨357, true, ((mkRat (22437) 62500))⟩,
    ⟨359, true, ((mkRat (152001) 500000))⟩,
    ⟨579, true, ((mkRat (143651) 1000000))⟩,
    ⟨459, true, ((mkRat (10903) 100000))⟩,
    ⟨367, true, ((mkRat (70423) 500000))⟩,
    ⟨45, true, ((mkRat (40773) 200000))⟩,
    ⟨59, true, ((mkRat (121759) 1000000))⟩,
    ⟨345, false, ((mkRat (115449) 200000))⟩,
    ⟨36, false, ((mkRat (18117) 50000))⟩,
    ⟨678, true, ((mkRat (25209) 250000))⟩,
    ⟨25, true, ((mkRat (113177) 1000000))⟩,
    ⟨35, true, ((mkRat (86607) 500000))⟩,
    ⟨235, true, ((mkRat (53503) 500000))⟩,
    ⟨679, true, ((mkRat (152567) 1000000))⟩,
    ⟨15, true, ((mkRat (63217) 500000))⟩,
    ⟨457, false, ((mkRat (166649) 250000))⟩,
    ⟨26, true, ((mkRat (177283) 1000000))⟩,
    ⟨67, false, ((mkRat (472881) 1000000))⟩,
    ⟨36, true, ((mkRat (190761) 1000000))⟩,
    ⟨49, true, ((mkRat (92217) 500000))⟩,
    ⟨346, false, ((mkRat (263129) 1000000))⟩,
    ⟨467, false, ((mkRat (273811) 500000))⟩,
    ⟨16, true, ((mkRat (328359) 1000000))⟩,
    ⟨27, true, ((mkRat (50877) 125000))⟩,
    ⟨47, true, ((mkRat (47143) 100000))⟩,
    ⟨69, true, ((mkRat (20029) 62500))⟩,
    ⟨457, true, ((mkRat (345681) 1000000))⟩,
    ⟨467, true, ((mkRat (338567) 1000000))⟩,
    ⟨15, true, ((mkRat (63773) 500000))⟩,
    ⟨25, true, ((mkRat (3591) 31250))⟩,
    ⟨35, true, ((mkRat (8689) 50000))⟩,
    ⟨45, true, ((mkRat (204807) 1000000))⟩,
    ⟨35, true, ((mkRat (174003) 1000000))⟩,
    ⟨59, true, ((mkRat (122047) 1000000))⟩,
    ⟨36, true, ((mkRat (23861) 125000))⟩,
    ⟨367, true, ((mkRat (5667) 40000))⟩,
    ⟨379, true, ((mkRat (43117) 200000))⟩,
    ⟨49, true, ((mkRat (18467) 100000))⟩,
    ⟨567, true, ((mkRat (124189) 1000000))⟩,
    ⟨569, true, ((mkRat (116997) 1000000))⟩,
    ⟨78, true, ((mkRat (5151) 31250))⟩,
    ⟨135, true, ((mkRat (76091) 500000))⟩,
    ⟨146, true, ((mkRat (61937) 250000))⟩,
    ⟨156, true, ((mkRat (109703) 1000000))⟩,
    ⟨456, true, ((mkRat (175697) 1000000))⟩,
    ⟨245, true, ((mkRat (165477) 1000000))⟩,
    ⟨257, true, ((mkRat (213229) 1000000))⟩,
    ⟨79, true, ((mkRat (196677) 1000000))⟩,
    ⟨389, true, ((mkRat (100551) 500000))⟩,
    ⟨12, true, ((mkRat (167729) 500000))⟩,
    ⟨16, true, ((mkRat (330249) 1000000))⟩,
    ⟨24, true, ((mkRat (121299) 250000))⟩,
    ⟨27, true, ((mkRat (421141) 1000000))⟩,
    ⟨47, true, ((mkRat (482697) 1000000))⟩,
    ⟨357, false, ((mkRat (134601) 250000))⟩,
    ⟨46, true, ((mkRat (14797) 31250))⟩,
    ⟨67, true, ((mkRat (310189) 1000000))⟩,
    ⟨69, true, ((mkRat (83011) 250000))⟩,
    ⟨134, true, ((mkRat (108437) 250000))⟩,
    ⟨347, true, ((mkRat (80317) 200000))⟩,
    ⟨357, true, ((mkRat (371161) 1000000))⟩,
    ⟨359, true, ((mkRat (157647) 500000))⟩,
    ⟨579, true, ((mkRat (29871) 200000))⟩,
    ⟨356, true, ((mkRat (26391) 250000))⟩,
    ⟨459, true, ((mkRat (27347) 250000))⟩,
    ⟨367, true, ((mkRat (28577) 200000))⟩,
    ⟨45, true, ((mkRat (51843) 250000))⟩,
    ⟨59, true, ((mkRat (61313) 500000))⟩,
    ⟨36, false, ((mkRat (352333) 1000000))⟩,
    ⟨67, false, ((mkRat (235817) 500000))⟩,
    ⟨678, true, ((mkRat (50539) 500000))⟩,
    ⟨35, true, ((mkRat (174771) 1000000))⟩,
    ⟨679, true, ((mkRat (154097) 1000000))⟩,
    ⟨15, true, ((mkRat (2004) 15625))⟩,
    ⟨25, true, ((mkRat (118001) 1000000))⟩,
    ⟨345, false, ((mkRat (571181) 1000000))⟩,
    ⟨457, false, ((mkRat (663117) 1000000))⟩,
    ⟨26, true, ((mkRat (180907) 1000000))⟩,
    ⟨36, true, ((mkRat (193457) 1000000))⟩,
    ⟨49, true, ((mkRat (37239) 200000))⟩,
    ⟨346, false, ((mkRat (248703) 1000000))⟩,
    ⟨467, false, ((mkRat (545971) 1000000))⟩,
    ⟨16, true, ((mkRat (330959) 1000000))⟩,
    ⟨27, true, ((mkRat (42423) 100000))⟩,
    ⟨67, false, ((mkRat (93813) 200000))⟩,
    ⟨69, true, ((mkRat (332623) 1000000))⟩,
    ⟨457, true, ((mkRat (351743) 1000000))⟩,
    ⟨467, true, ((mkRat (340097) 1000000))⟩,
    ⟨15, true, ((mkRat (129099) 1000000))⟩,
    ⟨25, true, ((mkRat (59989) 500000))⟩,
    ⟨35, true, ((mkRat (17553) 100000))⟩,
    ⟨45, true, ((mkRat (208287) 1000000))⟩,
    ⟨35, true, ((mkRat (175953) 1000000))⟩,
    ⟨59, true, ((mkRat (61551) 500000))⟩,
    ⟨36, true, ((mkRat (193649) 1000000))⟩,
    ⟨367, true, ((mkRat (144007) 1000000))⟩,
    ⟨379, true, ((mkRat (108453) 500000))⟩,
    ⟨567, true, ((mkRat (32737) 250000))⟩,
    ⟨569, true, ((mkRat (62103) 500000))⟩,
    ⟨78, true, ((mkRat (165329) 1000000))⟩,
    ⟨146, true, ((mkRat (259759) 1000000))⟩,
    ⟨156, true, ((mkRat (22263) 200000))⟩,
    ⟨456, true, ((mkRat (183291) 1000000))⟩,
    ⟨245, true, ((mkRat (170367) 1000000))⟩,
    ⟨257, true, ((mkRat (22067) 100000))⟩,
    ⟨79, true, ((mkRat (24699) 125000))⟩,
    ⟨679, true, ((mkRat (15507) 100000))⟩,
    ⟨389, true, ((mkRat (201737) 1000000))⟩,
    ⟨12, true, ((mkRat (342077) 1000000))⟩,
    ⟨16, true, ((mkRat (166707) 500000))⟩,
    ⟨24, true, ((mkRat (62329) 125000))⟩,
    ⟨27, true, ((mkRat (27103) 62500))⟩,
    ⟨47, true, ((mkRat (244479) 500000))⟩,
    ⟨357, false, ((mkRat (268227) 500000))⟩,
    ⟨46, true, ((mkRat (242289) 500000))⟩,
    ⟨67, true, ((mkRat (79237) 250000))⟩,
    ⟨69, true, ((mkRat (85077) 250000))⟩,
    ⟨134, true, ((mkRat (445759) 1000000))⟩,
    ⟨347, true, ((mkRat (201453) 500000))⟩,
    ⟨357, true, ((mkRat (380519) 1000000))⟩,
    ⟨359, true, ((mkRat (32277) 100000))⟩,
    ⟨467, true, ((mkRat (34107) 100000))⟩,
    ⟨579, true, ((mkRat (153511) 1000000))⟩,
    ⟨356, true, ((mkRat (52959) 500000))⟩,
    ⟨459, true, ((mkRat (109661) 1000000))⟩,
    ⟨367, true, ((mkRat (72133) 500000))⟩,
    ⟨35, false, ((mkRat (20743) 62500))⟩,
    ⟨45, true, ((mkRat (209909) 1000000))⟩,
    ⟨36, false, ((mkRat (344193) 1000000))⟩,
    ⟨67, false, ((mkRat (116873) 250000))⟩,
    ⟨678, true, ((mkRat (50567) 500000))⟩,
    ⟨679, true, ((mkRat (3881) 25000))⟩,
    ⟨15, true, ((mkRat (65011) 500000))⟩,
    ⟨25, true, ((mkRat (24451) 200000))⟩,
    ⟨35, true, ((mkRat (176583) 1000000))⟩,
    ⟨345, false, ((mkRat (564353) 1000000))⟩,
    ⟨457, false, ((mkRat (660543) 1000000))⟩,
    ⟨26, true, ((mkRat (36737) 200000))⟩,
    ⟨36, true, ((mkRat (12291) 62500))⟩,
    ⟨49, true, ((mkRat (187043) 1000000))⟩,
    ⟨346, false, ((mkRat (235619) 1000000))⟩,
    ⟨467, false, ((mkRat (136063) 250000))⟩,
    ⟨16, true, ((mkRat (334337) 1000000))⟩,
    ⟨27, true, ((mkRat (17437) 40000))⟩,
    ⟨46, false, ((mkRat (174637) 250000))⟩,
    ⟨67, false, ((mkRat (92897) 200000))⟩,
    ⟨359, true, ((mkRat (80781) 250000))⟩,
    ⟨457, true, ((mkRat (89043) 250000))⟩,
    ⟨467, true, ((mkRat (8531) 25000))⟩,
    ⟨15, true, ((mkRat (16381) 125000))⟩,
    ⟨25, true, ((mkRat (124059) 1000000))⟩,
    ⟨35, true, ((mkRat (5561) 31250))⟩,
    ⟨45, true, ((mkRat (105561) 500000))⟩,
    ⟨35, true, ((mkRat (22291) 125000))⟩,
    ⟨59, true, ((mkRat (24777) 200000))⟩,
    ⟨36, true, ((mkRat (12309) 62500))⟩,
    ⟨367, true, ((mkRat (145609) 1000000))⟩,
    ⟨379, true, ((mkRat (108687) 500000))⟩,
    ⟨569, true, ((mkRat (813) 6250))⟩,
    ⟨567, true, ((mkRat (136877) 1000000))⟩,
    ⟨78, true, ((mkRat (165499) 1000000))⟩,
    ⟨146, true, ((mkRat (16803) 62500))⟩,
    ⟨156, true, ((mkRat (28183) 250000))⟩,
    ⟨456, true, ((mkRat (189521) 1000000))⟩,
    ⟨245, true, ((mkRat (174197) 1000000))⟩,
    ⟨257, true, ((mkRat (112931) 500000))⟩,
    ⟨79, true, ((mkRat (98897) 500000))⟩,
    ⟨679, true, ((mkRat (2452) 15625))⟩,
    ⟨389, true, ((mkRat (201871) 1000000))⟩,
    ⟨12, true, ((mkRat (348107) 1000000))⟩,
    ⟨16, true, ((mkRat (16839) 50000))⟩,
    ⟨24, true, ((mkRat (254689) 500000))⟩,
    ⟨27, true, ((mkRat (442921) 1000000))⟩,
    ⟨46, false, ((mkRat (34913) 50000))⟩,
    ⟨47, true, ((mkRat (490279) 1000000))⟩,
    ⟨357, false, ((mkRat (534079) 1000000))⟩,
    ⟨46, true, ((mkRat (493643) 1000000))⟩,
    ⟨67, true, ((mkRat (322877) 1000000))⟩,
    ⟨69, true, ((mkRat (69393) 200000))⟩,
    ⟨134, true, ((mkRat (7107) 15625))⟩,
    ⟨347, true, ((mkRat (201687) 500000))⟩,
    ⟨357, true, ((mkRat (97101) 250000))⟩,
    ⟨359, true, ((mkRat (164499) 500000))⟩,
    ⟨467, true, ((mkRat (21433) 62500))⟩,
    ⟨579, true, ((mkRat (157237) 1000000))⟩,
    ⟨13, true, ((mkRat (254689) 500000))⟩,
    ⟨356, true, ((mkRat (106341) 1000000))⟩,
    ⟨459, true, ((mkRat (109813) 1000000))⟩,
    ⟨367, true, ((mkRat (72851) 500000))⟩,
    ⟨35, false, ((mkRat (324003) 1000000))⟩,
    ⟨45, true, ((mkRat (211643) 1000000))⟩,
    ⟨36, false, ((mkRat (84207) 250000))⟩,
    ⟨67, false, ((mkRat (462761) 1000000))⟩,
    ⟨367, false, ((mkRat (142793) 500000))⟩,
    ⟨678, true, ((mkRat (101153) 1000000))⟩,
    ⟨57, false, ((mkRat (105113) 500000))⟩,
    ⟨235, true, ((mkRat (1673) 15625))⟩,
    ⟨15, true, ((mkRat (33007) 250000))⟩,
    ⟨25, true, ((mkRat (125927) 1000000))⟩,
    ⟨35, true, ((mkRat (3581) 20000))⟩,
    ⟨345, false, ((mkRat (557297) 1000000))⟩,
    ⟨457, false, ((mkRat (657579) 1000000))⟩,
    ⟨26, true, ((mkRat (186009) 1000000))⟩,
    ⟨36, true, ((mkRat (40047) 200000))⟩,
    ⟨67, false, ((mkRat (14339) 31250))⟩,
    ⟨49, true, ((mkRat (93611) 500000))⟩,
    ⟨346, false, ((mkRat (22319) 100000))⟩,
    ⟨467, false, ((mkRat (542193) 1000000))⟩,
    ⟨379, false, ((mkRat (500319) 1000000))⟩,
    ⟨16, true, ((mkRat (2111) 6250))⟩,
    ⟨27, true, ((mkRat (444789) 1000000))⟩,
    ⟨46, false, ((mkRat (694969) 1000000))⟩,
    ⟨359, true, ((mkRat (329421) 1000000))⟩,
    ⟨457, true, ((mkRat (7201) 20000))⟩,
    ⟨15, true, ((mkRat (16669) 125000))⟩,
    ⟨25, true, ((mkRat (127851) 1000000))⟩,
    ⟨35, true, ((mkRat (180449) 1000000))⟩,
    ⟨45, true, ((mkRat (106467) 500000))⟩,
    ⟨35, true, ((mkRat (45311) 250000))⟩,
    ⟨59, true, ((mkRat (62323) 500000))⟩,
    ⟨123, true, ((mkRat (166319) 1000000))⟩,
    ⟨36, true, ((mkRat (200601) 1000000))⟩,
    ⟨367, true, ((mkRat (29439) 200000))⟩,
    ⟨379, true, ((mkRat (217473) 1000000))⟩,
    ⟨569, true, ((mkRat (27093) 200000))⟩,
    ⟨567, true, ((mkRat (142577) 1000000))⟩,
    ⟨78, true, ((mkRat (165767) 1000000))⟩,
    ⟨135, true, ((mkRat (152693) 1000000))⟩,
    ⟨146, true, ((mkRat (137963) 500000))⟩,
    ⟨156, true, ((mkRat (57113) 500000))⟩,
    ⟨456, true, ((mkRat (195527) 1000000))⟩,
    ⟨245, true, ((mkRat (35511) 200000))⟩,
    ⟨257, true, ((mkRat (230003) 1000000))⟩,
    ⟨79, true, ((mkRat (197893) 1000000))⟩,
    ⟨679, true, ((mkRat (9901) 62500))⟩,
    ⟨389, true, ((mkRat (201919) 1000000))⟩,
    ⟨12, true, ((mkRat (354203) 1000000))⟩,
    ⟨16, true, ((mkRat (170289) 500000))⟩,
    ⟨24, true, ((mkRat (25917) 50000))⟩,
    ⟨27, true, ((mkRat (225427) 500000))⟩,
    ⟨46, false, ((mkRat (694603) 1000000))⟩,
    ⟨47, true, ((mkRat (490747) 1000000))⟩,
    ⟨357, false, ((mkRat (531163) 1000000))⟩,
    ⟨46, true, ((mkRat (501461) 1000000))⟩,
    ⟨47, false, ((mkRat (913919) 1000000))⟩,
    ⟨67, true, ((mkRat (328577) 1000000))⟩,
    ⟨69, true, ((mkRat (353111) 1000000))⟩,
    ⟨134, true, ((mkRat (230963) 500000))⟩,
    ⟨347, true, ((mkRat (403473) 1000000))⟩,
    ⟨357, true, ((mkRat (396113) 1000000))⟩,
    ⟨359, true, ((mkRat (167403) 500000))⟩,
    ⟨467, true, ((mkRat (10763) 31250))⟩,
    ⟨579, true, ((mkRat (160967) 1000000))⟩,
    ⟨13, true, ((mkRat (25917) 50000))⟩,
    ⟨356, true, ((mkRat (10681) 100000))⟩,
    ⟨459, true, ((mkRat (109901) 1000000))⟩,
    ⟨367, true, ((mkRat (29443) 200000))⟩,
    ⟨35, false, ((mkRat (158147) 500000))⟩,
    ⟨45, true, ((mkRat (213523) 1000000))⟩,
    ⟨36, false, ((mkRat (65923) 200000))⟩,
    ⟨67, false, ((mkRat (457591) 1000000))⟩,
    ⟨367, false, ((mkRat (276229) 1000000))⟩,
    ⟨678, true, ((mkRat (101183) 1000000))⟩,
    ⟨57, false, ((mkRat (20181) 100000))⟩,
    ⟨235, true, ((mkRat (107147) 1000000))⟩,
    ⟨15, true, ((mkRat (134291) 1000000))⟩,
    ⟨25, true, ((mkRat (64717) 500000))⟩,
    ⟨35, true, ((mkRat (181817) 1000000))⟩,
    ⟨345, false, ((mkRat (274941) 500000))⟩,
    ⟨457, false, ((mkRat (652627) 1000000))⟩,
    ⟨26, true, ((mkRat (37619) 200000))⟩,
    ⟨36, true, ((mkRat (40833) 200000))⟩,
    ⟨67, false, ((mkRat (90311) 200000))⟩,
    ⟨49, true, ((mkRat (37457) 200000))⟩,
    ⟨346, false, ((mkRat (105287) 500000))⟩,
    ⟨467, false, ((mkRat (107867) 200000))⟩,
    ⟨359, false, ((mkRat (117093) 250000))⟩,
    ⟨379, false, ((mkRat (497717) 1000000))⟩,
    ⟨16, true, ((mkRat (341517) 1000000))⟩,
    ⟨27, true, ((mkRat (452437) 1000000))⟩,
    ⟨46, false, ((mkRat (691039) 1000000))⟩,
    ⟨359, true, ((mkRat (13411) 40000))⟩,
    ⟨457, true, ((mkRat (90967) 250000))⟩,
    ⟨17, true, ((mkRat (161361) 500000))⟩,
    ⟨15, true, ((mkRat (136803) 1000000))⟩,
    ⟨25, true, ((mkRat (1649) 12500))⟩,
    ⟨35, true, ((mkRat (91617) 500000))⟩,
    ⟨45, true, ((mkRat (13421) 62500))⟩,
    ⟨35, true, ((mkRat (184981) 1000000))⟩,
    ⟨59, true, ((mkRat (62793) 500000))⟩,
    ⟨123, true, ((mkRat (172487) 1000000))⟩,
    ⟨36, true, ((mkRat (2047) 10000))⟩,
    ⟨367, true, ((mkRat (148889) 1000000))⟩,
    ⟨379, true, ((mkRat (54377) 250000))⟩,
    ⟨569, true, ((mkRat (14099) 100000))⟩,
    ⟨567, true, ((mkRat (74241) 500000))⟩,
    ⟨78, true, ((mkRat (166653) 1000000))⟩,
    ⟨135, true, ((mkRat (30771) 200000))⟩,
    ⟨146, true, ((mkRat (14119) 50000))⟩,
    ⟨156, true, ((mkRat (7269) 62500))⟩,
    ⟨456, true, ((mkRat (201651) 1000000))⟩,
    ⟨245, true, ((mkRat (36167) 200000))⟩,
    ⟨257, true, ((mkRat (58517) 250000))⟩,
    ⟨167, true, ((mkRat (348257) 1000000))⟩,
    ⟨679, true, ((mkRat (31969) 200000))⟩,
    ⟨389, true, ((mkRat (202527) 1000000))⟩,
    ⟨12, true, ((mkRat (361723) 1000000))⟩,
    ⟨16, true, ((mkRat (346107) 1000000))⟩,
    ⟨24, true, ((mkRat (527491) 1000000))⟩,
    ⟨27, true, ((mkRat (114747) 250000))⟩,
    ⟨46, false, ((mkRat (86313) 125000))⟩,
    ⟨47, true, ((mkRat (245423) 500000))⟩,
    ⟨357, false, ((mkRat (263713) 500000))⟩,
    ⟨69, false, ((mkRat (105841) 200000))⟩,
    ⟨46, true, ((mkRat (509387) 1000000))⟩,
    ⟨47, false, ((mkRat (450631) 500000))⟩,
    ⟨67, true, ((mkRat (167241) 500000))⟩,
    ⟨69, true, ((mkRat (44947) 125000))⟩,
    ⟨134, true, ((mkRat (23419) 50000))⟩,
    ⟨347, true, ((mkRat (100877) 250000))⟩,
    ⟨357, true, ((mkRat (404181) 1000000))⟩,
    ⟨359, true, ((mkRat (213) 625))⟩,
    ⟨467, true, ((mkRat (69169) 200000))⟩,
    ⟨679, true, ((mkRat (40363) 250000))⟩,
    ⟨79, true, ((mkRat (100429) 500000))⟩,
    ⟨379, true, ((mkRat (21913) 100000))⟩,
    ⟨579, true, ((mkRat (82547) 500000))⟩,
    ⟨13, true, ((mkRat (527491) 1000000))⟩,
    ⟨356, true, ((mkRat (13417) 125000))⟩,
    ⟨459, true, ((mkRat (110041) 1000000))⟩,
    ⟨367, true, ((mkRat (4653) 31250))⟩,
    ⟨35, false, ((mkRat (154113) 500000))⟩,
    ⟨45, true, ((mkRat (215823) 1000000))⟩,
    ⟨678, true, ((mkRat (101283) 1000000))⟩,
    ⟨57, false, ((mkRat (192759) 1000000))⟩,
    ⟨235, true, ((mkRat (107231) 1000000))⟩,
    ⟨15, true, ((mkRat (34437) 250000))⟩,
    ⟨25, true, ((mkRat (133269) 1000000))⟩,
    ⟨35, true, ((mkRat (185091) 1000000))⟩,
    ⟨345, false, ((mkRat (541417) 1000000))⟩,
    ⟨456, false, ((mkRat (334851) 1000000))⟩,
    ⟨457, false, ((mkRat (320551) 500000))⟩,
    ⟨26, true, ((mkRat (47601) 250000))⟩,
    ⟨256, true, ((mkRat (29113) 250000))⟩,
    ⟨36, true, ((mkRat (208787) 1000000))⟩,
    ⟨67, false, ((mkRat (443189) 1000000))⟩,
    ⟨367, true, ((mkRat (74711) 500000))⟩,
    ⟨49, true, ((mkRat (93649) 500000))⟩,
    ⟨346, false, ((mkRat (24587) 125000))⟩,
    ⟨467, false, ((mkRat (267097) 500000))⟩,
    ⟨359, false, ((mkRat (460477) 1000000))⟩,
    ⟨16, true, ((mkRat (86763) 250000))⟩,
    ⟨27, true, ((mkRat (460337) 1000000))⟩,
    ⟨46, false, ((mkRat (686417) 1000000))⟩,
    ⟨36, false, ((mkRat (321503) 1000000))⟩,
    ⟨347, true, ((mkRat (40513) 100000))⟩,
    ⟨357, true, ((mkRat (10131) 25000))⟩,
    ⟨359, true, ((mkRat (170663) 500000))⟩,
    ⟨457, true, ((mkRat (73627) 200000))⟩,
    ⟨467, true, ((mkRat (86863) 250000))⟩,
    ⟨17, true, ((mkRat (8183) 25000))⟩,
    ⟨15, true, ((mkRat (17689) 125000))⟩,
    ⟨25, true, ((mkRat (136553) 1000000))⟩,
    ⟨35, true, ((mkRat (93303) 500000))⟩,
    ⟨45, true, ((mkRat (216813) 1000000))⟩,
    ⟨35, true, ((mkRat (189443) 1000000))⟩,
    ⟨59, true, ((mkRat (6369) 50000))⟩,
    ⟨123, true, ((mkRat (179487) 1000000))⟩,
    ⟨36, true, ((mkRat (104767) 500000))⟩,
    ⟨569, true, ((mkRat (29469) 200000))⟩,
    ⟨367, true, ((mkRat (7569) 50000))⟩,
    ⟨567, true, ((mkRat (77729) 500000))⟩,
    ⟨367, true, ((mkRat (154551) 1000000))⟩,
    ⟨135, true, ((mkRat (155419) 1000000))⟩,
    ⟨146, true, ((mkRat (288989) 1000000))⟩,
    ⟨156, true, ((mkRat (23781) 200000))⟩,
    ⟨456, true, ((mkRat (208959) 1000000))⟩,
    ⟨245, true, ((mkRat (92197) 500000))⟩,
    ⟨257, true, ((mkRat (121123) 500000))⟩,
    ⟨157, true, ((mkRat (139361) 500000))⟩,
    ⟨167, true, ((mkRat (71709) 200000))⟩,
    ⟨679, true, ((mkRat (80981) 500000))⟩,
    ⟨12, true, ((mkRat (74213) 200000))⟩,
    ⟨24, true, ((mkRat (3361) 6250))⟩,
    ⟨27, true, ((mkRat (471799) 1000000))⟩,
    ⟨46, false, ((mkRat (68567) 100000))⟩,
    ⟨47, true, ((mkRat (492503) 1000000))⟩,
    ⟨357, false, ((mkRat (130741) 250000))⟩,
    ⟨67, false, ((mkRat (220661) 500000))⟩,
    ⟨37, true, ((mkRat (698567) 1000000))⟩,
    ⟨69, false, ((mkRat (524371) 1000000))⟩,
    ⟨45, false, ((mkRat (383711) 1000000))⟩,
    ⟨47, false, ((mkRat (442691) 500000))⟩,
    ⟨67, true, ((mkRat (170729) 500000))⟩,
    ⟨134, true, ((mkRat (474989) 1000000))⟩,
    ⟨357, true, ((mkRat (83469) 200000))⟩,
    ⟨359, true, ((mkRat (347681) 1000000))⟩,
    ⟨467, true, ((mkRat (173981) 500000))⟩,
    ⟨679, true, ((mkRat (5201) 31250))⟩,
    ⟨379, true, ((mkRat (229487) 1000000))⟩,
    ⟨579, true, ((mkRat (21243) 125000))⟩,
    ⟨13, true, ((mkRat (3361) 6250))⟩,
    ⟨356, true, ((mkRat (107957) 1000000))⟩,
    ⟨459, true, ((mkRat (110217) 1000000))⟩,
    ⟨45, true, ((mkRat (54733) 250000))⟩,
    ⟨367, false, ((mkRat (50883) 200000))⟩,
    ⟨57, false, ((mkRat (180171) 1000000))⟩,
    ⟨235, true, ((mkRat (107331) 1000000))⟩,
    ⟨25, true, ((mkRat (69773) 500000))⟩,
    ⟨35, true, ((mkRat (47841) 250000))⟩,
    ⟨345, false, ((mkRat (527791) 1000000))⟩,
    ⟨357, false, ((mkRat (129893) 250000))⟩,
    ⟨456, false, ((mkRat (323361) 1000000))⟩,
    ⟨457, false, ((mkRat (781) 1250))⟩,
    ⟨26, true, ((mkRat (194467) 1000000))⟩,
    ⟨36, true, ((mkRat (216333) 1000000))⟩,
    ⟨46, false, ((mkRat (679557) 1000000))⟩,
    ⟨67, false, ((mkRat (107439) 250000))⟩,
    ⟨367, true, ((mkRat (78203) 500000))⟩,
    ⟨467, false, ((mkRat (525539) 1000000))⟩,
    ⟨359, false, ((mkRat (447781) 1000000))⟩,
    ⟨69, false, ((mkRat (515097) 1000000))⟩,
    ⟨27, true, ((mkRat (59349) 125000))⟩,
    ⟨46, false, ((mkRat (678871) 1000000))⟩,
    ⟨37, true, ((mkRat (714197) 1000000))⟩,
    ⟨36, false, ((mkRat (307543) 1000000))⟩,
    ⟨567, false, ((mkRat (60939) 250000))⟩,
    ⟨347, true, ((mkRat (415487) 1000000))⟩,
    ⟨457, true, ((mkRat (373161) 1000000))⟩,
    ⟨467, true, ((mkRat (22027) 62500))⟩,
    ⟨17, true, ((mkRat (335223) 1000000))⟩,
    ⟨25, true, ((mkRat (36207) 250000))⟩,
    ⟨35, true, ((mkRat (25171) 125000))⟩,
    ⟨123, true, ((mkRat (190739) 1000000))⟩,
    ⟨36, true, ((mkRat (43619) 200000))⟩,
    ⟨15, true, ((mkRat (75853) 500000))⟩,
    ⟨367, true, ((mkRat (159999) 1000000))⟩,
    ⟨567, true, ((mkRat (33649) 200000))⟩,
    ⟨367, true, ((mkRat (3321) 20000))⟩,
    ⟨135, true, ((mkRat (20063) 125000))⟩,
    ⟨456, true, ((mkRat (222109) 1000000))⟩,
    ⟨46, false, ((mkRat (677109) 1000000))⟩,
    ⟨67, false, ((mkRat (210631) 500000))⟩,
    ⟨37, true, ((mkRat (725603) 1000000))⟩,
    ⟨45, false, ((mkRat (181) 500))⟩,
    ⟨67, true, ((mkRat (70849) 200000))⟩,
    ⟨357, true, ((mkRat (110563) 250000))⟩,
    ⟨679, true, ((mkRat (43969) 250000))⟩,
    ⟨379, true, ((mkRat (7771) 31250))⟩,
    ⟨356, true, ((mkRat (1704) 15625))⟩,
    ⟨346, false, ((mkRat (34691) 200000))⟩,
    ⟨367, false, ((mkRat (233067) 1000000))⟩,
    ⟨35, true, ((mkRat (41667) 200000))⟩,
    ⟨345, false, ((mkRat (9969) 20000))⟩,
    ⟨357, false, ((mkRat (7832) 15625))⟩,
    ⟨36, true, ((mkRat (117101) 500000))⟩,
    ⟨46, false, ((mkRat (655159) 1000000))⟩,
    ⟨367, true, ((mkRat (173419) 1000000))⟩,
    ⟨456, false, ((mkRat (148197) 500000))⟩,
    ⟨37, true, ((mkRat (380933) 500000))⟩,
    ⟨36, false, ((mkRat (277743) 1000000))⟩,
    ⟨67, false, ((mkRat (198893) 500000))⟩,
    ⟨567, false, ((mkRat (105893) 500000))⟩,
    ⟨347, true, ((mkRat (27167) 62500))⟩,
    ⟨467, true, ((mkRat (90469) 250000))⟩,
    ⟨35, true, ((mkRat (116437) 500000))⟩,
    ⟨36, true, ((mkRat (11939) 50000))⟩,
    ⟨367, true, ((mkRat (176729) 1000000))⟩,
    ⟨36, true, ((mkRat (30983) 125000))⟩,
    ⟨367, true, ((mkRat (23399) 125000))⟩,
    ⟨36, true, ((mkRat (264613) 1000000))⟩,
    ⟨567, true, ((mkRat (100887) 500000))⟩,
    ⟨367, true, ((mkRat (9823) 50000))⟩,
    ⟨36, false, ((mkRat (127351) 500000))⟩]
theorem bittt_node_rmmppppmpppEndRecords_eq : bittt_node_rmmppppmpppEndRecords = bittt_node_rmmppppmpppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmpppEndArea0_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea1_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea2_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea3_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea4_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea5_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea6_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea7_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea8_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea9_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea10_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea11_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea12_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea13_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea14_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea15_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea16_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea17_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea18_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea19_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea20_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea21_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea22_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea23_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea24_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea25_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea26_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea27_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea28_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea29_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea30_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea31_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea32_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea33_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (396,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea34_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (408,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea35_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (420,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea36_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (432,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea37_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (444,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea38_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (456,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea39_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (468,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea40_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (480,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea41_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (492,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea42_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (504,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea43_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (516,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea44_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (528,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea45_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (540,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea46_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (552,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea47_checked :
    bittt_node_rmmppppmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 bittt_node_rmmppppmpppEndRecords (564,6) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpppEndArea_checked :
    bittt_node_rmmppppmpppEnd.area.check .bittt bittt_node_rmmppppmpppEndInput bittt_node_rmmppppmpppEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmpppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 6)] bittt_node_rmmppppmpppEndRecords_eq (by decide +kernel) bittt_node_rmmppppmpppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmpppEndArea0_checked, bittt_node_rmmppppmpppEndArea1_checked, bittt_node_rmmppppmpppEndArea2_checked, bittt_node_rmmppppmpppEndArea3_checked, bittt_node_rmmppppmpppEndArea4_checked, bittt_node_rmmppppmpppEndArea5_checked, bittt_node_rmmppppmpppEndArea6_checked, bittt_node_rmmppppmpppEndArea7_checked, bittt_node_rmmppppmpppEndArea8_checked, bittt_node_rmmppppmpppEndArea9_checked, bittt_node_rmmppppmpppEndArea10_checked, bittt_node_rmmppppmpppEndArea11_checked, bittt_node_rmmppppmpppEndArea12_checked, bittt_node_rmmppppmpppEndArea13_checked, bittt_node_rmmppppmpppEndArea14_checked, bittt_node_rmmppppmpppEndArea15_checked, bittt_node_rmmppppmpppEndArea16_checked, bittt_node_rmmppppmpppEndArea17_checked, bittt_node_rmmppppmpppEndArea18_checked, bittt_node_rmmppppmpppEndArea19_checked, bittt_node_rmmppppmpppEndArea20_checked, bittt_node_rmmppppmpppEndArea21_checked, bittt_node_rmmppppmpppEndArea22_checked, bittt_node_rmmppppmpppEndArea23_checked, bittt_node_rmmppppmpppEndArea24_checked, bittt_node_rmmppppmpppEndArea25_checked, bittt_node_rmmppppmpppEndArea26_checked, bittt_node_rmmppppmpppEndArea27_checked, bittt_node_rmmppppmpppEndArea28_checked, bittt_node_rmmppppmpppEndArea29_checked, bittt_node_rmmppppmpppEndArea30_checked, bittt_node_rmmppppmpppEndArea31_checked, bittt_node_rmmppppmpppEndArea32_checked, bittt_node_rmmppppmpppEndArea33_checked, bittt_node_rmmppppmpppEndArea34_checked, bittt_node_rmmppppmpppEndArea35_checked, bittt_node_rmmppppmpppEndArea36_checked, bittt_node_rmmppppmpppEndArea37_checked, bittt_node_rmmppppmpppEndArea38_checked, bittt_node_rmmppppmpppEndArea39_checked, bittt_node_rmmppppmpppEndArea40_checked, bittt_node_rmmppppmpppEndArea41_checked, bittt_node_rmmppppmpppEndArea42_checked, bittt_node_rmmppppmpppEndArea43_checked, bittt_node_rmmppppmpppEndArea44_checked, bittt_node_rmmppppmpppEndArea45_checked, bittt_node_rmmppppmpppEndArea46_checked, bittt_node_rmmppppmpppEndArea47_checked]

theorem bittt_node_rmmppppmpppEnd_checked : bittt_node_rmmppppmpppEnd.check .bittt bittt_node_rmmppppmpppEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmppppmpppEndSigns_checked bittt_node_rmmppppmpppEndArea_checked
  rw [← bittt_node_rmmppppmpppEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmppp : Branch :=
  .refine bittt_node_rmmppppmpppStage0 (.area bittt_node_rmmppppmpppEnd)

theorem bittt_node_rmmppppmppp_checked : bittt_node_rmmppppmppp.check .bittt [((mkRat (432507) 1000000), (mkRat (907669) 1000000)), ((mkRat (432507) 1000000), (mkRat (907669) 1000000)), ((mkRat (51197) 500000), (mkRat (34883) 125000)), ((mkRat (51197) 500000), (mkRat (49521) 125000)), ((mkRat (121969) 500000), (mkRat (297039) 500000)), ((mkRat (91091) 500000), (mkRat (561939) 1000000)), ((mkRat (502371) 1000000), (mkRat (417227) 500000)), ((mkRat (242787) 1000000), (mkRat (558301) 1000000)), ((mkRat (668463) 1000000), 1), ((mkRat (190607) 250000), (mkRat (220119) 250000)), ((mkRat (532337) 1000000), (mkRat (880479) 1000000)), ((mkRat (878397) 1000000), 1), ((mkRat (336151) 1000000), (mkRat (693929) 1000000)), ((mkRat (728419) 1000000), (mkRat (86961) 100000))] (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  change bittt_node_rmmppppmpppStage0.check .bittt bittt_node_rmmppppmpppStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) && (bittt_node_rmmppppmpppEnd.check .bittt bittt_node_rmmppppmpppEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true
  rw [bittt_node_rmmppppmpppStage0_checked, bittt_node_rmmppppmpppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
