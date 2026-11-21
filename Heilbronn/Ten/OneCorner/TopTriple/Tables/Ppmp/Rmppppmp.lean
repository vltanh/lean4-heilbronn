module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppppmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppppmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-77138331737) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-200332999883) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-1405240843) 12500000000)),
    .box (0, 4, 9) false ((mkRat (-2397905281) 12500000000)),
    .box (0, 7, 9) true ((mkRat (-1064099759) 62500000000)),
    .box (1, 2, 9) true ((mkRat (-77653536031) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (5093412129) 100000000000)),
    .box (1, 6, 8) true ((mkRat (16501693663) 200000000000)),
    .box (2, 7, 9) true ((mkRat (-286849329) 62500000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .capacity ⟨(1, 7, 8), [6], 9, ((1, 8, 9), true)⟩ true ((mkRat (135716192791) 200000000000)),
    .plucker ⟨1, 0, 6, 8, 9⟩ ((1, 6, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (83313) 200000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (20596556547) 200000000000))),
    (.floor (0, 1, 7) false, ((mkRat (2149225461) 6250000000))),
    (.floor (0, 1, 9) false, ((mkRat (32112079407) 200000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (207639) 500000))),
    (.floor (0, 3, 4) true, ((mkRat (95006783799) 100000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (518479897677) 1000000000000))),
    (.floor (0, 4, 6) false, ((mkRat (1405240843) 12500000000))),
    (.floor (0, 4, 7) false, ((mkRat (8633803343) 12500000000))),
    (.floor (0, 4, 9) false, ((mkRat (2397905281) 12500000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (3038575849) 20000000000))),
    (.floor (1, 2, 7) true, ((mkRat (114267924101) 500000000000))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (2629611641) 12500000000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (19330306091) 100000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (96103011121) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (429221) 500000))),
    (.cap (0, 2, 8) true .box, ((mkRat (429221) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (49419208243) 50000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (1609569287) 3125000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47219253577) 50000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (82641281069) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (12098449729) 12500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (368745498709) 500000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (18818018207) 25000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (14843581723) 25000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (2608733631) 4000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (33357854213) 40000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (12190922517) 20000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (443663958713) 1000000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (135716192791) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (163421548703) 250000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (705357) 1000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (62897389047) 100000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (12352917141) 25000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [39, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (47229) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [55, 39, 25], ⟨areaIndex (1, 4, 9), false, ((mkRat (4026) 15625))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [60, 38, 39], ⟨areaIndex (7, 8, 9), false, ((mkRat (308117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [7, 13, 8, 10, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (10209) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [7, 14, 64, 61, 46], ⟨areaIndex (0, 4, 6), true, ((mkRat (33601) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [19, 1, 22, 0, 52], ⟨areaIndex (0, 1, 8), true, ((mkRat (54497) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 7, 30, 5, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (148397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [27, 9, 33, 5, 45], ⟨areaIndex (2, 3, 8), true, ((mkRat (110409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [31, 67, 33, 7, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (687) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [31, 1, 22, 7, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (197301) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [31, 1, 22, 7, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (446217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [26, 65, 28, 7, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (135863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [69, 71, 37, 7, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (337211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [69, 12, 38, 7, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (118521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 6, 7, 8⟩), [69, 35, 72, 37, 59], ⟨areaIndex (4, 6, 7), true, ((mkRat (121213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 9⟩), [34, 3, 24, 67, 50], ⟨areaIndex (1, 3, 7), true, ((mkRat (9749) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 6⟩), [75, 3, 23, 11, 54], ⟨areaIndex (0, 6, 7), true, ((mkRat (43441) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [33, 71, 37, 9, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (73991) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [29, 25, 39, 18, 62], ⟨areaIndex (2, 8, 9), true, ((mkRat (134267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [74, 25, 39, 20, 62], ⟨areaIndex (3, 8, 9), true, ((mkRat (143479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [38, 25, 39, 24, 63], ⟨areaIndex (1, 4, 9), true, ((mkRat (56141) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [38, 25, 39, 24, 62], ⟨areaIndex (7, 8, 9), true, ((mkRat (134267) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 6 7), [21, 67, 75, 0, 23, 7, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (3913) 15625))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [32, 1, 23, 7, 76, 65, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (56881) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [72, 78, 35, 67, 73, 77, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (72431) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [35, 0, 14, 70, 71, 84, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (122119) 500000))⟩⟩,
    ⟨.relation (.six 1 4 0 3 6 8), [83, 22, 85, 1, 14, 70, 46], ⟨areaIndex (1, 4, 6), true, ((mkRat (127109) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 23, 69, 2, 67, 87, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (31349) 250000))⟩⟩,
    ⟨.relation (.six 1 7 0 2 4 6), [6, 23, 28, 3, 86, 17, 54], ⟨areaIndex (0, 2, 6), true, ((mkRat (207397) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 6), [7, 23, 72, 3, 86, 76, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (32583) 125000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 24, 69, 4, 67, 81, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (2511) 8000))⟩⟩,
    ⟨.relation (.six 1 9 0 4 6 8), [86, 25, 35, 4, 14, 81, 49], ⟨areaIndex (1, 6, 9), true, ((mkRat (105699) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 1 3 6 9), [88, 29, 92, 26, 91, 28, 51], ⟨areaIndex (3, 6, 9), true, ((mkRat (53127) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [2, 69, 23, 7, 3, 72, 52], ⟨areaIndex (0, 6, 7), true, ((mkRat (22881) 100000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 9), [23, 74, 24, 72, 92, 69, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (9729) 100000))⟩⟩,
    ⟨.relation (.six 3 8 0 2 4 6), [28, 9, 86, 68, 89, 73, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (169051) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 35, 70, 14, 1, 96, 44], ⟨areaIndex (1, 6, 8), true, ((mkRat (170623) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 6), [72, 78, 86, 33, 90, 37, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (34311) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 39, 7, 25, 1, 80, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (107669) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 82, 69, 99, 67, 39, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (1413) 8000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [28, 89, 86], ⟨areaIndex (0, 2, 4), true, ((mkRat (108927) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [73, 7, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (549787) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [74, 7, 47], ⟨areaIndex (0, 4, 9), true, ((mkRat (3784) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [39, 103, 99], ⟨areaIndex (0, 4, 8), true, ((mkRat (275257) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [39, 49, 99], ⟨areaIndex (0, 4, 9), false, ((mkRat (429153) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [94, 14, 98], ⟨areaIndex (0, 7, 8), true, ((mkRat (229527) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [93, 88, 92], ⟨areaIndex (1, 3, 9), true, ((mkRat (337349) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [39, 81, 25], ⟨areaIndex (1, 4, 8), true, ((mkRat (149141) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [23, 97, 98], ⟨areaIndex (1, 7, 8), true, ((mkRat (400867) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [23, 92, 95], ⟨areaIndex (1, 7, 9), true, ((mkRat (295989) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [58, 79, 39], ⟨areaIndex (2, 4, 9), false, ((mkRat (47809) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [74, 100, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (194073) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [38, 39, 82], ⟨areaIndex (4, 7, 8), true, ((mkRat (320267) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 3, 7, 9, 4) true)) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 9), areaIndex (0, 3, 9), (mkRat (1023) 1000)⟩, [7, 105], ⟨areaIndex (0, 3, 9), true, ((mkRat (55151) 100000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [26, 111], ⟨areaIndex (2, 3, 9), true, ((mkRat (56027) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [42, 28, 86, 89, 7, 26], ⟨areaIndex (3, 4, 6), true, ((mkRat (162779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [42, 28, 86, 89, 67, 27, 69], ⟨areaIndex (3, 6, 7), true, ((mkRat (3429) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [42, 28, 86, 89, 102, 68, 112], ⟨areaIndex (3, 6, 8), true, ((mkRat (225109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [42, 28, 86, 89, 114, 115, 74], ⟨areaIndex (3, 6, 9), true, ((mkRat (6449) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [44, 116, 86, 90, 11, 69], ⟨areaIndex (4, 6, 7), true, ((mkRat (73853) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [46, 118, 14, 90, 7, 104], ⟨areaIndex (0, 4, 6), true, ((mkRat (245509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [46, 118, 14, 90, 1, 70, 108], ⟨areaIndex (1, 4, 6), true, ((mkRat (179361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [46, 118, 14, 90, 4, 107, 25], ⟨areaIndex (1, 6, 9), true, ((mkRat (66583) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 4, false⟩, [49, 39, 99, 103, 101, 58], ⟨areaIndex (2, 4, 9), false, ((mkRat (170887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [49, 39, 99, 103, 67, 69, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (112949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [49, 39, 99, 103, 102, 112], ⟨areaIndex (3, 8, 9), true, ((mkRat (182663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [49, 39, 99, 103, 106, 113], ⟨areaIndex (7, 8, 9), true, ((mkRat (75701) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [52, 116, 122, 88, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (132443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 7, 8, false⟩, [52, 116, 122, 88, 109, 33, 113], ⟨areaIndex (6, 7, 8), true, ((mkRat (213537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 7, 9, false⟩, [52, 116, 122, 88, 110, 125, 38], ⟨areaIndex (6, 7, 9), true, ((mkRat (2983) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [54, 120, 23, 122, 0, 7, 67], ⟨areaIndex (0, 3, 6), true, ((mkRat (83923) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 3, false⟩, [54, 120, 23, 122, 16, 26, 27], ⟨areaIndex (2, 3, 6), true, ((mkRat (62593) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [55, 39, 25, 81, 1, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (204407) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 6, false⟩, [55, 39, 25, 81, 128, 121, 14], ⟨areaIndex (0, 6, 9), true, ((mkRat (33309) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 6, 8, false⟩, [55, 39, 25, 81, 97, 35], ⟨areaIndex (6, 8, 9), true, ((mkRat (94249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 8), 6, 3, 4, true⟩, [56, 129, 97, 23, 52, 69, 112], ⟨areaIndex (3, 4, 6), false, ((mkRat (9721) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [59, 39, 126, 74, 0, 1, 66], ⟨areaIndex (0, 1, 9), true, ((mkRat (82197) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [59, 39, 126, 74, 7, 104], ⟨areaIndex (0, 4, 9), true, ((mkRat (244213) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [28, 89, 121], ⟨areaIndex (0, 2, 4), true, ((mkRat (272953) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [118, 131, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (653801) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [119, 131, 134], ⟨areaIndex (0, 3, 9), true, ((mkRat (630153) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [39, 138, 99], ⟨areaIndex (0, 4, 8), true, ((mkRat (552551) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [94, 14, 129], ⟨areaIndex (0, 7, 8), true, ((mkRat (535347) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [94, 134, 130], ⟨areaIndex (0, 7, 9), true, ((mkRat (127799) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [116, 88, 122], ⟨areaIndex (1, 3, 4), true, ((mkRat (29221) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [119, 88, 123], ⟨areaIndex (1, 3, 9), true, ((mkRat (419787) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 6), [23, 97, 129], ⟨areaIndex (1, 7, 8), true, ((mkRat (11929) 25000))⟩⟩,
    ⟨.relation (.fan (1, 7, 9) 6), [23, 123, 130], ⟨areaIndex (1, 7, 9), true, ((mkRat (93829) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [74, 126, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (49273) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [39, 36, 135], ⟨areaIndex (4, 6, 8), true, ((mkRat (280249) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [38, 39, 127], ⟨areaIndex (4, 7, 8), true, ((mkRat (168701) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [139, 0, 41, 40, 44], ⟨areaIndex (0, 1, 2), true, ((mkRat (192487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [140, 1, 142, 0, 44], ⟨areaIndex (0, 1, 8), true, ((mkRat (73599) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 8⟩), [131, 153, 0, 14, 46], ⟨areaIndex (0, 1, 6), true, ((mkRat (36417) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [7, 14, 131, 142, 46], ⟨areaIndex (0, 4, 6), true, ((mkRat (289969) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 8, 9⟩), [141, 14, 131, 99, 46], ⟨areaIndex (0, 6, 9), true, ((mkRat (138599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 9⟩), [125, 0, 146, 67, 47], ⟨areaIndex (1, 3, 7), true, ((mkRat (132313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 7, 69, 5, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (77357) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [27, 140, 33, 5, 45], ⟨areaIndex (2, 3, 8), true, ((mkRat (67421) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [149, 158, 33, 7, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (19767) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [26, 155, 28, 7, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (34797) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [160, 142, 151, 7, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (13171) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [160, 138, 38, 7, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (131189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [163, 142, 39, 7, 59], ⟨areaIndex (0, 4, 9), true, ((mkRat (10229) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 6, 9⟩), [39, 97, 150, 25, 55], ⟨areaIndex (6, 8, 9), true, ((mkRat (9451) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [151, 25, 39, 147, 55], ⟨areaIndex (7, 8, 9), true, ((mkRat (85373) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [163, 99, 39, 141, 133], ⟨areaIndex (3, 8, 9), true, ((mkRat (106227) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [38, 25, 39, 148, 63], ⟨areaIndex (1, 4, 9), true, ((mkRat (141353) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [117, 1, 23, 7, 157, 155, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (4421) 31250))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [145, 14, 161, 153, 169, 142, 46], ⟨areaIndex (1, 4, 6), true, ((mkRat (45763) 250000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [26, 14, 28, 140, 132, 142, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (87099) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [136, 43, 26, 14, 28, 140, 142], ⟨areaIndex (2, 3, 6), false, ((mkRat (337833) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [171, 143, 117, 142, 160, 14, 46], ⟨areaIndex (4, 6, 7), true, ((mkRat (178521) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [139, 169, 28, 0, 155, 16, 52], ⟨areaIndex (0, 2, 6), true, ((mkRat (245369) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 23, 160, 154, 158, 170, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (144349) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [162, 174, 142, 132, 140, 28, 44], ⟨areaIndex (2, 6, 8), true, ((mkRat (118067) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [151, 131, 143, 171, 142, 117, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (17251) 62500))⟩⟩,
    ⟨.relation (.six 4 6 0 2 3 7), [5, 173, 27, 155, 158, 28, 136], ⟨areaIndex (0, 2, 7), true, ((mkRat (46579) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 173, 7, 23, 1, 117, 52], ⟨areaIndex (0, 6, 7), true, ((mkRat (5303) 20000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 150, 145, 14, 1, 177, 44], ⟨areaIndex (1, 6, 8), true, ((mkRat (47019) 250000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 6), [171, 143, 155, 33, 131, 151, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (23623) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 6), [171, 144, 155, 125, 131, 38, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (77409) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 39, 7, 25, 1, 167, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (112587) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 166, 160, 183, 158, 39, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (10963) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [28, 174, 155], ⟨areaIndex (0, 2, 4), true, ((mkRat (314169) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [163, 7, 133], ⟨areaIndex (0, 3, 9), true, ((mkRat (336221) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [177, 131, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (176177) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [39, 164, 183], ⟨areaIndex (0, 4, 8), true, ((mkRat (573899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [179, 14, 181], ⟨areaIndex (0, 7, 8), true, ((mkRat (29719) 50000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [179, 156, 182], ⟨areaIndex (0, 7, 9), true, ((mkRat (558567) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [50, 183, 63], ⟨areaIndex (0, 7, 8), false, ((mkRat (52229) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [171, 175, 170], ⟨areaIndex (1, 3, 4), true, ((mkRat (501599) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [119, 175, 123], ⟨areaIndex (1, 3, 9), true, ((mkRat (21937) 50000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [173, 170, 23], ⟨areaIndex (1, 4, 7), true, ((mkRat (454573) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [39, 168, 25], ⟨areaIndex (1, 4, 8), true, ((mkRat (327353) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [56, 23, 180], ⟨areaIndex (6, 7, 8), false, ((mkRat (79501) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [172, 28, 136], ⟨areaIndex (2, 3, 4), false, ((mkRat (111181) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [163, 184, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (443449) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [39, 36, 165], ⟨areaIndex (4, 6, 8), true, ((mkRat (28051) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [38, 39, 166], ⟨areaIndex (4, 7, 8), true, ((mkRat (178373) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [26, 124], ⟨areaIndex (2, 3, 9), true, ((mkRat (70043) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (6, 2, 3, 7, 8) true)) ⟨areaIndex (2, 6, 8), areaIndex (6, 7, 8), areaIndex (2, 6, 7), (mkRat (1023) 1000)⟩, [176, 196], ⟨areaIndex (2, 6, 7), true, ((mkRat (144379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [42, 28, 155, 174, 158, 27, 160], ⟨areaIndex (3, 6, 7), true, ((mkRat (118303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [42, 28, 155, 174, 187, 159, 198], ⟨areaIndex (3, 6, 8), true, ((mkRat (71197) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [42, 28, 155, 174, 186, 201, 163], ⟨areaIndex (3, 6, 9), true, ((mkRat (192831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [44, 171, 155, 131, 189, 33, 200], ⟨areaIndex (6, 7, 8), true, ((mkRat (270943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [44, 171, 155, 131, 190, 125, 38], ⟨areaIndex (6, 7, 9), true, ((mkRat (90453) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [46, 204, 14, 131, 7, 188], ⟨areaIndex (0, 4, 6), true, ((mkRat (148779) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [46, 204, 14, 131, 1, 192, 195], ⟨areaIndex (1, 4, 6), true, ((mkRat (10827) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [46, 204, 14, 131, 137, 193, 25], ⟨areaIndex (1, 6, 9), true, ((mkRat (4643) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [49, 39, 183, 164, 158, 160, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (120669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [49, 39, 183, 164, 187, 198], ⟨areaIndex (3, 8, 9), true, ((mkRat (224261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [49, 39, 183, 164, 189, 200], ⟨areaIndex (7, 8, 9), true, ((mkRat (45969) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [52, 171, 209, 175, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (158893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 2, false⟩, [54, 173, 23, 209, 152, 185, 178], ⟨areaIndex (0, 2, 6), true, ((mkRat (255563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [54, 173, 23, 209, 0, 7, 158], ⟨areaIndex (0, 3, 6), true, ((mkRat (22047) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 3, false⟩, [54, 173, 23, 209, 16, 26, 27], ⟨areaIndex (2, 3, 6), true, ((mkRat (64083) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 4, true⟩, [54, 173, 23, 209, 52, 160], ⟨areaIndex (3, 4, 6), false, ((mkRat (132407) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 6, false⟩, [55, 39, 25, 168, 214, 208, 14], ⟨areaIndex (0, 6, 9), true, ((mkRat (149691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 3, false⟩, [55, 39, 25, 168, 16, 26, 159], ⟨areaIndex (2, 3, 9), true, ((mkRat (30851) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 6, 8, false⟩, [55, 39, 25, 168, 180, 199], ⟨areaIndex (6, 8, 9), true, ((mkRat (6139) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [59, 39, 212, 163, 0, 1, 153], ⟨areaIndex (0, 1, 9), true, ((mkRat (2857) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [59, 39, 212, 163, 7, 188], ⟨areaIndex (0, 4, 9), true, ((mkRat (130089) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 4, true⟩, [60, 213, 39, 38, 194, 195], ⟨areaIndex (1, 4, 9), true, ((mkRat (147169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 6, true⟩, [60, 213, 39, 38, 28, 202, 176], ⟨areaIndex (2, 6, 9), true, ((mkRat (12961) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [28, 215, 208], ⟨areaIndex (0, 2, 4), true, ((mkRat (646121) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [225, 215, 219], ⟨areaIndex (0, 2, 9), true, ((mkRat (33429) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [204, 216, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (36527) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [205, 216, 219], ⟨areaIndex (0, 3, 9), true, ((mkRat (347637) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [39, 223, 183], ⟨areaIndex (0, 4, 8), true, ((mkRat (36147) 62500))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [179, 14, 206], ⟨areaIndex (0, 7, 8), true, ((mkRat (629093) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [171, 175, 209], ⟨areaIndex (1, 3, 4), true, ((mkRat (535087) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [39, 224, 25], ⟨areaIndex (1, 4, 8), true, ((mkRat (333169) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 6), [23, 180, 206], ⟨areaIndex (1, 7, 8), true, ((mkRat (552019) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 9) 6), [23, 210, 207], ⟨areaIndex (1, 7, 9), true, ((mkRat (211241) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [163, 212, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (8969) 20000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [39, 36, 221], ⟨areaIndex (4, 6, 8), true, ((mkRat (4441) 15625))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [38, 39, 213], ⟨areaIndex (4, 7, 8), true, ((mkRat (92469) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [228, 1, 230, 0, 44], ⟨areaIndex (0, 1, 8), true, ((mkRat (312491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [7, 14, 216, 230, 46], ⟨areaIndex (0, 4, 6), true, ((mkRat (77397) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 8, 9⟩), [229, 14, 216, 183, 46], ⟨areaIndex (0, 6, 9), true, ((mkRat (2384) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 7, 160, 5, 197], ⟨areaIndex (0, 3, 7), true, ((mkRat (46349) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [236, 242, 33, 7, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (45399) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [243, 230, 238, 7, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (235791) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [243, 223, 38, 7, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (17513) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [245, 230, 39, 7, 59], ⟨areaIndex (0, 4, 9), true, ((mkRat (33663) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [33, 3, 234, 242, 191], ⟨areaIndex (1, 3, 7), true, ((mkRat (160737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [244, 183, 39, 228, 49], ⟨areaIndex (3, 8, 9), true, ((mkRat (59027) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [238, 25, 39, 234, 55], ⟨areaIndex (7, 8, 9), true, ((mkRat (38649) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [38, 25, 39, 235, 63], ⟨areaIndex (1, 4, 9), true, ((mkRat (155589) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [203, 1, 23, 7, 247, 240, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (15407) 100000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [26, 14, 28, 228, 217, 230, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (94141) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [218, 43, 26, 14, 28, 228, 230], ⟨areaIndex (2, 3, 6), false, ((mkRat (241761) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [252, 231, 203, 230, 243, 14, 46], ⟨areaIndex (4, 6, 7), true, ((mkRat (43151) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [16, 241, 217, 222, 251, 227, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (156123) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [226, 251, 28, 0, 240, 16, 52], ⟨areaIndex (0, 2, 6), true, ((mkRat (142079) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 23, 243, 214, 242, 209, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (81289) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 4 7 8), [238, 257, 234, 252, 233, 203, 54], ⟨areaIndex (3, 6, 8), true, ((mkRat (83457) 250000))⟩⟩,
    ⟨.relation (.six 4 6 0 2 3 7), [5, 254, 27, 240, 242, 28, 218], ⟨areaIndex (0, 2, 7), true, ((mkRat (62401) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 254, 7, 23, 1, 203, 52], ⟨areaIndex (0, 6, 7), true, ((mkRat (58031) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 237, 232, 14, 1, 258, 44], ⟨areaIndex (1, 6, 8), true, ((mkRat (50387) 250000))⟩⟩,
    ⟨.relation (.six 7 8 1 3 4 6), [252, 234, 209, 33, 257, 238, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (141223) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 6), [252, 235, 209, 211, 257, 38, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (2894) 15625))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 39, 7, 25, 1, 248, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (228547) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 249, 243, 264, 242, 39, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (15649) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [205, 216, 241], ⟨areaIndex (0, 3, 9), true, ((mkRat (698159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [39, 246, 264], ⟨areaIndex (0, 4, 8), true, ((mkRat (590851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [260, 14, 262], ⟨areaIndex (0, 7, 8), true, ((mkRat (665601) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [260, 241, 263], ⟨areaIndex (0, 7, 9), true, ((mkRat (627947) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [50, 264, 63], ⟨areaIndex (0, 7, 8), false, ((mkRat (832291) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [28, 255, 209], ⟨areaIndex (1, 2, 4), true, ((mkRat (465663) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [252, 257, 209], ⟨areaIndex (1, 3, 4), true, ((mkRat (2837) 5000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [254, 209, 23], ⟨areaIndex (1, 4, 7), true, ((mkRat (105059) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [39, 250, 25], ⟨areaIndex (1, 4, 8), true, ((mkRat (341589) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [253, 28, 218], ⟨areaIndex (2, 3, 4), false, ((mkRat (16543) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [245, 265, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (15109) 31250))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [38, 39, 249], ⟨areaIndex (4, 7, 8), true, ((mkRat (75849) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [42, 28, 240, 256, 242, 27, 243], ⟨areaIndex (3, 6, 7), true, ((mkRat (8271) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [42, 28, 240, 256, 266, 220, 245], ⟨areaIndex (3, 6, 9), true, ((mkRat (6427) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [44, 252, 240, 216, 268, 33, 277], ⟨areaIndex (6, 7, 8), true, ((mkRat (304237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [44, 252, 240, 216, 269, 211, 38], ⟨areaIndex (6, 7, 9), true, ((mkRat (203571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [46, 258, 14, 216, 7, 267], ⟨areaIndex (0, 4, 6), true, ((mkRat (314257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 9, true⟩, [46, 258, 14, 216, 266, 264], ⟨areaIndex (0, 6, 9), true, ((mkRat (3853) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [46, 258, 14, 216, 1, 272, 274], ⟨areaIndex (1, 4, 6), true, ((mkRat (232571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 4, 8, true⟩, [47, 279, 283, 216, 267, 276, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (7243) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [49, 39, 264, 246, 268, 277], ⟨areaIndex (7, 8, 9), true, ((mkRat (201461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 8, 9, false⟩, [270, 280, 14, 260, 264, 286], ⟨areaIndex (6, 8, 9), true, ((mkRat (53027) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [52, 252, 284, 257, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (171731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 1, 2, false⟩, [52, 252, 284, 257, 16, 271], ⟨areaIndex (1, 2, 6), true, ((mkRat (8513) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 1, 3, true⟩, [52, 252, 284, 257, 52], ⟨areaIndex (1, 3, 6), false, ((mkRat (231331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 7, true⟩, [52, 252, 284, 257, 273, 243], ⟨areaIndex (4, 6, 7), true, ((mkRat (216407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [54, 291, 23, 284, 0, 7, 242], ⟨areaIndex (0, 3, 6), true, ((mkRat (76827) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 3, false⟩, [54, 291, 23, 284, 16, 26, 27], ⟨areaIndex (2, 3, 6), true, ((mkRat (32957) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 4, true⟩, [54, 291, 23, 284, 52, 243], ⟨areaIndex (3, 4, 6), false, ((mkRat (29319) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 4, 7, false⟩, [54, 291, 23, 284, 54], ⟨areaIndex (4, 6, 7), false, ((mkRat (35497) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 6, false⟩, [55, 39, 25, 250, 288, 282, 14], ⟨areaIndex (0, 6, 9), true, ((mkRat (77941) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [59, 39, 265, 245, 0, 1, 239], ⟨areaIndex (0, 1, 9), true, ((mkRat (189733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [59, 39, 265, 245, 7, 267], ⟨areaIndex (0, 4, 9), true, ((mkRat (272089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 4, true⟩, [60, 286, 39, 38, 273, 274], ⟨areaIndex (1, 4, 9), true, ((mkRat (4079) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 4, 6, false⟩, [60, 286, 39, 38, 291, 285], ⟨areaIndex (4, 6, 9), true, ((mkRat (4763) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [258, 292, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (810963) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [39, 298, 264], ⟨areaIndex (0, 4, 8), true, ((mkRat (148409) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [260, 14, 280], ⟨areaIndex (0, 7, 8), true, ((mkRat (21481) 31250))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [260, 296, 281], ⟨areaIndex (0, 7, 9), true, ((mkRat (81201) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [28, 289, 284], ⟨areaIndex (1, 2, 4), true, ((mkRat (495831) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [252, 257, 284], ⟨areaIndex (1, 3, 4), true, ((mkRat (583431) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [291, 284, 23], ⟨areaIndex (1, 4, 7), true, ((mkRat (270989) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [39, 299, 25], ⟨areaIndex (1, 4, 8), true, ((mkRat (8729) 25000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 6), [23, 261, 280], ⟨areaIndex (1, 7, 8), true, ((mkRat (119757) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [39, 300, 287], ⟨areaIndex (4, 6, 8), true, ((mkRat (147157) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [38, 39, 286], ⟨areaIndex (4, 7, 8), true, ((mkRat (387461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [301, 1, 302, 0, 44], ⟨areaIndex (0, 1, 8), true, ((mkRat (653) 2000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 8⟩), [292, 312, 0, 14, 46], ⟨areaIndex (0, 1, 6), true, ((mkRat (43457) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 7, 9⟩), [242, 297, 0, 304, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (46251) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [7, 14, 292, 302, 46], ⟨areaIndex (0, 4, 6), true, ((mkRat (13401) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [46, 48, 7, 303, 302], ⟨areaIndex (0, 3, 7), false, ((mkRat (109907) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 7, 243, 5, 316], ⟨areaIndex (2, 3, 4), true, ((mkRat (119697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 7, 243, 5, 275], ⟨areaIndex (0, 3, 7), true, ((mkRat (10179) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [276, 318, 33, 7, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (1399) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [319, 1, 307, 7, 52], ⟨areaIndex (0, 4, 7), true, ((mkRat (164289) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [317, 315, 28, 7, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (98177) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [317, 315, 28, 7, 294], ⟨areaIndex (0, 2, 4), true, ((mkRat (718643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [295, 42, 28, 320, 315], ⟨areaIndex (2, 4, 7), false, ((mkRat (499613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [319, 302, 311, 7, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (517621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [317, 307, 319, 305, 52], ⟨areaIndex (2, 4, 7), true, ((mkRat (184559) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [325, 308, 311, 305, 54], ⟨areaIndex (2, 4, 8), true, ((mkRat (105323) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 7⟩), [319, 284, 321, 307, 52], ⟨areaIndex (4, 6, 7), true, ((mkRat (60749) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 7⟩), [295, 290, 321, 23, 284], ⟨areaIndex (3, 6, 7), false, ((mkRat (40789) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 7⟩), [293, 327, 28, 278, 294], ⟨areaIndex (2, 6, 7), true, ((mkRat (37809) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 4⟩), [27, 320, 319, 259, 323], ⟨areaIndex (0, 3, 7), true, ((mkRat (8273) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [319, 260, 327, 330, 48], ⟨areaIndex (3, 6, 7), true, ((mkRat (2087) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 6, 8⟩), [27, 280, 329, 33, 328], ⟨areaIndex (2, 7, 8), true, ((mkRat (224939) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 8), [305, 301, 326, 0, 308, 5, 44], ⟨areaIndex (1, 2, 8), true, ((mkRat (661627) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 7 8), [332, 0, 309, 5, 333, 330, 46], ⟨areaIndex (1, 2, 7), true, ((mkRat (343657) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 6 7), [284, 330, 327, 0, 23, 7, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (412027) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [28, 301, 310, 5, 326, 335, 44], ⟨areaIndex (2, 6, 8), true, ((mkRat (40441) 125000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [311, 5, 332, 7, 326, 330, 46], ⟨areaIndex (2, 4, 7), true, ((mkRat (51509) 125000))⟩⟩,
    ⟨.relation (.six 0 3 2 6 7 8), [280, 5, 332, 335, 336, 330, 46], ⟨areaIndex (2, 6, 7), true, ((mkRat (27349) 125000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 8), [306, 14, 324, 313, 308, 335, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (69093) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [321, 303, 310, 330, 324, 260, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (46891) 125000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [317, 14, 28, 301, 293, 302, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (204953) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 7), [28, 303, 338, 302, 337, 14, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (270411) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 7), [295, 43, 28, 303, 337, 14, 302], ⟨areaIndex (2, 6, 7), false, ((mkRat (238407) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [341, 303, 331, 302, 319, 14, 295], ⟨areaIndex (0, 3, 8), true, ((mkRat (848631) 1000000))⟩⟩,
    ⟨.relation (.six 1 4 0 3 6 8), [335, 308, 340, 1, 14, 306, 46], ⟨areaIndex (1, 4, 6), true, ((mkRat (246731) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 2 4 6), [322, 23, 28, 314, 339, 334, 54], ⟨areaIndex (0, 2, 6), true, ((mkRat (90217) 250000))⟩⟩,
    ⟨.relation (.six 2 3 1 4 6 7), [345, 27, 342, 16, 23, 317, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (141569) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [44, 343, 319, 346, 330, 28, 347], ⟨areaIndex (0, 4, 7), false, ((mkRat (45999) 50000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [324, 346, 302, 347, 344, 28, 44], ⟨areaIndex (2, 6, 8), true, ((mkRat (176933) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [46, 343, 33, 346, 303, 347, 330], ⟨areaIndex (2, 6, 8), false, ((mkRat (178053) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [330, 349, 33, 346, 303, 347, 46], ⟨areaIndex (2, 6, 7), true, ((mkRat (237779) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 8), [311, 346, 303, 28, 302, 351, 350], ⟨areaIndex (0, 4, 7), true, ((mkRat (484271) 500000))⟩⟩]⟩, .interval 352 348⟩

def ppmp_node_rmppppmpEndInput : Box := [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]

def ppmp_node_rmppppmpEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))

def ppmp_node_rmppppmpEndSignData1 : List SignStep := (ppmp_node_rmppppmpEnd.signs.drop 0).take 8
def ppmp_node_rmppppmpEndFacts1 : List SFact := ppmp_node_rmppppmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppmpEndFacts0
theorem ppmp_node_rmppppmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts0 ppmp_node_rmppppmpEndSignData1 = some ppmp_node_rmppppmpEndFacts1 := by
  decide +kernel

def ppmp_node_rmppppmpEndSignData2 : List SignStep := (ppmp_node_rmppppmpEnd.signs.drop 8).take 8
def ppmp_node_rmppppmpEndFacts2 : List SFact := ppmp_node_rmppppmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppmpEndFacts1
theorem ppmp_node_rmppppmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts1 ppmp_node_rmppppmpEndSignData2 = some ppmp_node_rmppppmpEndFacts2 := by
  decide +kernel

def ppmp_node_rmppppmpEndSignData3 : List SignStep := (ppmp_node_rmppppmpEnd.signs.drop 16).take 7
def ppmp_node_rmppppmpEndFacts3 : List SFact := ppmp_node_rmppppmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppmpEndFacts2
theorem ppmp_node_rmppppmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts2 ppmp_node_rmppppmpEndSignData3 = some ppmp_node_rmppppmpEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmppppmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts0 ppmp_node_rmppppmpEnd.signs = some ppmp_node_rmppppmpEndFacts3 := by
  let chunks := ppmp_node_rmppppmpEndSignData1 ++ (ppmp_node_rmppppmpEndSignData2 ++ (ppmp_node_rmppppmpEndSignData3))
  have hSteps : chunks = ppmp_node_rmppppmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts0 steps = some ppmp_node_rmppppmpEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmppppmpEndSigns1_checked (replaySigns_compose ppmp_node_rmppppmpEndSigns2_checked (ppmp_node_rmppppmpEndSigns3_checked)))

theorem ppmp_node_rmppppmpEndSeeds0_checked :
    (listSlice ppmp_node_rmppppmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndSeeds1_checked :
    (listSlice ppmp_node_rmppppmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndSeeds2_checked :
    (listSlice ppmp_node_rmppppmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndSeeds3_checked :
    (listSlice ppmp_node_rmppppmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndSeeds4_checked :
    (listSlice ppmp_node_rmppppmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndSeeds5_checked :
    (listSlice ppmp_node_rmppppmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndSeeds6_checked :
    (listSlice ppmp_node_rmppppmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndSeeds7_checked :
    (listSlice ppmp_node_rmppppmpEnd.area.seeds (56,5)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndSeeds_checked : ppmp_node_rmppppmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppppmpEndSeeds0_checked, ppmp_node_rmppppmpEndSeeds1_checked, ppmp_node_rmppppmpEndSeeds2_checked, ppmp_node_rmppppmpEndSeeds3_checked, ppmp_node_rmppppmpEndSeeds4_checked, ppmp_node_rmppppmpEndSeeds5_checked, ppmp_node_rmppppmpEndSeeds6_checked, ppmp_node_rmppppmpEndSeeds7_checked]

def ppmp_node_rmppppmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (83313) 200000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (20596556547) 200000000000))⟩,
    ⟨17, true, ((mkRat (2149225461) 6250000000))⟩,
    ⟨19, true, ((mkRat (32112079407) 200000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (207639) 500000))⟩,
    ⟨34, true, ((mkRat (95006783799) 100000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (518479897677) 1000000000000))⟩,
    ⟨46, true, ((mkRat (1405240843) 12500000000))⟩,
    ⟨47, true, ((mkRat (8633803343) 12500000000))⟩,
    ⟨49, true, ((mkRat (2397905281) 12500000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (3038575849) 20000000000))⟩,
    ⟨127, true, ((mkRat (114267924101) 500000000000))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (2629611641) 12500000000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨249, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (19330306091) 100000000000))⟩,
    ⟨23, false, ((mkRat (96103011121) 500000000000))⟩,
    ⟨24, false, ((mkRat (429221) 500000))⟩,
    ⟨28, false, ((mkRat (429221) 500000))⟩,
    ⟨34, false, ((mkRat (49419208243) 50000000000))⟩,
    ⟨37, false, ((mkRat (1609569287) 3125000000))⟩,
    ⟨38, false, ((mkRat (47219253577) 50000000000))⟩,
    ⟨39, false, ((mkRat (82641281069) 100000000000))⟩,
    ⟨47, false, ((mkRat (12098449729) 12500000000))⟩,
    ⟨48, false, ((mkRat (368745498709) 500000000000))⟩,
    ⟨79, false, ((mkRat (18818018207) 25000000000))⟩,
    ⟨124, false, ((mkRat (14843581723) 25000000000))⟩,
    ⟨134, false, ((mkRat (2608733631) 4000000000))⟩,
    ⟨138, false, ((mkRat (33357854213) 40000000000))⟩,
    ⟨147, false, ((mkRat (12190922517) 20000000000))⟩,
    ⟨148, false, ((mkRat (443663958713) 1000000000000))⟩,
    ⟨178, false, ((mkRat (135716192791) 200000000000))⟩,
    ⟨234, false, ((mkRat (163421548703) 250000000000))⟩,
    ⟨248, false, ((mkRat (705357) 1000000))⟩,
    ⟨348, false, ((mkRat (62897389047) 100000000000))⟩,
    ⟨478, false, ((mkRat (12352917141) 25000000000))⟩,
    ⟨48, true, ((mkRat (47229) 125000))⟩,
    ⟨149, false, ((mkRat (4026) 15625))⟩,
    ⟨789, false, ((mkRat (308117) 1000000))⟩,
    ⟨36, true, ((mkRat (10209) 100000))⟩,
    ⟨46, true, ((mkRat (33601) 250000))⟩,
    ⟨18, true, ((mkRat (54497) 250000))⟩,
    ⟨37, true, ((mkRat (148397) 1000000))⟩,
    ⟨238, true, ((mkRat (110409) 1000000))⟩,
    ⟨347, true, ((mkRat (687) 5000))⟩,
    ⟨134, true, ((mkRat (197301) 500000))⟩,
    ⟨48, true, ((mkRat (446217) 1000000))⟩,
    ⟨346, true, ((mkRat (135863) 1000000))⟩,
    ⟨348, true, ((mkRat (337211) 1000000))⟩,
    ⟨349, true, ((mkRat (118521) 1000000))⟩,
    ⟨467, true, ((mkRat (121213) 1000000))⟩,
    ⟨137, true, ((mkRat (9749) 100000))⟩,
    ⟨67, true, ((mkRat (43441) 250000))⟩,
    ⟨78, true, ((mkRat (73991) 250000))⟩,
    ⟨289, true, ((mkRat (134267) 1000000))⟩,
    ⟨389, true, ((mkRat (143479) 1000000))⟩,
    ⟨149, true, ((mkRat (56141) 500000))⟩,
    ⟨789, true, ((mkRat (134267) 1000000))⟩,
    ⟨36, true, ((mkRat (3913) 15625))⟩,
    ⟨136, true, ((mkRat (56881) 500000))⟩,
    ⟨368, true, ((mkRat (72431) 500000))⟩,
    ⟨46, true, ((mkRat (122119) 500000))⟩,
    ⟨146, true, ((mkRat (127109) 1000000))⟩,
    ⟨136, true, ((mkRat (31349) 250000))⟩,
    ⟨26, true, ((mkRat (207397) 1000000))⟩,
    ⟨36, true, ((mkRat (32583) 125000))⟩,
    ⟨139, true, ((mkRat (2511) 8000))⟩,
    ⟨169, true, ((mkRat (105699) 1000000))⟩,
    ⟨369, true, ((mkRat (53127) 500000))⟩,
    ⟨67, true, ((mkRat (22881) 100000))⟩,
    ⟨679, true, ((mkRat (9729) 100000))⟩,
    ⟨368, true, ((mkRat (169051) 1000000))⟩,
    ⟨168, true, ((mkRat (170623) 1000000))⟩,
    ⟨678, true, ((mkRat (34311) 250000))⟩,
    ⟨89, true, ((mkRat (107669) 500000))⟩,
    ⟨389, true, ((mkRat (1413) 8000))⟩,
    ⟨24, true, ((mkRat (108927) 200000))⟩,
    ⟨38, true, ((mkRat (549787) 1000000))⟩,
    ⟨49, true, ((mkRat (3784) 15625))⟩,
    ⟨48, true, ((mkRat (275257) 500000))⟩,
    ⟨49, false, ((mkRat (429153) 1000000))⟩,
    ⟨78, true, ((mkRat (229527) 500000))⟩,
    ⟨139, true, ((mkRat (337349) 1000000))⟩,
    ⟨148, true, ((mkRat (149141) 500000))⟩,
    ⟨178, true, ((mkRat (400867) 1000000))⟩,
    ⟨179, true, ((mkRat (295989) 1000000))⟩,
    ⟨249, false, ((mkRat (47809) 100000))⟩,
    ⟨348, true, ((mkRat (194073) 500000))⟩,
    ⟨478, true, ((mkRat (320267) 1000000))⟩,
    ⟨39, true, ((mkRat (55151) 100000))⟩,
    ⟨239, true, ((mkRat (56027) 500000))⟩,
    ⟨346, true, ((mkRat (162779) 1000000))⟩,
    ⟨367, true, ((mkRat (3429) 31250))⟩,
    ⟨368, true, ((mkRat (225109) 1000000))⟩,
    ⟨369, true, ((mkRat (6449) 40000))⟩,
    ⟨467, true, ((mkRat (73853) 500000))⟩,
    ⟨46, true, ((mkRat (245509) 1000000))⟩,
    ⟨146, true, ((mkRat (179361) 1000000))⟩,
    ⟨169, true, ((mkRat (66583) 500000))⟩,
    ⟨249, false, ((mkRat (170887) 500000))⟩,
    ⟨379, true, ((mkRat (112949) 1000000))⟩,
    ⟨389, true, ((mkRat (182663) 1000000))⟩,
    ⟨789, true, ((mkRat (75701) 500000))⟩,
    ⟨16, true, ((mkRat (132443) 1000000))⟩,
    ⟨678, true, ((mkRat (213537) 1000000))⟩,
    ⟨679, true, ((mkRat (2983) 20000))⟩,
    ⟨36, true, ((mkRat (83923) 250000))⟩,
    ⟨236, true, ((mkRat (62593) 500000))⟩,
    ⟨49, false, ((mkRat (204407) 500000))⟩,
    ⟨69, true, ((mkRat (33309) 250000))⟩,
    ⟨689, true, ((mkRat (94249) 1000000))⟩,
    ⟨346, false, ((mkRat (9721) 31250))⟩,
    ⟨19, true, ((mkRat (82197) 500000))⟩,
    ⟨49, true, ((mkRat (244213) 1000000))⟩,
    ⟨24, true, ((mkRat (272953) 500000))⟩,
    ⟨38, true, ((mkRat (653801) 1000000))⟩,
    ⟨39, true, ((mkRat (630153) 1000000))⟩,
    ⟨48, true, ((mkRat (552551) 1000000))⟩,
    ⟨78, true, ((mkRat (535347) 1000000))⟩,
    ⟨79, true, ((mkRat (127799) 250000))⟩,
    ⟨134, true, ((mkRat (29221) 62500))⟩,
    ⟨139, true, ((mkRat (419787) 1000000))⟩,
    ⟨178, true, ((mkRat (11929) 25000))⟩,
    ⟨179, true, ((mkRat (93829) 250000))⟩,
    ⟨348, true, ((mkRat (49273) 125000))⟩,
    ⟨468, true, ((mkRat (280249) 1000000))⟩,
    ⟨478, true, ((mkRat (168701) 500000))⟩,
    ⟨12, true, ((mkRat (192487) 1000000))⟩,
    ⟨18, true, ((mkRat (73599) 250000))⟩,
    ⟨16, true, ((mkRat (36417) 250000))⟩,
    ⟨46, true, ((mkRat (289969) 1000000))⟩,
    ⟨69, true, ((mkRat (138599) 1000000))⟩,
    ⟨137, true, ((mkRat (132313) 1000000))⟩,
    ⟨37, true, ((mkRat (77357) 500000))⟩,
    ⟨238, true, ((mkRat (67421) 500000))⟩,
    ⟨347, true, ((mkRat (19767) 125000))⟩,
    ⟨346, true, ((mkRat (34797) 200000))⟩,
    ⟨348, true, ((mkRat (13171) 31250))⟩,
    ⟨349, true, ((mkRat (131189) 1000000))⟩,
    ⟨49, true, ((mkRat (10229) 40000))⟩,
    ⟨689, true, ((mkRat (9451) 100000))⟩,
    ⟨789, true, ((mkRat (85373) 500000))⟩,
    ⟨389, true, ((mkRat (106227) 500000))⟩,
    ⟨149, true, ((mkRat (141353) 1000000))⟩,
    ⟨136, true, ((mkRat (4421) 31250))⟩,
    ⟨146, true, ((mkRat (45763) 250000))⟩,
    ⟨346, true, ((mkRat (87099) 500000))⟩,
    ⟨236, false, ((mkRat (337833) 1000000))⟩,
    ⟨467, true, ((mkRat (178521) 1000000))⟩,
    ⟨26, true, ((mkRat (245369) 1000000))⟩,
    ⟨136, true, ((mkRat (144349) 1000000))⟩,
    ⟨268, true, ((mkRat (118067) 500000))⟩,
    ⟨368, true, ((mkRat (17251) 62500))⟩,
    ⟨27, true, ((mkRat (46579) 250000))⟩,
    ⟨67, true, ((mkRat (5303) 20000))⟩,
    ⟨168, true, ((mkRat (47019) 250000))⟩,
    ⟨678, true, ((mkRat (23623) 100000))⟩,
    ⟨679, true, ((mkRat (77409) 500000))⟩,
    ⟨89, true, ((mkRat (112587) 500000))⟩,
    ⟨389, true, ((mkRat (10963) 50000))⟩,
    ⟨24, true, ((mkRat (314169) 500000))⟩,
    ⟨39, true, ((mkRat (336221) 500000))⟩,
    ⟨38, true, ((mkRat (176177) 250000))⟩,
    ⟨48, true, ((mkRat (573899) 1000000))⟩,
    ⟨78, true, ((mkRat (29719) 50000))⟩,
    ⟨79, true, ((mkRat (558567) 1000000))⟩,
    ⟨78, false, ((mkRat (52229) 62500))⟩,
    ⟨134, true, ((mkRat (501599) 1000000))⟩,
    ⟨139, true, ((mkRat (21937) 50000))⟩,
    ⟨147, true, ((mkRat (454573) 1000000))⟩,
    ⟨148, true, ((mkRat (327353) 1000000))⟩,
    ⟨678, false, ((mkRat (79501) 200000))⟩,
    ⟨234, false, ((mkRat (111181) 200000))⟩,
    ⟨348, true, ((mkRat (443449) 1000000))⟩,
    ⟨468, true, ((mkRat (28051) 100000))⟩,
    ⟨478, true, ((mkRat (178373) 500000))⟩,
    ⟨239, true, ((mkRat (70043) 500000))⟩,
    ⟨267, true, ((mkRat (144379) 1000000))⟩,
    ⟨367, true, ((mkRat (118303) 1000000))⟩,
    ⟨368, true, ((mkRat (71197) 250000))⟩,
    ⟨369, true, ((mkRat (192831) 1000000))⟩,
    ⟨678, true, ((mkRat (270943) 1000000))⟩,
    ⟨679, true, ((mkRat (90453) 500000))⟩,
    ⟨46, true, ((mkRat (148779) 500000))⟩,
    ⟨146, true, ((mkRat (10827) 50000))⟩,
    ⟨169, true, ((mkRat (4643) 31250))⟩,
    ⟨379, true, ((mkRat (120669) 1000000))⟩,
    ⟨389, true, ((mkRat (224261) 1000000))⟩,
    ⟨789, true, ((mkRat (45969) 250000))⟩,
    ⟨16, true, ((mkRat (158893) 1000000))⟩,
    ⟨26, true, ((mkRat (255563) 1000000))⟩,
    ⟨36, true, ((mkRat (22047) 62500))⟩,
    ⟨236, true, ((mkRat (64083) 500000))⟩,
    ⟨346, false, ((mkRat (132407) 500000))⟩,
    ⟨69, true, ((mkRat (149691) 1000000))⟩,
    ⟨239, true, ((mkRat (30851) 200000))⟩,
    ⟨689, true, ((mkRat (6139) 62500))⟩,
    ⟨19, true, ((mkRat (2857) 15625))⟩,
    ⟨49, true, ((mkRat (130089) 500000))⟩,
    ⟨149, true, ((mkRat (147169) 1000000))⟩,
    ⟨269, true, ((mkRat (12961) 100000))⟩,
    ⟨24, true, ((mkRat (646121) 1000000))⟩,
    ⟨29, true, ((mkRat (33429) 62500))⟩,
    ⟨38, true, ((mkRat (36527) 50000))⟩,
    ⟨39, true, ((mkRat (347637) 500000))⟩,
    ⟨48, true, ((mkRat (36147) 62500))⟩,
    ⟨78, true, ((mkRat (629093) 1000000))⟩,
    ⟨134, true, ((mkRat (535087) 1000000))⟩,
    ⟨148, true, ((mkRat (333169) 1000000))⟩,
    ⟨178, true, ((mkRat (552019) 1000000))⟩,
    ⟨179, true, ((mkRat (211241) 500000))⟩,
    ⟨348, true, ((mkRat (8969) 20000))⟩,
    ⟨468, true, ((mkRat (4441) 15625))⟩,
    ⟨478, true, ((mkRat (92469) 250000))⟩,
    ⟨18, true, ((mkRat (312491) 1000000))⟩,
    ⟨46, true, ((mkRat (77397) 250000))⟩,
    ⟨69, true, ((mkRat (2384) 15625))⟩,
    ⟨37, true, ((mkRat (46349) 250000))⟩,
    ⟨347, true, ((mkRat (45399) 250000))⟩,
    ⟨348, true, ((mkRat (235791) 500000))⟩,
    ⟨349, true, ((mkRat (17513) 125000))⟩,
    ⟨49, true, ((mkRat (33663) 125000))⟩,
    ⟨137, true, ((mkRat (160737) 1000000))⟩,
    ⟨389, true, ((mkRat (59027) 250000))⟩,
    ⟨789, true, ((mkRat (38649) 200000))⟩,
    ⟨149, true, ((mkRat (155589) 1000000))⟩,
    ⟨136, true, ((mkRat (15407) 100000))⟩,
    ⟨346, true, ((mkRat (94141) 500000))⟩,
    ⟨236, false, ((mkRat (241761) 1000000))⟩,
    ⟨467, true, ((mkRat (43151) 200000))⟩,
    ⟨126, true, ((mkRat (156123) 1000000))⟩,
    ⟨26, true, ((mkRat (142079) 500000))⟩,
    ⟨136, true, ((mkRat (81289) 500000))⟩,
    ⟨368, true, ((mkRat (83457) 250000))⟩,
    ⟨27, true, ((mkRat (62401) 250000))⟩,
    ⟨67, true, ((mkRat (58031) 200000))⟩,
    ⟨168, true, ((mkRat (50387) 250000))⟩,
    ⟨678, true, ((mkRat (141223) 500000))⟩,
    ⟨679, true, ((mkRat (2894) 15625))⟩,
    ⟨89, true, ((mkRat (228547) 1000000))⟩,
    ⟨389, true, ((mkRat (15649) 62500))⟩,
    ⟨39, true, ((mkRat (698159) 1000000))⟩,
    ⟨48, true, ((mkRat (590851) 1000000))⟩,
    ⟨78, true, ((mkRat (665601) 1000000))⟩,
    ⟨79, true, ((mkRat (627947) 1000000))⟩,
    ⟨78, false, ((mkRat (832291) 1000000))⟩,
    ⟨124, true, ((mkRat (465663) 1000000))⟩,
    ⟨134, true, ((mkRat (2837) 5000))⟩,
    ⟨147, true, ((mkRat (105059) 200000))⟩,
    ⟨148, true, ((mkRat (341589) 1000000))⟩,
    ⟨234, false, ((mkRat (16543) 40000))⟩,
    ⟨348, true, ((mkRat (15109) 31250))⟩,
    ⟨478, true, ((mkRat (75849) 200000))⟩,
    ⟨367, true, ((mkRat (8271) 62500))⟩,
    ⟨369, true, ((mkRat (6427) 31250))⟩,
    ⟨678, true, ((mkRat (304237) 1000000))⟩,
    ⟨679, true, ((mkRat (203571) 1000000))⟩,
    ⟨46, true, ((mkRat (314257) 1000000))⟩,
    ⟨69, true, ((mkRat (3853) 25000))⟩,
    ⟨146, true, ((mkRat (232571) 1000000))⟩,
    ⟨468, true, ((mkRat (7243) 25000))⟩,
    ⟨789, true, ((mkRat (201461) 1000000))⟩,
    ⟨689, true, ((mkRat (53027) 500000))⟩,
    ⟨16, true, ((mkRat (171731) 1000000))⟩,
    ⟨126, true, ((mkRat (8513) 50000))⟩,
    ⟨136, false, ((mkRat (231331) 1000000))⟩,
    ⟨467, true, ((mkRat (216407) 1000000))⟩,
    ⟨36, true, ((mkRat (76827) 200000))⟩,
    ⟨236, true, ((mkRat (32957) 250000))⟩,
    ⟨346, false, ((mkRat (29319) 125000))⟩,
    ⟨467, false, ((mkRat (35497) 125000))⟩,
    ⟨69, true, ((mkRat (77941) 500000))⟩,
    ⟨19, true, ((mkRat (189733) 1000000))⟩,
    ⟨49, true, ((mkRat (272089) 1000000))⟩,
    ⟨149, true, ((mkRat (4079) 25000))⟩,
    ⟨469, true, ((mkRat (4763) 50000))⟩,
    ⟨38, true, ((mkRat (810963) 1000000))⟩,
    ⟨48, true, ((mkRat (148409) 250000))⟩,
    ⟨78, true, ((mkRat (21481) 31250))⟩,
    ⟨79, true, ((mkRat (81201) 125000))⟩,
    ⟨124, true, ((mkRat (495831) 1000000))⟩,
    ⟨134, true, ((mkRat (583431) 1000000))⟩,
    ⟨147, true, ((mkRat (270989) 500000))⟩,
    ⟨148, true, ((mkRat (8729) 25000))⟩,
    ⟨178, true, ((mkRat (119757) 200000))⟩,
    ⟨468, true, ((mkRat (147157) 500000))⟩,
    ⟨478, true, ((mkRat (387461) 1000000))⟩,
    ⟨18, true, ((mkRat (653) 2000))⟩,
    ⟨16, true, ((mkRat (43457) 250000))⟩,
    ⟨17, true, ((mkRat (46251) 125000))⟩,
    ⟨46, true, ((mkRat (13401) 40000))⟩,
    ⟨37, false, ((mkRat (109907) 250000))⟩,
    ⟨234, true, ((mkRat (119697) 500000))⟩,
    ⟨37, true, ((mkRat (10179) 40000))⟩,
    ⟨347, true, ((mkRat (1399) 6250))⟩,
    ⟨47, true, ((mkRat (164289) 200000))⟩,
    ⟨346, true, ((mkRat (98177) 500000))⟩,
    ⟨24, true, ((mkRat (718643) 1000000))⟩,
    ⟨247, false, ((mkRat (499613) 1000000))⟩,
    ⟨348, true, ((mkRat (517621) 1000000))⟩,
    ⟨247, true, ((mkRat (184559) 500000))⟩,
    ⟨248, true, ((mkRat (105323) 200000))⟩,
    ⟨467, true, ((mkRat (60749) 250000))⟩,
    ⟨367, false, ((mkRat (40789) 200000))⟩,
    ⟨267, true, ((mkRat (37809) 200000))⟩,
    ⟨37, true, ((mkRat (8273) 31250))⟩,
    ⟨367, true, ((mkRat (2087) 15625))⟩,
    ⟨278, true, ((mkRat (224939) 1000000))⟩,
    ⟨128, true, ((mkRat (661627) 1000000))⟩,
    ⟨127, true, ((mkRat (343657) 1000000))⟩,
    ⟨36, true, ((mkRat (412027) 1000000))⟩,
    ⟨268, true, ((mkRat (40441) 125000))⟩,
    ⟨247, true, ((mkRat (51509) 125000))⟩,
    ⟨267, true, ((mkRat (27349) 125000))⟩,
    ⟨46, true, ((mkRat (69093) 200000))⟩,
    ⟨368, true, ((mkRat (46891) 125000))⟩,
    ⟨346, true, ((mkRat (204953) 1000000))⟩,
    ⟨467, true, ((mkRat (270411) 1000000))⟩,
    ⟨267, false, ((mkRat (238407) 1000000))⟩,
    ⟨38, true, ((mkRat (848631) 1000000))⟩,
    ⟨146, true, ((mkRat (246731) 1000000))⟩,
    ⟨26, true, ((mkRat (90217) 250000))⟩,
    ⟨236, true, ((mkRat (141569) 1000000))⟩,
    ⟨47, false, ((mkRat (45999) 50000))⟩,
    ⟨268, true, ((mkRat (176933) 500000))⟩,
    ⟨268, false, ((mkRat (178053) 500000))⟩,
    ⟨267, true, ((mkRat (237779) 1000000))⟩,
    ⟨47, true, ((mkRat (484271) 500000))⟩]
theorem ppmp_node_rmppppmpEndRecords_eq : ppmp_node_rmppppmpEndRecords = ppmp_node_rmppppmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppppmpEndArea0_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea1_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea2_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea3_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea4_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea5_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea6_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea7_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea8_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea9_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea10_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea11_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea12_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea13_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea14_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea15_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea16_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea17_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea18_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea19_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea20_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea21_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea22_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea23_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea24_checked :
    ppmp_node_rmppppmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 ppmp_node_rmppppmpEndRecords (288,4) = true := by
  decide +kernel

theorem ppmp_node_rmppppmpEndArea_checked :
    ppmp_node_rmppppmpEnd.area.check .ppmp ppmp_node_rmppppmpEndInput ppmp_node_rmppppmpEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppppmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 4)] ppmp_node_rmppppmpEndRecords_eq (by decide +kernel) ppmp_node_rmppppmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppppmpEndArea0_checked, ppmp_node_rmppppmpEndArea1_checked, ppmp_node_rmppppmpEndArea2_checked, ppmp_node_rmppppmpEndArea3_checked, ppmp_node_rmppppmpEndArea4_checked, ppmp_node_rmppppmpEndArea5_checked, ppmp_node_rmppppmpEndArea6_checked, ppmp_node_rmppppmpEndArea7_checked, ppmp_node_rmppppmpEndArea8_checked, ppmp_node_rmppppmpEndArea9_checked, ppmp_node_rmppppmpEndArea10_checked, ppmp_node_rmppppmpEndArea11_checked, ppmp_node_rmppppmpEndArea12_checked, ppmp_node_rmppppmpEndArea13_checked, ppmp_node_rmppppmpEndArea14_checked, ppmp_node_rmppppmpEndArea15_checked, ppmp_node_rmppppmpEndArea16_checked, ppmp_node_rmppppmpEndArea17_checked, ppmp_node_rmppppmpEndArea18_checked, ppmp_node_rmppppmpEndArea19_checked, ppmp_node_rmppppmpEndArea20_checked, ppmp_node_rmppppmpEndArea21_checked, ppmp_node_rmppppmpEndArea22_checked, ppmp_node_rmppppmpEndArea23_checked, ppmp_node_rmppppmpEndArea24_checked]

theorem ppmp_node_rmppppmpEnd_checked : ppmp_node_rmppppmpEnd.check .ppmp ppmp_node_rmppppmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmppppmpEndSigns_checked ppmp_node_rmppppmpEndArea_checked
  rw [← ppmp_node_rmppppmpEndRecords_eq]
  decide +kernel

def ppmp_node_rmppppmp : Branch :=
  .area ppmp_node_rmppppmpEnd

theorem ppmp_node_rmppppmp_checked : ppmp_node_rmppppmp.check .ppmp [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true := by
  change ppmp_node_rmppppmpEnd.check .ppmp ppmp_node_rmppppmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true
  rw [ppmp_node_rmppppmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
