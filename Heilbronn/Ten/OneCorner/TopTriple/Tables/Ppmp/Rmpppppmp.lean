module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppppmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmpppppmpEnd : AreaLeaf :=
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
    .support ⟨(1, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (83313) 200000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 9) false, ((mkRat (32112079407) 200000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (207639) 500000))),
    (.floor (0, 3, 4) true, ((mkRat (95006783799) 100000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (518479897677) 1000000000000))),
    (.floor (0, 4, 6) false, ((mkRat (1405240843) 12500000000))),
    (.floor (0, 4, 9) false, ((mkRat (2397905281) 12500000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (3038575849) 20000000000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (2629611641) 12500000000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (19330306091) 100000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (866791) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (704374302793) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (429221) 500000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47219253577) 50000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (82641281069) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (12098449729) 12500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (368745498709) 500000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (14843581723) 25000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (167871081653) 200000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (2608733631) 4000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (248083) 500000))),
    (.cap (1, 3, 8) true .box, ((mkRat (33357854213) 40000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (135716192791) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (163421548703) 250000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (705357) 1000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (62897389047) 100000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (12352917141) 25000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [24, 2, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (1083) 3125))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (47229) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [48, 14, 22], ⟨areaIndex (2, 6, 8), false, ((mkRat (116839) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [51, 16, 22], ⟨areaIndex (3, 6, 8), false, ((mkRat (461947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 10, 6, 8, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (10209) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 11, 61, 58, 43], ⟨areaIndex (0, 4, 6), true, ((mkRat (33601) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [16, 57, 22, 0, 51], ⟨areaIndex (0, 1, 6), true, ((mkRat (178011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 6, 8⟩), [13, 22, 15, 16, 51], ⟨areaIndex (1, 2, 6), true, ((mkRat (128221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 5, 29, 3, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (148397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [30, 65, 31, 5, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (687) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [27, 18, 31, 13, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (79279) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [25, 62, 28, 5, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (135863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [68, 22, 33, 16, 60], ⟨areaIndex (1, 4, 6), true, ((mkRat (5529) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [18, 12, 24, 7, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (80043) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 7⟩), [67, 23, 31, 15, 51], ⟨areaIndex (2, 7, 8), true, ((mkRat (130439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [71, 19, 34, 15, 52], ⟨areaIndex (2, 4, 8), true, ((mkRat (18951) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [31, 19, 34, 18, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (64319) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [34, 3, 71, 5, 72, 65, 43], ⟨areaIndex (2, 4, 7), true, ((mkRat (41269) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [16, 58, 22, 5, 60, 39, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (252907) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [4, 16, 28, 0, 75, 13, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (88767) 500000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 8), [28, 18, 33, 13, 72, 16, 49], ⟨areaIndex (2, 6, 8), true, ((mkRat (41439) 200000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 8), [28, 18, 33, 13, 72, 16, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (57827) 200000))⟩⟩,
    ⟨.relation (.six 1 8 2 3 4 6), [25, 22, 28, 18, 26, 19, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (1257) 8000))⟩⟩,
    ⟨.relation (.six 1 8 3 4 7 9), [66, 24, 35, 18, 32, 19, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (126689) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 1 3 6 7), [16, 74, 21, 25, 17, 28, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (27243) 250000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 8 9), [22, 80, 37, 78, 24, 79, 55], ⟨areaIndex (1, 6, 9), true, ((mkRat (6109) 50000))⟩⟩,
    ⟨.relation (.six 3 6 1 4 7 8), [34, 16, 73, 79, 19, 81, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (187493) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 1 2 6 8), [64, 31, 77, 17, 22, 27, 48], ⟨areaIndex (3, 6, 7), true, ((mkRat (11399) 100000))⟩⟩,
    ⟨.relation (.six 3 8 1 4 7 9), [83, 70, 35, 18, 20, 31, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (82043) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [17, 36, 31, 20, 18, 35, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (9131) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [86, 5, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (269751) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 87, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (455751) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [28, 64, 69], ⟨areaIndex (1, 2, 4), true, ((mkRat (179723) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [79, 16, 69], ⟨areaIndex (1, 3, 4), true, ((mkRat (7767) 20000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [84, 16, 21], ⟨areaIndex (1, 3, 7), true, ((mkRat (29999) 100000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [24, 82, 37], ⟨areaIndex (1, 6, 8), true, ((mkRat (15409) 50000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [85, 24, 38], ⟨areaIndex (1, 7, 8), true, ((mkRat (175043) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [86, 70, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (199591) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [40, 21, 10, 63, 87, 20, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (27991) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [42, 28, 75, 76, 5, 25], ⟨areaIndex (3, 4, 6), true, ((mkRat (164903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 4, false⟩, [47, 28, 69, 64, 1, 42], ⟨areaIndex (0, 4, 6), false, ((mkRat (524031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [47, 28, 69, 64, 18, 67, 94], ⟨areaIndex (3, 6, 8), true, ((mkRat (294389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 7, 8, false⟩, [47, 28, 69, 64, 93, 71, 34], ⟨areaIndex (6, 7, 8), true, ((mkRat (7877) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 3, 7, false⟩, [48, 77, 92, 64, 91, 27, 31], ⟨areaIndex (3, 6, 7), true, ((mkRat (28819) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 4, true⟩, [51, 98, 92, 16, 39, 5, 88], ⟨areaIndex (0, 4, 6), true, ((mkRat (75401) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 4, true⟩, [51, 98, 92, 16, 90, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (153883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 8, false⟩, [51, 98, 92, 16, 51], ⟨areaIndex (1, 6, 8), false, ((mkRat (223279) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 8, true⟩, [51, 98, 92, 16, 51], ⟨areaIndex (3, 6, 8), false, ((mkRat (432767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 0, 4, false⟩, [103, 37, 24, 82, 1, 97, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (520079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 1, 6, true⟩, [103, 37, 24, 82, 103], ⟨areaIndex (1, 6, 9), false, ((mkRat (130279) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 2, 4, false⟩, [103, 37, 24, 82, 89, 28, 54], ⟨areaIndex (2, 4, 9), false, ((mkRat (317337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 3, 8, false⟩, [103, 37, 24, 82, 18, 98], ⟨areaIndex (3, 8, 9), true, ((mkRat (205841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 7, 8, false⟩, [103, 37, 24, 82, 93, 99], ⟨areaIndex (7, 8, 9), true, ((mkRat (356) 3125))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [56, 109, 36, 35, 102, 21, 92], ⟨areaIndex (1, 6, 9), true, ((mkRat (9221) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [56, 109, 36, 35, 96, 100, 98], ⟨areaIndex (3, 6, 9), true, ((mkRat (177179) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [28, 76, 101], ⟨areaIndex (0, 2, 4), true, ((mkRat (286069) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [96, 16, 102], ⟨areaIndex (1, 3, 4), true, ((mkRat (205893) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [100, 16, 21], ⟨areaIndex (1, 3, 7), true, ((mkRat (66019) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [98, 16, 92], ⟨areaIndex (1, 3, 8), true, ((mkRat (695569) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [111, 16, 110], ⟨areaIndex (1, 3, 9), true, ((mkRat (83543) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [24, 110, 37], ⟨areaIndex (1, 6, 8), true, ((mkRat (10423) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [86, 108, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (444937) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [36, 95, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (74491) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 6, 8⟩), [13, 117, 15, 16, 51], ⟨areaIndex (1, 2, 6), true, ((mkRat (138157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [27, 115, 31, 13, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (39713) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [118, 114, 31, 113, 51], ⟨areaIndex (3, 4, 7), true, ((mkRat (222037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [25, 101, 28, 5, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (176837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [122, 87, 35, 5, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (153171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [123, 117, 119, 16, 104], ⟨areaIndex (1, 4, 6), true, ((mkRat (626) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 6, 8⟩), [111, 24, 116, 37, 106], ⟨areaIndex (3, 8, 9), true, ((mkRat (212333) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [16, 88, 117, 5, 104, 39, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (33049) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [112, 16, 28, 0, 127, 13, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (8719) 40000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 8 9), [117, 124, 37, 113, 24, 123, 55], ⟨areaIndex (1, 6, 9), true, ((mkRat (84129) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 4 8 9), [19, 111, 36, 16, 24, 123, 104], ⟨areaIndex (1, 4, 9), true, ((mkRat (48031) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [114, 36, 31, 130, 115, 35, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (153733) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [131, 5, 105], ⟨areaIndex (0, 3, 9), true, ((mkRat (583721) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [111, 16, 129], ⟨areaIndex (1, 3, 9), true, ((mkRat (438437) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [126, 133, 24], ⟨areaIndex (1, 3, 8), true, ((mkRat (74377) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [126, 51, 133], ⟨areaIndex (1, 8, 9), false, ((mkRat (183177) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [126, 51, 24], ⟨areaIndex (1, 3, 9), false, ((mkRat (264307) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [24, 129, 37], ⟨areaIndex (1, 6, 8), true, ((mkRat (177129) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [131, 126, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (229533) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [25, 107], ⟨areaIndex (2, 3, 9), true, ((mkRat (145111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [42, 28, 127, 128, 132, 139, 131], ⟨areaIndex (3, 6, 9), true, ((mkRat (194817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [47, 28, 125, 120, 134, 121, 138], ⟨areaIndex (3, 6, 8), true, ((mkRat (12813) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 8, true⟩, [51, 141, 137, 16, 51], ⟨areaIndex (3, 6, 8), false, ((mkRat (386689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 8, false⟩, [136, 140, 129, 16, 51, 135], ⟨areaIndex (1, 6, 8), false, ((mkRat (412111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 3, 6, false⟩, [143, 37, 24, 129, 16, 142], ⟨areaIndex (3, 6, 9), false, ((mkRat (23897) 125000))⟩⟩]⟩, .interval 140 144⟩

def ppmp_node_rmpppppmpEndInput : Box := [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]

def ppmp_node_rmpppppmpEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmpppppmpEndSignData1 : List SignStep := (ppmp_node_rmpppppmpEnd.signs.drop 0).take 8
def ppmp_node_rmpppppmpEndFacts1 : List SFact := ppmp_node_rmpppppmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppppmpEndFacts0
theorem ppmp_node_rmpppppmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts0 ppmp_node_rmpppppmpEndSignData1 = some ppmp_node_rmpppppmpEndFacts1 := by
  decide +kernel

def ppmp_node_rmpppppmpEndSignData2 : List SignStep := (ppmp_node_rmpppppmpEnd.signs.drop 8).take 8
def ppmp_node_rmpppppmpEndFacts2 : List SFact := ppmp_node_rmpppppmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppppmpEndFacts1
theorem ppmp_node_rmpppppmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts1 ppmp_node_rmpppppmpEndSignData2 = some ppmp_node_rmpppppmpEndFacts2 := by
  decide +kernel

def ppmp_node_rmpppppmpEndSignData3 : List SignStep := (ppmp_node_rmpppppmpEnd.signs.drop 16).take 6
def ppmp_node_rmpppppmpEndFacts3 : List SFact := ppmp_node_rmpppppmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppppmpEndFacts2
theorem ppmp_node_rmpppppmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts2 ppmp_node_rmpppppmpEndSignData3 = some ppmp_node_rmpppppmpEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmpppppmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts0 ppmp_node_rmpppppmpEnd.signs = some ppmp_node_rmpppppmpEndFacts3 := by
  let chunks := ppmp_node_rmpppppmpEndSignData1 ++ (ppmp_node_rmpppppmpEndSignData2 ++ (ppmp_node_rmpppppmpEndSignData3))
  have hSteps : chunks = ppmp_node_rmpppppmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts0 steps = some ppmp_node_rmpppppmpEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmpppppmpEndSigns1_checked (replaySigns_compose ppmp_node_rmpppppmpEndSigns2_checked (ppmp_node_rmpppppmpEndSigns3_checked)))

theorem ppmp_node_rmpppppmpEndSeeds0_checked :
    (listSlice ppmp_node_rmpppppmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmpEndSeeds1_checked :
    (listSlice ppmp_node_rmpppppmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmpEndSeeds2_checked :
    (listSlice ppmp_node_rmpppppmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmpEndSeeds3_checked :
    (listSlice ppmp_node_rmpppppmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmpEndSeeds4_checked :
    (listSlice ppmp_node_rmpppppmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmpEndSeeds5_checked :
    (listSlice ppmp_node_rmpppppmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmpEndSeeds6_checked :
    (listSlice ppmp_node_rmpppppmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmpEndSeeds7_checked :
    (listSlice ppmp_node_rmpppppmpEnd.area.seeds (56,1)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmpEndSeeds_checked : ppmp_node_rmpppppmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppppmpEndSeeds0_checked, ppmp_node_rmpppppmpEndSeeds1_checked, ppmp_node_rmpppppmpEndSeeds2_checked, ppmp_node_rmpppppmpEndSeeds3_checked, ppmp_node_rmpppppmpEndSeeds4_checked, ppmp_node_rmpppppmpEndSeeds5_checked, ppmp_node_rmpppppmpEndSeeds6_checked, ppmp_node_rmpppppmpEndSeeds7_checked]

def ppmp_node_rmpppppmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (83313) 200000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨19, true, ((mkRat (32112079407) 200000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (207639) 500000))⟩,
    ⟨34, true, ((mkRat (95006783799) 100000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (518479897677) 1000000000000))⟩,
    ⟨46, true, ((mkRat (1405240843) 12500000000))⟩,
    ⟨49, true, ((mkRat (2397905281) 12500000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (3038575849) 20000000000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (2629611641) 12500000000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (19330306091) 100000000000))⟩,
    ⟨17, false, ((mkRat (866791) 1000000))⟩,
    ⟨18, false, ((mkRat (704374302793) 1000000000000))⟩,
    ⟨24, false, ((mkRat (429221) 500000))⟩,
    ⟨38, false, ((mkRat (47219253577) 50000000000))⟩,
    ⟨39, false, ((mkRat (82641281069) 100000000000))⟩,
    ⟨47, false, ((mkRat (12098449729) 12500000000))⟩,
    ⟨48, false, ((mkRat (368745498709) 500000000000))⟩,
    ⟨124, false, ((mkRat (14843581723) 25000000000))⟩,
    ⟨128, false, ((mkRat (167871081653) 200000000000))⟩,
    ⟨134, false, ((mkRat (2608733631) 4000000000))⟩,
    ⟨137, false, ((mkRat (248083) 500000))⟩,
    ⟨138, false, ((mkRat (33357854213) 40000000000))⟩,
    ⟨178, false, ((mkRat (135716192791) 200000000000))⟩,
    ⟨234, false, ((mkRat (163421548703) 250000000000))⟩,
    ⟨248, false, ((mkRat (705357) 1000000))⟩,
    ⟨348, false, ((mkRat (62897389047) 100000000000))⟩,
    ⟨478, false, ((mkRat (12352917141) 25000000000))⟩,
    ⟨18, true, ((mkRat (1083) 3125))⟩,
    ⟨48, true, ((mkRat (47229) 125000))⟩,
    ⟨268, false, ((mkRat (116839) 250000))⟩,
    ⟨368, false, ((mkRat (461947) 1000000))⟩,
    ⟨36, true, ((mkRat (10209) 100000))⟩,
    ⟨46, true, ((mkRat (33601) 250000))⟩,
    ⟨16, true, ((mkRat (178011) 1000000))⟩,
    ⟨126, true, ((mkRat (128221) 1000000))⟩,
    ⟨37, true, ((mkRat (148397) 1000000))⟩,
    ⟨347, true, ((mkRat (687) 5000))⟩,
    ⟨238, true, ((mkRat (79279) 500000))⟩,
    ⟨346, true, ((mkRat (135863) 1000000))⟩,
    ⟨146, true, ((mkRat (5529) 40000))⟩,
    ⟨389, true, ((mkRat (80043) 500000))⟩,
    ⟨278, true, ((mkRat (130439) 1000000))⟩,
    ⟨248, true, ((mkRat (18951) 62500))⟩,
    ⟨178, true, ((mkRat (64319) 200000))⟩,
    ⟨247, true, ((mkRat (41269) 200000))⟩,
    ⟨46, true, ((mkRat (252907) 1000000))⟩,
    ⟨26, true, ((mkRat (88767) 500000))⟩,
    ⟨268, true, ((mkRat (41439) 200000))⟩,
    ⟨134, true, ((mkRat (57827) 200000))⟩,
    ⟨346, true, ((mkRat (1257) 8000))⟩,
    ⟨349, true, ((mkRat (126689) 1000000))⟩,
    ⟨367, true, ((mkRat (27243) 250000))⟩,
    ⟨169, true, ((mkRat (6109) 50000))⟩,
    ⟨147, true, ((mkRat (187493) 1000000))⟩,
    ⟨367, true, ((mkRat (11399) 100000))⟩,
    ⟨179, true, ((mkRat (82043) 500000))⟩,
    ⟨349, true, ((mkRat (9131) 62500))⟩,
    ⟨49, true, ((mkRat (269751) 1000000))⟩,
    ⟨48, true, ((mkRat (455751) 1000000))⟩,
    ⟨124, true, ((mkRat (179723) 500000))⟩,
    ⟨134, true, ((mkRat (7767) 20000))⟩,
    ⟨137, true, ((mkRat (29999) 100000))⟩,
    ⟨168, true, ((mkRat (15409) 50000))⟩,
    ⟨178, true, ((mkRat (175043) 500000))⟩,
    ⟨348, true, ((mkRat (199591) 500000))⟩,
    ⟨469, true, ((mkRat (27991) 250000))⟩,
    ⟨346, true, ((mkRat (164903) 1000000))⟩,
    ⟨46, false, ((mkRat (524031) 1000000))⟩,
    ⟨368, true, ((mkRat (294389) 1000000))⟩,
    ⟨678, true, ((mkRat (7877) 40000))⟩,
    ⟨367, true, ((mkRat (28819) 200000))⟩,
    ⟨46, true, ((mkRat (75401) 250000))⟩,
    ⟨146, true, ((mkRat (153883) 1000000))⟩,
    ⟨168, false, ((mkRat (223279) 500000))⟩,
    ⟨368, false, ((mkRat (432767) 1000000))⟩,
    ⟨49, false, ((mkRat (520079) 1000000))⟩,
    ⟨169, false, ((mkRat (130279) 500000))⟩,
    ⟨249, false, ((mkRat (317337) 1000000))⟩,
    ⟨389, true, ((mkRat (205841) 1000000))⟩,
    ⟨789, true, ((mkRat (356) 3125))⟩,
    ⟨169, true, ((mkRat (9221) 62500))⟩,
    ⟨369, true, ((mkRat (177179) 1000000))⟩,
    ⟨24, true, ((mkRat (286069) 500000))⟩,
    ⟨134, true, ((mkRat (205893) 500000))⟩,
    ⟨137, true, ((mkRat (66019) 200000))⟩,
    ⟨138, true, ((mkRat (695569) 1000000))⟩,
    ⟨139, true, ((mkRat (83543) 200000))⟩,
    ⟨168, true, ((mkRat (10423) 31250))⟩,
    ⟨348, true, ((mkRat (444937) 1000000))⟩,
    ⟨468, true, ((mkRat (74491) 250000))⟩,
    ⟨126, true, ((mkRat (138157) 1000000))⟩,
    ⟨238, true, ((mkRat (39713) 250000))⟩,
    ⟨347, true, ((mkRat (222037) 1000000))⟩,
    ⟨346, true, ((mkRat (176837) 1000000))⟩,
    ⟨349, true, ((mkRat (153171) 1000000))⟩,
    ⟨146, true, ((mkRat (626) 3125))⟩,
    ⟨389, true, ((mkRat (212333) 1000000))⟩,
    ⟨46, true, ((mkRat (33049) 100000))⟩,
    ⟨26, true, ((mkRat (8719) 40000))⟩,
    ⟨169, true, ((mkRat (84129) 500000))⟩,
    ⟨149, true, ((mkRat (48031) 500000))⟩,
    ⟨349, true, ((mkRat (153733) 1000000))⟩,
    ⟨39, true, ((mkRat (583721) 1000000))⟩,
    ⟨139, true, ((mkRat (438437) 1000000))⟩,
    ⟨138, true, ((mkRat (74377) 100000))⟩,
    ⟨189, false, ((mkRat (183177) 1000000))⟩,
    ⟨139, false, ((mkRat (264307) 500000))⟩,
    ⟨168, true, ((mkRat (177129) 500000))⟩,
    ⟨348, true, ((mkRat (229533) 500000))⟩,
    ⟨239, true, ((mkRat (145111) 1000000))⟩,
    ⟨369, true, ((mkRat (194817) 1000000))⟩,
    ⟨368, true, ((mkRat (12813) 40000))⟩,
    ⟨368, false, ((mkRat (386689) 1000000))⟩,
    ⟨168, false, ((mkRat (412111) 1000000))⟩,
    ⟨369, false, ((mkRat (23897) 125000))⟩]
theorem ppmp_node_rmpppppmpEndRecords_eq : ppmp_node_rmpppppmpEndRecords = ppmp_node_rmpppppmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmpppppmpEndArea0_checked :
    ppmp_node_rmpppppmpEnd.area.checkSlice .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 ppmp_node_rmpppppmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmpEndArea1_checked :
    ppmp_node_rmpppppmpEnd.area.checkSlice .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 ppmp_node_rmpppppmpEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmpEndArea2_checked :
    ppmp_node_rmpppppmpEnd.area.checkSlice .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 ppmp_node_rmpppppmpEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmpEndArea3_checked :
    ppmp_node_rmpppppmpEnd.area.checkSlice .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 ppmp_node_rmpppppmpEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmpEndArea4_checked :
    ppmp_node_rmpppppmpEnd.area.checkSlice .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 ppmp_node_rmpppppmpEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmpEndArea5_checked :
    ppmp_node_rmpppppmpEnd.area.checkSlice .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 ppmp_node_rmpppppmpEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmpEndArea6_checked :
    ppmp_node_rmpppppmpEnd.area.checkSlice .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 ppmp_node_rmpppppmpEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmpEndArea7_checked :
    ppmp_node_rmpppppmpEnd.area.checkSlice .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 ppmp_node_rmpppppmpEndRecords (84,4) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmpEndArea_checked :
    ppmp_node_rmpppppmpEnd.area.check .ppmp ppmp_node_rmpppppmpEndInput ppmp_node_rmpppppmpEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmpppppmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 4)] ppmp_node_rmpppppmpEndRecords_eq (by decide +kernel) ppmp_node_rmpppppmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppppmpEndArea0_checked, ppmp_node_rmpppppmpEndArea1_checked, ppmp_node_rmpppppmpEndArea2_checked, ppmp_node_rmpppppmpEndArea3_checked, ppmp_node_rmpppppmpEndArea4_checked, ppmp_node_rmpppppmpEndArea5_checked, ppmp_node_rmpppppmpEndArea6_checked, ppmp_node_rmpppppmpEndArea7_checked]

theorem ppmp_node_rmpppppmpEnd_checked : ppmp_node_rmpppppmpEnd.check .ppmp ppmp_node_rmpppppmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmpppppmpEndSigns_checked ppmp_node_rmpppppmpEndArea_checked
  rw [← ppmp_node_rmpppppmpEndRecords_eq]
  decide +kernel

def ppmp_node_rmpppppmp : Branch :=
  .area ppmp_node_rmpppppmpEnd

theorem ppmp_node_rmpppppmp_checked : ppmp_node_rmpppppmp.check .ppmp [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmpppppmpEnd.check .ppmp ppmp_node_rmpppppmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmpppppmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
