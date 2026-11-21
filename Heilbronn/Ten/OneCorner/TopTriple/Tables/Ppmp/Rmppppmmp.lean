module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppppmmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppppmmpEnd : AreaLeaf :=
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
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 8, 9), [], 2, ((2, 6, 9), true)⟩ 0 2 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .capacity ⟨(1, 7, 8), [6], 9, ((1, 8, 9), true)⟩ true ((mkRat (135716192791) 200000000000)),
    .plucker ⟨1, 0, 6, 8, 9⟩ ((1, 6, 9), true)],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (17299028007) 100000000000))),
    (.floor (0, 1, 3) false, ((mkRat (83313) 200000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (2149225461) 6250000000))),
    (.floor (0, 1, 9) false, ((mkRat (32112079407) 200000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (207639) 500000))),
    (.floor (0, 2, 7) true, ((mkRat (1554593193) 12500000000))),
    (.floor (0, 2, 8) true, ((mkRat (145435961853) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (95006783799) 100000000000))),
    (.floor (0, 3, 8) true, ((mkRat (518479897677) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (8633803343) 12500000000))),
    (.floor (0, 4, 9) false, ((mkRat (2397905281) 12500000000))),
    (.floor (1, 2, 7) true, ((mkRat (114267924101) 500000000000))),
    (.floor (1, 2, 8) true, ((mkRat (151173738073) 500000000000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 7) false [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (49419208243) 50000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47219253577) 50000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (82641281069) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (12098449729) 12500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (368745498709) 500000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (18818018207) 25000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (2608733631) 4000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (12190922517) 20000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (443663958713) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (163421548703) 250000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (7175969077) 12500000000))),
    (.cap (2, 3, 9) true .box, ((mkRat (514308555683) 1000000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (705357) 1000000))),
    (.cap (2, 7, 8) true .box, ((mkRat (1735263481) 3125000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (62897389047) 100000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (12352917141) 25000000000)))], #[⟨.relation (.fan (1, 4, 8) 9), [51, 42, 21], ⟨areaIndex (1, 4, 9), false, ((mkRat (4026) 15625))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [52, 22, 31], ⟨areaIndex (2, 4, 6), false, ((mkRat (467687) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [58, 41, 42], ⟨areaIndex (7, 8, 9), false, ((mkRat (308117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 8⟩), [25, 28, 26, 27, 56], ⟨areaIndex (2, 4, 6), true, ((mkRat (46727) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [31, 1, 15, 9, 49], ⟨areaIndex (0, 3, 6), true, ((mkRat (194879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 9, 32, 5, 52], ⟨areaIndex (0, 3, 7), true, ((mkRat (148397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 9, 34, 5, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (82803) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [33, 63, 31, 10, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (20759) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [33, 64, 37, 9, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (687) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [26, 2, 17, 6, 47], ⟨areaIndex (1, 2, 4), true, ((mkRat (96143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [33, 2, 17, 9, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (197301) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [33, 2, 17, 9, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (446217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [67, 70, 40, 9, 46], ⟨areaIndex (3, 4, 8), true, ((mkRat (337211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [67, 12, 41, 9, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (118521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 6, 8⟩), [62, 17, 39, 68, 55], ⟨areaIndex (1, 4, 6), true, ((mkRat (56511) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 6, 7, 8⟩), [67, 39, 31, 40, 57], ⟨areaIndex (4, 6, 7), true, ((mkRat (511) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 9⟩), [38, 3, 20, 64, 48], ⟨areaIndex (1, 3, 7), true, ((mkRat (9749) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 6⟩), [74, 3, 18, 11, 50], ⟨areaIndex (0, 6, 7), true, ((mkRat (81519) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 6⟩), [28, 70, 39, 8, 55], ⟨areaIndex (0, 6, 8), true, ((mkRat (34777) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [72, 21, 42, 16, 59], ⟨areaIndex (3, 8, 9), true, ((mkRat (143479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [41, 21, 42, 20, 61], ⟨areaIndex (1, 4, 9), true, ((mkRat (56141) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [41, 21, 42, 20, 59], ⟨areaIndex (7, 8, 9), true, ((mkRat (134267) 1000000))⟩⟩,
    ⟨.relation (.six 0 1 2 3 6 9), [22, 4, 36, 0, 29, 1, 54], ⟨areaIndex (0, 1, 6), true, ((mkRat (135639) 1000000))⟩⟩,
    ⟨.relation (.six 0 2 1 4 6 7), [73, 7, 74, 0, 18, 6, 50], ⟨areaIndex (0, 2, 6), true, ((mkRat (3607) 31250))⟩⟩,
    ⟨.relation (.six 0 3 1 4 6 7), [73, 64, 74, 1, 18, 9, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (242313) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [39, 5, 28, 9, 26, 83, 44], ⟨areaIndex (2, 4, 6), true, ((mkRat (192621) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 2 3 6 8), [22, 70, 66, 6, 28, 9, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (1883) 6250))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [39, 7, 28, 11, 26, 76, 60], ⟨areaIndex (0, 7, 8), true, ((mkRat (308799) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [31, 86, 39, 64, 71, 76, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (129251) 1000000))⟩⟩,
    ⟨.relation (.six 1 4 0 3 6 8), [83, 17, 87, 2, 77, 69, 44], ⟨areaIndex (1, 4, 6), true, ((mkRat (15697) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [9, 18, 67, 81, 64, 88, 46], ⟨areaIndex (1, 3, 6), true, ((mkRat (134611) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 6), [9, 18, 31, 3, 85, 75, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (122803) 500000))⟩⟩,
    ⟨.relation (.six 1 7 2 3 4 6), [65, 18, 31, 13, 84, 75, 50], ⟨areaIndex (2, 3, 6), true, ((mkRat (116209) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 4 6), [9, 28, 31, 8, 90, 26, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (160197) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 6), [69, 28, 31, 14, 89, 26, 53], ⟨areaIndex (1, 4, 6), true, ((mkRat (7133) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [81, 67, 18, 9, 3, 31, 49], ⟨areaIndex (0, 6, 7), true, ((mkRat (213089) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [82, 71, 28, 9, 8, 31, 52], ⟨areaIndex (0, 6, 8), true, ((mkRat (236091) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [94, 71, 86, 31, 95, 67, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (8411) 62500))⟩⟩,
    ⟨.relation (.six 3 6 1 4 7 8), [40, 89, 19, 31, 17, 35, 50], ⟨areaIndex (3, 6, 8), true, ((mkRat (146749) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 2 3 7 8), [23, 39, 37, 84, 30, 31, 53], ⟨areaIndex (4, 6, 7), true, ((mkRat (121599) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [1, 98, 9, 18, 2, 35, 49], ⟨areaIndex (0, 6, 7), true, ((mkRat (226407) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 39, 9, 28, 6, 97, 52], ⟨areaIndex (0, 6, 8), true, ((mkRat (268087) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 42, 9, 21, 2, 78, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (107669) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 80, 67, 101, 64, 42, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (1413) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [72, 9, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (3784) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [97, 90, 100], ⟨areaIndex (0, 3, 8), true, ((mkRat (330221) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [42, 103, 101], ⟨areaIndex (0, 4, 8), true, ((mkRat (275257) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [99, 100, 96], ⟨areaIndex (0, 7, 8), true, ((mkRat (62907) 100000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [48, 101, 61], ⟨areaIndex (0, 7, 8), false, ((mkRat (1691) 2000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [98, 93, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (98231) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [42, 79, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (149141) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [91, 84, 31], ⟨areaIndex (2, 3, 4), true, ((mkRat (40183) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [72, 102, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (194073) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [41, 42, 80], ⟨areaIndex (4, 7, 8), true, ((mkRat (320267) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 6, 3, 7, 8) true)) ⟨areaIndex (4, 6, 8), areaIndex (4, 7, 8), areaIndex (4, 6, 7), (mkRat (1023) 1000)⟩, [39, 58], ⟨areaIndex (4, 6, 7), true, ((mkRat (1803) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [43, 31, 92, 90, 104, 111], ⟨areaIndex (3, 6, 8), true, ((mkRat (79297) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [43, 31, 92, 90, 106, 37, 112], ⟨areaIndex (6, 7, 8), true, ((mkRat (99957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [44, 114, 100, 90, 9, 105], ⟨areaIndex (0, 4, 6), true, ((mkRat (51609) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [46, 113, 99, 116, 5, 110, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (165241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 1, 4, true⟩, [107, 115, 100, 99, 2, 108, 109], ⟨areaIndex (1, 4, 6), true, ((mkRat (60767) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [50, 113, 18, 118, 1, 9, 64], ⟨areaIndex (0, 3, 6), true, ((mkRat (334167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [53, 114, 28, 117, 6, 9, 105], ⟨areaIndex (0, 4, 6), true, ((mkRat (540839) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [31, 119, 120], ⟨areaIndex (0, 3, 4), true, ((mkRat (484003) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [43, 31, 120], ⟨areaIndex (0, 3, 6), false, ((mkRat (177273) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [119, 2, 120, 1, 43], ⟨areaIndex (0, 1, 6), true, ((mkRat (51877) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [122, 46, 64, 120, 121], ⟨areaIndex (0, 6, 7), false, ((mkRat (271587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [49, 122, 31, 1, 121], ⟨areaIndex (1, 3, 6), false, ((mkRat (198851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 7⟩), [35, 123, 18, 119, 124], ⟨areaIndex (1, 3, 6), true, ((mkRat (203251) 1000000))⟩⟩]⟩, .interval 126 125⟩

def ppmp_node_rmppppmmpEndInput : Box := [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]

def ppmp_node_rmppppmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmppppmmpEndSignData1 : List SignStep := (ppmp_node_rmppppmmpEnd.signs.drop 0).take 8
def ppmp_node_rmppppmmpEndFacts1 : List SFact := ppmp_node_rmppppmmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppmmpEndFacts0
theorem ppmp_node_rmppppmmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts0 ppmp_node_rmppppmmpEndSignData1 = some ppmp_node_rmppppmmpEndFacts1 := by
  decide +kernel

def ppmp_node_rmppppmmpEndSignData2 : List SignStep := (ppmp_node_rmppppmmpEnd.signs.drop 8).take 8
def ppmp_node_rmppppmmpEndFacts2 : List SFact := ppmp_node_rmppppmmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppmmpEndFacts1
theorem ppmp_node_rmppppmmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts1 ppmp_node_rmppppmmpEndSignData2 = some ppmp_node_rmppppmmpEndFacts2 := by
  decide +kernel

def ppmp_node_rmppppmmpEndSignData3 : List SignStep := (ppmp_node_rmppppmmpEnd.signs.drop 16).take 6
def ppmp_node_rmppppmmpEndFacts3 : List SFact := ppmp_node_rmppppmmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppmmpEndFacts2
theorem ppmp_node_rmppppmmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts2 ppmp_node_rmppppmmpEndSignData3 = some ppmp_node_rmppppmmpEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmppppmmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts0 ppmp_node_rmppppmmpEnd.signs = some ppmp_node_rmppppmmpEndFacts3 := by
  let chunks := ppmp_node_rmppppmmpEndSignData1 ++ (ppmp_node_rmppppmmpEndSignData2 ++ (ppmp_node_rmppppmmpEndSignData3))
  have hSteps : chunks = ppmp_node_rmppppmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts0 steps = some ppmp_node_rmppppmmpEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmppppmmpEndSigns1_checked (replaySigns_compose ppmp_node_rmppppmmpEndSigns2_checked (ppmp_node_rmppppmmpEndSigns3_checked)))

theorem ppmp_node_rmppppmmpEndSeeds0_checked :
    (listSlice ppmp_node_rmppppmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmpEndSeeds1_checked :
    (listSlice ppmp_node_rmppppmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmpEndSeeds2_checked :
    (listSlice ppmp_node_rmppppmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmpEndSeeds3_checked :
    (listSlice ppmp_node_rmppppmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmpEndSeeds4_checked :
    (listSlice ppmp_node_rmppppmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmpEndSeeds5_checked :
    (listSlice ppmp_node_rmppppmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmpEndSeeds6_checked :
    (listSlice ppmp_node_rmppppmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmpEndSeeds7_checked :
    (listSlice ppmp_node_rmppppmmpEnd.area.seeds (56,3)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmpEndSeeds_checked : ppmp_node_rmppppmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppppmmpEndSeeds0_checked, ppmp_node_rmppppmmpEndSeeds1_checked, ppmp_node_rmppppmmpEndSeeds2_checked, ppmp_node_rmppppmmpEndSeeds3_checked, ppmp_node_rmppppmmpEndSeeds4_checked, ppmp_node_rmppppmmpEndSeeds5_checked, ppmp_node_rmppppmmpEndSeeds6_checked, ppmp_node_rmppppmmpEndSeeds7_checked]

def ppmp_node_rmppppmmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (17299028007) 100000000000))⟩,
    ⟨13, true, ((mkRat (83313) 200000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (2149225461) 6250000000))⟩,
    ⟨19, true, ((mkRat (32112079407) 200000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (207639) 500000))⟩,
    ⟨27, true, ((mkRat (1554593193) 12500000000))⟩,
    ⟨28, true, ((mkRat (145435961853) 500000000000))⟩,
    ⟨34, true, ((mkRat (95006783799) 100000000000))⟩,
    ⟨38, true, ((mkRat (518479897677) 1000000000000))⟩,
    ⟨47, true, ((mkRat (8633803343) 12500000000))⟩,
    ⟨49, true, ((mkRat (2397905281) 12500000000))⟩,
    ⟨127, true, ((mkRat (114267924101) 500000000000))⟩,
    ⟨128, true, ((mkRat (151173738073) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨247, true, ((mkRat (279) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (49419208243) 50000000000))⟩,
    ⟨38, false, ((mkRat (47219253577) 50000000000))⟩,
    ⟨39, false, ((mkRat (82641281069) 100000000000))⟩,
    ⟨47, false, ((mkRat (12098449729) 12500000000))⟩,
    ⟨48, false, ((mkRat (368745498709) 500000000000))⟩,
    ⟨79, false, ((mkRat (18818018207) 25000000000))⟩,
    ⟨134, false, ((mkRat (2608733631) 4000000000))⟩,
    ⟨147, false, ((mkRat (12190922517) 20000000000))⟩,
    ⟨148, false, ((mkRat (443663958713) 1000000000000))⟩,
    ⟨234, false, ((mkRat (163421548703) 250000000000))⟩,
    ⟨238, false, ((mkRat (7175969077) 12500000000))⟩,
    ⟨239, false, ((mkRat (514308555683) 1000000000000))⟩,
    ⟨248, false, ((mkRat (705357) 1000000))⟩,
    ⟨278, false, ((mkRat (1735263481) 3125000000))⟩,
    ⟨348, false, ((mkRat (62897389047) 100000000000))⟩,
    ⟨478, false, ((mkRat (12352917141) 25000000000))⟩,
    ⟨149, false, ((mkRat (4026) 15625))⟩,
    ⟨246, false, ((mkRat (467687) 1000000))⟩,
    ⟨789, false, ((mkRat (308117) 1000000))⟩,
    ⟨246, true, ((mkRat (46727) 500000))⟩,
    ⟨36, true, ((mkRat (194879) 1000000))⟩,
    ⟨37, true, ((mkRat (148397) 1000000))⟩,
    ⟨234, true, ((mkRat (82803) 250000))⟩,
    ⟨368, true, ((mkRat (20759) 200000))⟩,
    ⟨347, true, ((mkRat (687) 5000))⟩,
    ⟨124, true, ((mkRat (96143) 500000))⟩,
    ⟨134, true, ((mkRat (197301) 500000))⟩,
    ⟨48, true, ((mkRat (446217) 1000000))⟩,
    ⟨348, true, ((mkRat (337211) 1000000))⟩,
    ⟨349, true, ((mkRat (118521) 1000000))⟩,
    ⟨146, true, ((mkRat (56511) 500000))⟩,
    ⟨467, true, ((mkRat (511) 5000))⟩,
    ⟨137, true, ((mkRat (9749) 100000))⟩,
    ⟨67, true, ((mkRat (81519) 500000))⟩,
    ⟨68, true, ((mkRat (34777) 200000))⟩,
    ⟨389, true, ((mkRat (143479) 1000000))⟩,
    ⟨149, true, ((mkRat (56141) 500000))⟩,
    ⟨789, true, ((mkRat (134267) 1000000))⟩,
    ⟨16, true, ((mkRat (135639) 1000000))⟩,
    ⟨26, true, ((mkRat (3607) 31250))⟩,
    ⟨36, true, ((mkRat (242313) 1000000))⟩,
    ⟨246, true, ((mkRat (192621) 1000000))⟩,
    ⟨46, true, ((mkRat (1883) 6250))⟩,
    ⟨78, true, ((mkRat (308799) 1000000))⟩,
    ⟨368, true, ((mkRat (129251) 1000000))⟩,
    ⟨146, true, ((mkRat (15697) 100000))⟩,
    ⟨136, true, ((mkRat (134611) 1000000))⟩,
    ⟨36, true, ((mkRat (122803) 500000))⟩,
    ⟨236, true, ((mkRat (116209) 1000000))⟩,
    ⟨46, true, ((mkRat (160197) 500000))⟩,
    ⟨146, true, ((mkRat (7133) 40000))⟩,
    ⟨67, true, ((mkRat (213089) 1000000))⟩,
    ⟨68, true, ((mkRat (236091) 1000000))⟩,
    ⟨678, true, ((mkRat (8411) 62500))⟩,
    ⟨368, true, ((mkRat (146749) 1000000))⟩,
    ⟨467, true, ((mkRat (121599) 1000000))⟩,
    ⟨67, true, ((mkRat (226407) 1000000))⟩,
    ⟨68, true, ((mkRat (268087) 1000000))⟩,
    ⟨89, true, ((mkRat (107669) 500000))⟩,
    ⟨389, true, ((mkRat (1413) 8000))⟩,
    ⟨49, true, ((mkRat (3784) 15625))⟩,
    ⟨38, true, ((mkRat (330221) 500000))⟩,
    ⟨48, true, ((mkRat (275257) 500000))⟩,
    ⟨78, true, ((mkRat (62907) 100000))⟩,
    ⟨78, false, ((mkRat (1691) 2000))⟩,
    ⟨147, true, ((mkRat (98231) 250000))⟩,
    ⟨148, true, ((mkRat (149141) 500000))⟩,
    ⟨234, true, ((mkRat (40183) 100000))⟩,
    ⟨348, true, ((mkRat (194073) 500000))⟩,
    ⟨478, true, ((mkRat (320267) 1000000))⟩,
    ⟨467, true, ((mkRat (1803) 12500))⟩,
    ⟨368, true, ((mkRat (79297) 500000))⟩,
    ⟨678, true, ((mkRat (99957) 500000))⟩,
    ⟨46, true, ((mkRat (51609) 125000))⟩,
    ⟨236, true, ((mkRat (165241) 1000000))⟩,
    ⟨146, true, ((mkRat (60767) 250000))⟩,
    ⟨36, true, ((mkRat (334167) 1000000))⟩,
    ⟨46, true, ((mkRat (540839) 1000000))⟩,
    ⟨34, true, ((mkRat (484003) 500000))⟩,
    ⟨36, false, ((mkRat (177273) 500000))⟩,
    ⟨16, true, ((mkRat (51877) 200000))⟩,
    ⟨67, false, ((mkRat (271587) 1000000))⟩,
    ⟨136, false, ((mkRat (198851) 1000000))⟩,
    ⟨136, true, ((mkRat (203251) 1000000))⟩]
theorem ppmp_node_rmppppmmpEndRecords_eq : ppmp_node_rmppppmmpEndRecords = ppmp_node_rmppppmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppppmmpEndArea0_checked :
    ppmp_node_rmppppmmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts3 ppmp_node_rmppppmmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmpEndArea1_checked :
    ppmp_node_rmppppmmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts3 ppmp_node_rmppppmmpEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmpEndArea2_checked :
    ppmp_node_rmppppmmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts3 ppmp_node_rmppppmmpEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmpEndArea3_checked :
    ppmp_node_rmppppmmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts3 ppmp_node_rmppppmmpEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmpEndArea4_checked :
    ppmp_node_rmppppmmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts3 ppmp_node_rmppppmmpEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmpEndArea5_checked :
    ppmp_node_rmppppmmpEnd.area.checkSlice .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts3 ppmp_node_rmppppmmpEndRecords (60,8) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmpEndArea_checked :
    ppmp_node_rmppppmmpEnd.area.check .ppmp ppmp_node_rmppppmmpEndInput ppmp_node_rmppppmmpEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppppmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 8)] ppmp_node_rmppppmmpEndRecords_eq (by decide +kernel) ppmp_node_rmppppmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppppmmpEndArea0_checked, ppmp_node_rmppppmmpEndArea1_checked, ppmp_node_rmppppmmpEndArea2_checked, ppmp_node_rmppppmmpEndArea3_checked, ppmp_node_rmppppmmpEndArea4_checked, ppmp_node_rmppppmmpEndArea5_checked]

theorem ppmp_node_rmppppmmpEnd_checked : ppmp_node_rmppppmmpEnd.check .ppmp ppmp_node_rmppppmmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmppppmmpEndSigns_checked ppmp_node_rmppppmmpEndArea_checked
  rw [← ppmp_node_rmppppmmpEndRecords_eq]
  decide +kernel

def ppmp_node_rmppppmmp : Branch :=
  .area ppmp_node_rmppppmmpEnd

theorem ppmp_node_rmppppmmp_checked : ppmp_node_rmppppmmp.check .ppmp [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))] (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmppppmmpEnd.check .ppmp ppmp_node_rmppppmmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmppppmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
