module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppppppp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmpppppppEnd : AreaLeaf :=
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
    .support ⟨(6, 8, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (17299028007) 100000000000))),
    (.floor (0, 1, 3) false, ((mkRat (83313) 200000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (2149225461) 6250000000))),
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
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 8) true, ((mkRat (151173738073) 500000000000))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (2629611641) 12500000000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (19330306091) 100000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (429221) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (49419208243) 50000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (1609569287) 3125000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47219253577) 50000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (82641281069) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (12098449729) 12500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (368745498709) 500000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (14843581723) 25000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (167871081653) 200000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (2608733631) 4000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (248083) 500000))),
    (.cap (1, 3, 8) true .box, ((mkRat (33357854213) 40000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (12190922517) 20000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (443663958713) 1000000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (135716192791) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (163421548703) 250000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (705357) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (110736064461) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (62897389047) 100000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (12352917141) 25000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [40, 11, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (47229) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [52, 20, 25], ⟨areaIndex (3, 6, 7), false, ((mkRat (155083) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [55, 40, 26], ⟨areaIndex (1, 4, 9), false, ((mkRat (4026) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 12, 7, 9, 47], ⟨areaIndex (0, 3, 6), true, ((mkRat (10209) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [6, 13, 65, 62, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (33601) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [22, 2, 24, 1, 51], ⟨areaIndex (0, 1, 8), true, ((mkRat (54497) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [20, 3, 25, 1, 52], ⟨areaIndex (0, 1, 6), true, ((mkRat (71267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [33, 1, 20, 6, 51], ⟨areaIndex (0, 3, 6), true, ((mkRat (194879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [29, 6, 34, 4, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (148397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [29, 8, 36, 4, 44], ⟨areaIndex (2, 3, 8), true, ((mkRat (110409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [35, 70, 36, 6, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (687) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [35, 2, 24, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (197301) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [35, 2, 24, 6, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (446217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [38, 2, 24, 10, 48], ⟨areaIndex (1, 4, 7), true, ((mkRat (148241) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [27, 66, 30, 6, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (135863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [27, 10, 72, 5, 43], ⟨areaIndex (2, 4, 7), true, ((mkRat (10237) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [72, 74, 38, 6, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (337211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [72, 11, 39, 6, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (118521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [79, 24, 40, 73, 60], ⟨areaIndex (1, 4, 9), true, ((mkRat (110919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [36, 75, 38, 21, 56], ⟨areaIndex (3, 4, 7), true, ((mkRat (9709) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [36, 75, 38, 21, 59], ⟨areaIndex (1, 7, 8), true, ((mkRat (7437) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [29, 38, 77, 36, 59], ⟨areaIndex (2, 7, 8), true, ((mkRat (20313) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [36, 74, 38, 8, 60], ⟨areaIndex (0, 7, 8), true, ((mkRat (73991) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [38, 26, 40, 82, 55], ⟨areaIndex (7, 8, 9), true, ((mkRat (108369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [32, 26, 40, 19, 64], ⟨areaIndex (2, 8, 9), true, ((mkRat (134267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [79, 26, 40, 23, 64], ⟨areaIndex (3, 8, 9), true, ((mkRat (143479) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [20, 10, 25, 6, 63, 41, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (186703) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [21, 74, 36, 2, 82, 6, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (371167) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [73, 13, 76, 67, 20, 74, 45], ⟨areaIndex (1, 4, 6), true, ((mkRat (114161) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [5, 20, 30, 1, 88, 15, 51], ⟨areaIndex (0, 2, 6), true, ((mkRat (2533) 15625))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [37, 1, 13, 73, 74, 20, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (233129) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 8), [30, 89, 37, 15, 31, 20, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (78853) 500000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [38, 20, 36, 90, 78, 25, 59], ⟨areaIndex (1, 6, 8), true, ((mkRat (153347) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 1 3 6 7), [20, 77, 25, 27, 21, 30, 49], ⟨areaIndex (3, 6, 7), true, ((mkRat (1359) 12500))⟩⟩,
    ⟨.relation (.six 2 4 1 3 6 8), [20, 31, 94, 27, 89, 30, 49], ⟨areaIndex (3, 6, 8), true, ((mkRat (15617) 100000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [81, 91, 10, 28, 70, 30, 43], ⟨areaIndex (2, 6, 7), true, ((mkRat (6527) 62500))⟩⟩,
    ⟨.relation (.six 4 9 1 2 7 8), [17, 40, 83, 80, 18, 39, 56], ⟨areaIndex (2, 4, 9), true, ((mkRat (3851) 40000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 37, 73, 13, 2, 96, 43], ⟨areaIndex (1, 6, 8), true, ((mkRat (169411) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 6), [76, 84, 92, 36, 69, 38, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (117629) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 40, 6, 26, 2, 87, 51], ⟨areaIndex (0, 8, 9), true, ((mkRat (107669) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 85, 81, 101, 70, 40, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (31039) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [75, 47, 41], ⟨areaIndex (0, 1, 7), false, ((mkRat (432349) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [30, 91, 92], ⟨areaIndex (0, 2, 4), true, ((mkRat (488241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [78, 6, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (549787) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [79, 6, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (3784) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 106, 101], ⟨areaIndex (0, 4, 8), true, ((mkRat (275257) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 100], ⟨areaIndex (0, 7, 8), true, ((mkRat (303629) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [97, 16, 25], ⟨areaIndex (1, 2, 7), true, ((mkRat (4538) 15625))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [93, 16, 99], ⟨areaIndex (1, 2, 8), true, ((mkRat (420117) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [95, 20, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (921) 3125))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [40, 80, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (296919) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [98, 86, 40], ⟨areaIndex (2, 4, 8), true, ((mkRat (161771) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [79, 102, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (91679) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [39, 40, 85], ⟨areaIndex (4, 7, 8), true, ((mkRat (294369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [103, 25, 12, 68, 107, 112, 115], ⟨areaIndex (4, 6, 8), true, ((mkRat (20137) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [42, 30, 92, 91, 6, 27], ⟨areaIndex (3, 4, 6), true, ((mkRat (20007) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [42, 30, 92, 91, 105, 71, 114], ⟨areaIndex (3, 6, 8), true, ((mkRat (206411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [43, 117, 92, 69, 10, 81], ⟨areaIndex (4, 6, 7), true, ((mkRat (148491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [45, 118, 13, 69, 2, 73, 112], ⟨areaIndex (1, 4, 6), true, ((mkRat (8239) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [47, 119, 12, 92, 4, 27, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (104277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [48, 40, 101, 106, 6, 60], ⟨areaIndex (3, 4, 9), false, ((mkRat (1231) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [48, 40, 101, 106, 105, 114], ⟨areaIndex (3, 8, 9), true, ((mkRat (88203) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [48, 40, 101, 106, 108, 115], ⟨areaIndex (7, 8, 9), true, ((mkRat (1553) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [49, 30, 120, 16, 111, 29, 81], ⟨areaIndex (3, 6, 7), true, ((mkRat (134361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [51, 117, 120, 20, 0, 4, 104], ⟨areaIndex (0, 2, 6), true, ((mkRat (168991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 3, false⟩, [51, 117, 120, 20, 1, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (237709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 3, false⟩, [55, 40, 26, 80, 1, 6, 105], ⟨areaIndex (0, 3, 9), true, ((mkRat (561703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [55, 40, 26, 80, 2, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (204407) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 7, false⟩, [55, 40, 26, 80, 3, 10, 108], ⟨areaIndex (0, 7, 9), true, ((mkRat (393203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 8, false⟩, [55, 40, 26, 80, 110, 113], ⟨areaIndex (2, 8, 9), true, ((mkRat (38971) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [60, 40, 123, 79, 6, 107], ⟨areaIndex (0, 4, 9), true, ((mkRat (244213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [60, 40, 123, 79, 73, 112], ⟨areaIndex (1, 4, 9), true, ((mkRat (22859) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 4, true⟩, [61, 124, 40, 39, 77, 113], ⟨areaIndex (2, 4, 9), true, ((mkRat (9943) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 7, 8, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (110736064461) 250000000000))⟩, ⟨.seed (.cost (1, 3, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 7) false .box), ((mkRat (12190922517) 20000000000))⟩⟩) ⟨areaIndex (1, 3, 7), areaIndex (1, 3, 4), areaIndex (3, 4, 7), (mkRat (1156) 625)⟩, [111, 51], ⟨areaIndex (3, 4, 7), true, ((mkRat (190799) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [30, 126, 92], ⟨areaIndex (0, 2, 4), true, ((mkRat (6189) 12500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [40, 132, 101], ⟨areaIndex (0, 4, 8), true, ((mkRat (552551) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [30, 16, 120], ⟨areaIndex (1, 2, 4), true, ((mkRat (17539) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [117, 20, 120], ⟨areaIndex (1, 3, 4), true, ((mkRat (104459) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [125, 20, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (320361) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [40, 133, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (60059) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [134, 131, 40], ⟨areaIndex (2, 4, 8), true, ((mkRat (174157) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [79, 123, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (387927) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [39, 40, 124], ⟨areaIndex (4, 7, 8), true, ((mkRat (1939) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [29, 6, 135, 4, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (162311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [143, 140, 36, 139, 53], ⟨areaIndex (3, 4, 7), true, ((mkRat (97809) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [27, 36, 29, 143, 59], ⟨areaIndex (2, 3, 8), true, ((mkRat (125617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [143, 2, 141, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (435771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [144, 2, 141, 10, 48], ⟨areaIndex (1, 4, 7), true, ((mkRat (160183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [27, 10, 146, 136, 43], ⟨areaIndex (2, 4, 7), true, ((mkRat (245003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [146, 137, 144, 6, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (26013) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [146, 132, 39, 6, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (70323) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [152, 137, 40, 6, 60], ⟨areaIndex (0, 4, 9), true, ((mkRat (264033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [152, 141, 40, 148, 60], ⟨areaIndex (1, 4, 9), true, ((mkRat (65791) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [36, 149, 144, 140, 59], ⟨areaIndex (1, 7, 8), true, ((mkRat (58329) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [29, 144, 150, 36, 59], ⟨areaIndex (2, 7, 8), true, ((mkRat (58289) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [36, 137, 144, 105, 60], ⟨areaIndex (0, 7, 8), true, ((mkRat (352881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [152, 101, 40, 128, 129], ⟨areaIndex (3, 8, 9), true, ((mkRat (201863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [39, 101, 40, 130, 129], ⟨areaIndex (7, 8, 9), true, ((mkRat (27687) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [53, 47, 140, 137, 36, 2, 6], ⟨areaIndex (1, 7, 8), false, ((mkRat (163539) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [140, 137, 36, 2, 155, 6, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (239053) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [136, 20, 30, 1, 92, 15, 51], ⟨areaIndex (0, 2, 6), true, ((mkRat (23039) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [116, 1, 13, 148, 137, 20, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (271153) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 8), [30, 161, 116, 15, 142, 20, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (192901) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 7 8), [144, 15, 156, 148, 142, 140, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (251241) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [146, 16, 149, 121, 140, 30, 51], ⟨areaIndex (2, 6, 7), true, ((mkRat (78) 625))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [144, 127, 157, 117, 137, 125, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (42251) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [145, 40, 36, 153, 105, 39, 122], ⟨areaIndex (0, 7, 8), true, ((mkRat (14749) 40000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 7 8), [109, 40, 156, 154, 110, 39, 160], ⟨areaIndex (2, 4, 9), true, ((mkRat (62233) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [140, 40, 36, 154, 161, 39, 122], ⟨areaIndex (1, 7, 8), true, ((mkRat (175659) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 116, 148, 13, 2, 167, 43], ⟨areaIndex (1, 6, 8), true, ((mkRat (196671) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 40, 6, 26, 2, 158, 51], ⟨areaIndex (0, 8, 9), true, ((mkRat (13979) 62500))⟩⟩,
    ⟨.relation (.six 8 9 1 2 4 7), [138, 159, 165, 26, 109, 40, 54], ⟨areaIndex (2, 8, 9), true, ((mkRat (16231) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [149, 47, 41], ⟨areaIndex (0, 1, 7), false, ((mkRat (420407) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [30, 162, 163], ⟨areaIndex (0, 2, 4), true, ((mkRat (109693) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [146, 6, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (177809) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [151, 6, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (39299) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [152, 6, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (264301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [152, 6, 129], ⟨areaIndex (0, 3, 9), true, ((mkRat (681899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 178, 172], ⟨areaIndex (0, 4, 8), true, ((mkRat (116193) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [166, 16, 25], ⟨areaIndex (1, 2, 7), true, ((mkRat (777) 2500))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [164, 16, 171], ⟨areaIndex (1, 2, 8), true, ((mkRat (120643) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [40, 154, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (158791) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [169, 173, 40], ⟨areaIndex (2, 4, 8), true, ((mkRat (5934) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [152, 158, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (435509) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [39, 40, 159], ⟨areaIndex (4, 7, 8), true, ((mkRat (64887) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [174, 25, 12, 68, 180, 183, 186], ⟨areaIndex (4, 6, 8), true, ((mkRat (2783) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [42, 30, 163, 162, 6, 27], ⟨areaIndex (3, 4, 6), true, ((mkRat (84687) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [42, 30, 163, 162, 177, 147, 185], ⟨areaIndex (3, 6, 8), true, ((mkRat (246663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [45, 189, 13, 127, 2, 148, 183], ⟨areaIndex (1, 4, 6), true, ((mkRat (45821) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [48, 40, 172, 178, 6, 60], ⟨areaIndex (3, 4, 9), false, ((mkRat (239099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [48, 40, 172, 178, 177, 185], ⟨areaIndex (3, 8, 9), true, ((mkRat (211371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [48, 40, 172, 178, 168, 186], ⟨areaIndex (7, 8, 9), true, ((mkRat (144891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 3, 7, false⟩, [50, 164, 171, 16, 140, 29, 36], ⟨areaIndex (3, 6, 7), true, ((mkRat (36313) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 3, false⟩, [51, 188, 190, 20, 1, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (12183) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 8, false⟩, [55, 40, 26, 154, 182, 184], ⟨areaIndex (2, 8, 9), true, ((mkRat (180763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 7, false⟩, [55, 40, 26, 154, 140, 146, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (162169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [60, 40, 192, 152, 6, 180], ⟨areaIndex (0, 4, 9), true, ((mkRat (270387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [60, 40, 192, 152, 148, 183], ⟨areaIndex (1, 4, 9), true, ((mkRat (16931) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [40, 198, 172], ⟨areaIndex (0, 4, 8), true, ((mkRat (587051) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [188, 20, 190], ⟨areaIndex (1, 3, 4), true, ((mkRat (222829) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [194, 20, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (82813) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [40, 199, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (40181) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [169, 196, 40], ⟨areaIndex (2, 4, 8), true, ((mkRat (398229) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [152, 192, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (445017) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [39, 40, 193], ⟨areaIndex (4, 7, 8), true, ((mkRat (330891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [177, 2, 200, 1, 43], ⟨areaIndex (0, 1, 8), true, ((mkRat (306583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 9⟩), [29, 179, 197, 4, 44], ⟨areaIndex (2, 3, 9), true, ((mkRat (30481) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [205, 202, 36, 201, 53], ⟨areaIndex (3, 4, 7), true, ((mkRat (7077) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [27, 36, 29, 205, 59], ⟨areaIndex (2, 3, 8), true, ((mkRat (137603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [205, 2, 203, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (470221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [209, 200, 206, 6, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (462161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [209, 198, 39, 6, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (77277) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [213, 200, 40, 6, 60], ⟨areaIndex (0, 4, 9), true, ((mkRat (284729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [209, 203, 206, 211, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (45389) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [213, 203, 40, 211, 60], ⟨areaIndex (1, 4, 9), true, ((mkRat (74257) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [210, 206, 204, 36, 60], ⟨areaIndex (2, 7, 8), true, ((mkRat (16409) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [213, 172, 40, 179, 129], ⟨areaIndex (3, 8, 9), true, ((mkRat (749) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [197, 40, 218, 39, 191], ⟨areaIndex (7, 8, 9), true, ((mkRat (156303) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 6), [15, 163, 121, 2, 20, 175, 43], ⟨areaIndex (1, 2, 6), true, ((mkRat (51549) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [53, 47, 202, 200, 36, 2, 6], ⟨areaIndex (1, 7, 8), false, ((mkRat (635793) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [202, 200, 36, 2, 170, 6, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (277353) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [175, 20, 30, 1, 163, 15, 51], ⟨areaIndex (0, 2, 6), true, ((mkRat (200777) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [187, 1, 13, 211, 200, 20, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (36459) 125000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 8), [30, 222, 187, 15, 204, 20, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (8677) 40000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 7 8), [202, 225, 36, 220, 170, 121, 53], ⟨areaIndex (2, 6, 7), true, ((mkRat (141591) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [176, 40, 36, 214, 177, 39, 191], ⟨areaIndex (0, 7, 8), true, ((mkRat (2653) 6250))⟩⟩,
    ⟨.relation (.six 4 9 1 2 7 8), [181, 40, 217, 216, 182, 39, 221], ⟨areaIndex (2, 4, 9), true, ((mkRat (146713) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [202, 40, 36, 216, 222, 39, 191], ⟨areaIndex (1, 7, 8), true, ((mkRat (6287) 15625))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [29, 40, 36, 228, 210, 39, 191], ⟨areaIndex (2, 7, 8), true, ((mkRat (3669) 25000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 187, 211, 13, 2, 189, 43], ⟨areaIndex (1, 6, 8), true, ((mkRat (214069) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 40, 6, 26, 2, 218, 51], ⟨areaIndex (0, 8, 9), true, ((mkRat (3579) 15625))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 40, 27, 232, 175, 218, 43], ⟨areaIndex (2, 8, 9), true, ((mkRat (23813) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [215, 47, 41], ⟨areaIndex (0, 1, 7), false, ((mkRat (199517) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [30, 223, 224], ⟨areaIndex (0, 2, 4), true, ((mkRat (585449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [209, 6, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (41731) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [212, 6, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (674737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [213, 6, 129], ⟨areaIndex (0, 3, 9), true, ((mkRat (695807) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 214, 232], ⟨areaIndex (0, 4, 8), true, ((mkRat (121357) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [226, 220, 25], ⟨areaIndex (1, 2, 7), true, ((mkRat (337689) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [225, 220, 231], ⟨areaIndex (1, 2, 8), true, ((mkRat (133523) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [40, 216, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (167257) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [228, 233, 40], ⟨areaIndex (2, 4, 8), true, ((mkRat (430217) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [213, 218, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (243617) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [39, 40, 219], ⟨areaIndex (4, 7, 8), true, ((mkRat (342303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [234, 25, 12, 68, 239, 242, 245], ⟨areaIndex (4, 6, 8), true, ((mkRat (367633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [42, 30, 224, 223, 6, 27], ⟨areaIndex (3, 4, 6), true, ((mkRat (174403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [42, 30, 224, 223, 237, 210, 244], ⟨areaIndex (3, 6, 8), true, ((mkRat (277567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [42, 30, 224, 223, 238, 208, 213], ⟨areaIndex (3, 6, 9), true, ((mkRat (211777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [45, 248, 13, 195, 2, 211, 242], ⟨areaIndex (1, 4, 6), true, ((mkRat (9623) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [48, 40, 232, 214, 6, 60], ⟨areaIndex (3, 4, 9), false, ((mkRat (469) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [48, 40, 232, 214, 227, 245], ⟨areaIndex (7, 8, 9), true, ((mkRat (159843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 3, 7, false⟩, [50, 225, 231, 220, 202, 29, 36], ⟨areaIndex (3, 6, 7), true, ((mkRat (77287) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 3, false⟩, [51, 247, 250, 20, 1, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (246873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 8, false⟩, [55, 40, 26, 216, 241, 243], ⟨areaIndex (2, 8, 9), true, ((mkRat (25267) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 7, false⟩, [55, 40, 26, 216, 202, 209, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (85459) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [60, 40, 218, 213, 1, 2, 207], ⟨areaIndex (0, 1, 9), true, ((mkRat (48331) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [60, 40, 218, 213, 6, 239], ⟨areaIndex (0, 4, 9), true, ((mkRat (144789) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [60, 40, 218, 213, 211, 242], ⟨areaIndex (1, 4, 9), true, ((mkRat (37931) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [40, 258, 232], ⟨areaIndex (0, 4, 8), true, ((mkRat (305817) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [30, 220, 250], ⟨areaIndex (1, 2, 4), true, ((mkRat (194279) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [253, 20, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (170287) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [40, 259, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (84431) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [228, 255, 40], ⟨areaIndex (2, 4, 8), true, ((mkRat (441849) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [39, 40, 252], ⟨areaIndex (4, 7, 8), true, ((mkRat (345843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [254, 2, 224, 1, 43], ⟨areaIndex (0, 1, 6), true, ((mkRat (146157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [237, 2, 260, 1, 43], ⟨areaIndex (0, 1, 8), true, ((mkRat (321267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [29, 6, 209, 4, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (42487) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 9⟩), [29, 238, 256, 4, 44], ⟨areaIndex (2, 3, 9), true, ((mkRat (9781) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [244, 262, 36, 211, 53], ⟨areaIndex (3, 4, 7), true, ((mkRat (125709) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [268, 36, 29, 244, 59], ⟨areaIndex (2, 3, 8), true, ((mkRat (146901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [244, 2, 263, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (7758) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [270, 260, 265, 6, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (498359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [270, 258, 39, 6, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (16651) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [274, 260, 40, 6, 60], ⟨areaIndex (0, 4, 9), true, ((mkRat (75599) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [270, 263, 265, 272, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (81601) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [274, 263, 40, 272, 60], ⟨areaIndex (1, 4, 9), true, ((mkRat (8141) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 8⟩), [268, 246, 30, 273, 58], ⟨areaIndex (3, 4, 6), true, ((mkRat (176429) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [274, 232, 40, 238, 129], ⟨areaIndex (3, 8, 9), true, ((mkRat (251581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [256, 40, 279, 39, 251], ⟨areaIndex (7, 8, 9), true, ((mkRat (83779) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 6), [15, 224, 121, 2, 20, 235, 43], ⟨areaIndex (1, 2, 6), true, ((mkRat (27433) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [53, 47, 262, 260, 36, 2, 6], ⟨areaIndex (1, 7, 8), false, ((mkRat (31061) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [262, 260, 36, 2, 229, 6, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (619121) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [235, 20, 30, 1, 224, 15, 51], ⟨areaIndex (0, 2, 6), true, ((mkRat (210831) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [246, 1, 13, 272, 260, 20, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (153607) 500000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 8), [30, 283, 246, 15, 264, 20, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (236933) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 7 8), [265, 15, 230, 272, 264, 262, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (330829) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 4 6 8), [285, 26, 246, 257, 13, 277, 48], ⟨areaIndex (1, 6, 9), true, ((mkRat (155643) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 7 8), [262, 286, 36, 281, 229, 121, 53], ⟨areaIndex (2, 6, 7), true, ((mkRat (15931) 100000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [262, 246, 36, 250, 229, 278, 53], ⟨areaIndex (4, 6, 7), true, ((mkRat (64181) 250000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [236, 40, 36, 275, 237, 39, 251], ⟨areaIndex (0, 7, 8), true, ((mkRat (470269) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 7 8), [240, 40, 230, 277, 241, 39, 282], ⟨areaIndex (2, 4, 9), true, ((mkRat (6759) 40000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [262, 40, 36, 277, 283, 39, 251], ⟨areaIndex (1, 7, 8), true, ((mkRat (55647) 125000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [262, 40, 36, 277, 283, 39, 282], ⟨areaIndex (3, 4, 9), true, ((mkRat (84023) 500000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [29, 40, 36, 292, 271, 39, 251], ⟨areaIndex (2, 7, 8), true, ((mkRat (32431) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 246, 272, 13, 2, 248, 43], ⟨areaIndex (1, 6, 8), true, ((mkRat (113889) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 40, 6, 26, 2, 279, 51], ⟨areaIndex (0, 8, 9), true, ((mkRat (230753) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 4 7), [261, 280, 287, 26, 240, 40, 54], ⟨areaIndex (2, 8, 9), true, ((mkRat (26101) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [276, 47, 41], ⟨areaIndex (0, 1, 7), false, ((mkRat (30127) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [30, 284, 285], ⟨areaIndex (0, 2, 4), true, ((mkRat (122209) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [270, 6, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (233609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [273, 6, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (142187) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [294, 6, 129], ⟨areaIndex (0, 3, 9), true, ((mkRat (709299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 275, 297], ⟨areaIndex (0, 4, 8), true, ((mkRat (626149) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [289, 281, 25], ⟨areaIndex (1, 2, 7), true, ((mkRat (181021) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [286, 281, 296], ⟨areaIndex (1, 2, 8), true, ((mkRat (574443) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [249, 20, 288], ⟨areaIndex (1, 3, 9), true, ((mkRat (23021) 50000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [40, 277, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (17441) 50000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [292, 298, 40], ⟨areaIndex (2, 4, 8), true, ((mkRat (470783) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [294, 279, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (512627) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [39, 40, 280], ⟨areaIndex (4, 7, 8), true, ((mkRat (176779) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [299, 25, 12, 266, 304, 308, 311], ⟨areaIndex (4, 6, 8), true, ((mkRat (383983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [42, 30, 285, 284, 302, 271, 310], ⟨areaIndex (3, 6, 8), true, ((mkRat (297827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [42, 30, 285, 284, 303, 269, 294], ⟨areaIndex (3, 6, 9), true, ((mkRat (219221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [45, 313, 13, 254, 2, 272, 308], ⟨areaIndex (1, 4, 6), true, ((mkRat (19961) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [45, 313, 13, 254, 257, 307, 26], ⟨areaIndex (1, 6, 9), true, ((mkRat (160821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [47, 290, 12, 285, 4, 268, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (26119) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 1, 3, true⟩, [48, 40, 297, 275, 1, 51, 53], ⟨areaIndex (1, 3, 9), false, ((mkRat (309691) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [48, 40, 297, 275, 6, 60], ⟨areaIndex (3, 4, 9), false, ((mkRat (233053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [48, 40, 297, 275, 291, 311], ⟨areaIndex (7, 8, 9), true, ((mkRat (84963) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 3, 7, false⟩, [50, 286, 296, 281, 262, 29, 36], ⟨areaIndex (3, 6, 7), true, ((mkRat (32577) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 3, false⟩, [318, 314, 316, 20, 1, 303], ⟨areaIndex (0, 3, 6), true, ((mkRat (253937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 3, false⟩, [55, 40, 26, 277, 15, 268, 271], ⟨areaIndex (2, 3, 9), true, ((mkRat (40423) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 8, false⟩, [55, 40, 26, 277, 306, 309], ⟨areaIndex (2, 8, 9), true, ((mkRat (109549) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 7, false⟩, [55, 40, 26, 277, 262, 270, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (178103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [60, 40, 279, 294, 1, 2, 267], ⟨areaIndex (0, 1, 9), true, ((mkRat (201829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [60, 40, 279, 294, 6, 304], ⟨areaIndex (0, 4, 9), true, ((mkRat (38471) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [60, 40, 279, 294, 272, 308], ⟨areaIndex (1, 4, 9), true, ((mkRat (16661) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [40, 327, 297], ⟨areaIndex (0, 4, 8), true, ((mkRat (631521) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [30, 281, 315], ⟨areaIndex (1, 2, 4), true, ((mkRat (201171) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [321, 20, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (69777) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [40, 328, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (35261) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [292, 324, 40], ⟨areaIndex (2, 4, 8), true, ((mkRat (481073) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [39, 40, 320], ⟨areaIndex (4, 7, 8), true, ((mkRat (177963) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [322, 2, 285, 1, 43], ⟨areaIndex (0, 1, 6), true, ((mkRat (38343) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [29, 6, 270, 4, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (216941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [310, 331, 36, 272, 53], ⟨areaIndex (3, 4, 7), true, ((mkRat (269829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [336, 36, 29, 310, 59], ⟨areaIndex (2, 3, 8), true, ((mkRat (153179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [310, 2, 332, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (518891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [337, 329, 334, 6, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (105087) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [337, 327, 39, 6, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (177089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [341, 329, 40, 6, 60], ⟨areaIndex (0, 4, 9), true, ((mkRat (318283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [337, 332, 334, 339, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (444901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [341, 332, 40, 339, 60], ⟨areaIndex (1, 4, 9), true, ((mkRat (176001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 8⟩), [336, 312, 30, 340, 58], ⟨areaIndex (3, 4, 6), true, ((mkRat (11711) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [341, 297, 40, 303, 129], ⟨areaIndex (3, 8, 9), true, ((mkRat (261313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [325, 40, 346, 39, 319], ⟨areaIndex (7, 8, 9), true, ((mkRat (175349) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 6), [15, 285, 317, 2, 20, 300, 43], ⟨areaIndex (1, 2, 6), true, ((mkRat (28637) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [53, 47, 331, 329, 36, 2, 6], ⟨areaIndex (1, 7, 8), false, ((mkRat (608567) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [331, 329, 36, 2, 293, 6, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (336781) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [300, 20, 30, 1, 285, 15, 51], ⟨areaIndex (0, 2, 6), true, ((mkRat (218101) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [312, 1, 13, 339, 329, 20, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (64019) 200000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 8), [30, 350, 312, 15, 333, 20, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (127049) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 4 6 8), [352, 26, 312, 326, 13, 344, 48], ⟨areaIndex (1, 6, 9), true, ((mkRat (167643) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 7 8), [331, 353, 36, 348, 293, 317, 53], ⟨areaIndex (2, 6, 7), true, ((mkRat (2732) 15625))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 8), [339, 295, 340, 305, 332, 29, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (92081) 250000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [331, 312, 36, 315, 293, 345, 53], ⟨areaIndex (4, 6, 7), true, ((mkRat (11317) 40000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [301, 40, 36, 342, 302, 39, 319], ⟨areaIndex (0, 7, 8), true, ((mkRat (125983) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 7 8), [305, 40, 295, 344, 306, 39, 349], ⟨areaIndex (2, 4, 9), true, ((mkRat (190007) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [331, 40, 36, 344, 350, 39, 319], ⟨areaIndex (1, 7, 8), true, ((mkRat (478241) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [331, 40, 36, 344, 350, 39, 349], ⟨areaIndex (3, 4, 9), true, ((mkRat (22893) 125000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [29, 40, 36, 359, 338, 39, 319], ⟨areaIndex (2, 7, 8), true, ((mkRat (8703) 50000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 312, 339, 13, 2, 313, 43], ⟨areaIndex (1, 6, 8), true, ((mkRat (238681) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 40, 6, 26, 2, 346, 51], ⟨areaIndex (0, 8, 9), true, ((mkRat (232141) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 4 7), [330, 347, 356, 26, 305, 40, 54], ⟨areaIndex (2, 8, 9), true, ((mkRat (28397) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [343, 47, 41], ⟨areaIndex (0, 1, 7), false, ((mkRat (716279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [30, 351, 352], ⟨areaIndex (0, 2, 4), true, ((mkRat (157799) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [337, 6, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (12601) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [340, 6, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (738011) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [361, 6, 129], ⟨areaIndex (0, 3, 9), true, ((mkRat (724397) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 342, 364], ⟨areaIndex (0, 4, 8), true, ((mkRat (20107) 31250))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [355, 348, 25], ⟨areaIndex (1, 2, 7), true, ((mkRat (95599) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [353, 348, 363], ⟨areaIndex (1, 2, 8), true, ((mkRat (607327) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [40, 344, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (362001) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [359, 365, 40], ⟨areaIndex (2, 4, 8), true, ((mkRat (510183) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [361, 346, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (537457) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [39, 40, 347], ⟨areaIndex (4, 7, 8), true, ((mkRat (361349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [366, 25, 12, 335, 371, 374, 377], ⟨areaIndex (4, 6, 8), true, ((mkRat (398057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [42, 30, 352, 351, 369, 338, 376], ⟨areaIndex (3, 6, 8), true, ((mkRat (314169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [42, 30, 352, 351, 370, 323, 361], ⟨areaIndex (3, 6, 9), true, ((mkRat (228103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [45, 379, 13, 322, 2, 339, 374], ⟨areaIndex (1, 4, 6), true, ((mkRat (25909) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [47, 357, 12, 352, 4, 336, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (104909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 1, 3, true⟩, [48, 40, 364, 342, 1, 51, 53], ⟨areaIndex (1, 3, 9), false, ((mkRat (3869) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [48, 40, 364, 342, 6, 60], ⟨areaIndex (3, 4, 9), false, ((mkRat (231869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [48, 40, 364, 342, 369, 376], ⟨areaIndex (3, 8, 9), true, ((mkRat (262241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [48, 40, 364, 342, 358, 377], ⟨areaIndex (7, 8, 9), true, ((mkRat (177289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 3, 7, false⟩, [50, 353, 363, 348, 331, 29, 36], ⟨areaIndex (3, 6, 7), true, ((mkRat (5327) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 3, false⟩, [383, 380, 354, 20, 1, 370], ⟨areaIndex (0, 3, 6), true, ((mkRat (262323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 8, false⟩, [55, 40, 26, 344, 373, 375], ⟨areaIndex (2, 8, 9), true, ((mkRat (937) 4000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 7, false⟩, [55, 40, 26, 344, 331, 337, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (22963) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [60, 40, 385, 361, 6, 371], ⟨areaIndex (0, 4, 9), true, ((mkRat (81957) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [60, 40, 385, 361, 339, 374], ⟨areaIndex (1, 4, 9), true, ((mkRat (18213) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [40, 391, 364], ⟨areaIndex (0, 4, 8), true, ((mkRat (652969) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [30, 348, 381], ⟨areaIndex (1, 2, 4), true, ((mkRat (20741) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [387, 20, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (22279) 62500))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [40, 392, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (36813) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [359, 389, 40], ⟨areaIndex (2, 4, 8), true, ((mkRat (517257) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [361, 385, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (107677) 200000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [39, 40, 386], ⟨areaIndex (4, 7, 8), true, ((mkRat (363289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [388, 2, 352, 1, 43], ⟨areaIndex (0, 1, 6), true, ((mkRat (15959) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [29, 6, 337, 4, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (44053) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [398, 395, 36, 339, 53], ⟨areaIndex (3, 4, 7), true, ((mkRat (143997) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [398, 2, 396, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (542133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 8⟩), [378, 2, 396, 352, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (26247) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [402, 393, 399, 6, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (550897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [60, 47, 399, 6, 393], ⟨areaIndex (3, 4, 7), false, ((mkRat (16149) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [402, 391, 39, 6, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (94417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [407, 393, 40, 6, 60], ⟨areaIndex (0, 4, 9), true, ((mkRat (168257) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [402, 396, 399, 403, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (481689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [407, 396, 40, 403, 60], ⟨areaIndex (1, 4, 9), true, ((mkRat (190681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 8⟩), [401, 378, 30, 405, 58], ⟨areaIndex (3, 4, 6), true, ((mkRat (196937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [407, 364, 40, 370, 129], ⟨areaIndex (3, 8, 9), true, ((mkRat (136009) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [390, 40, 412, 39, 384], ⟨areaIndex (7, 8, 9), true, ((mkRat (2856) 15625))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 6), [15, 352, 382, 2, 20, 367, 43], ⟨areaIndex (1, 2, 6), true, ((mkRat (23693) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [53, 47, 395, 393, 36, 2, 6], ⟨areaIndex (1, 7, 8), false, ((mkRat (297741) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [395, 393, 36, 2, 360, 6, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (718863) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [367, 20, 30, 1, 352, 15, 51], ⟨areaIndex (0, 2, 6), true, ((mkRat (8959) 40000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [378, 1, 13, 403, 393, 20, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (332109) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 8), [30, 416, 378, 15, 397, 20, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (268997) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [399, 20, 36, 404, 405, 25, 406], ⟨areaIndex (1, 6, 8), true, ((mkRat (64739) 250000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 8), [403, 362, 405, 372, 396, 29, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (406813) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [395, 378, 36, 404, 360, 411, 53], ⟨areaIndex (4, 6, 7), true, ((mkRat (306499) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [368, 40, 36, 408, 369, 39, 384], ⟨areaIndex (0, 7, 8), true, ((mkRat (266031) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 7 8), [372, 40, 362, 410, 373, 39, 415], ⟨areaIndex (2, 4, 9), true, ((mkRat (210307) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [395, 40, 36, 410, 416, 39, 384], ⟨areaIndex (1, 7, 8), true, ((mkRat (507781) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [395, 40, 36, 410, 416, 39, 415], ⟨areaIndex (3, 4, 9), true, ((mkRat (4943) 25000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 40, 6, 26, 2, 412, 51], ⟨areaIndex (0, 8, 9), true, ((mkRat (58417) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 413, 402, 427, 368, 40, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (54633) 200000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 4 7), [394, 413, 421, 26, 372, 40, 54], ⟨areaIndex (2, 8, 9), true, ((mkRat (244803) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [409, 47, 41], ⟨areaIndex (0, 1, 7), false, ((mkRat (679491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [30, 417, 418], ⟨areaIndex (0, 2, 4), true, ((mkRat (162271) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [402, 6, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (54037) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [405, 6, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (763473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [426, 6, 129], ⟨areaIndex (0, 3, 9), true, ((mkRat (738973) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 408, 427], ⟨areaIndex (0, 4, 8), true, ((mkRat (331591) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [419, 414, 420], ⟨areaIndex (1, 2, 8), true, ((mkRat (323209) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [40, 410, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (376681) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [424, 429, 40], ⟨areaIndex (2, 4, 8), true, ((mkRat (54811) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [426, 428, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (112777) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [39, 40, 413], ⟨areaIndex (4, 7, 8), true, ((mkRat (23049) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [430, 25, 12, 400, 435, 437, 440], ⟨areaIndex (4, 6, 8), true, ((mkRat (205079) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [47, 422, 12, 418, 4, 401, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (26307) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [48, 40, 427, 408, 6, 60], ⟨areaIndex (3, 4, 9), false, ((mkRat (230567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [48, 40, 427, 408, 433, 439], ⟨areaIndex (3, 8, 9), true, ((mkRat (137469) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [48, 40, 427, 408, 423, 440], ⟨areaIndex (7, 8, 9), true, ((mkRat (9197) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 3, 7, false⟩, [50, 419, 420, 414, 395, 29, 36], ⟨areaIndex (3, 6, 7), true, ((mkRat (35487) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 8, false⟩, [55, 40, 26, 410, 436, 438], ⟨areaIndex (2, 8, 9), true, ((mkRat (125197) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 7, false⟩, [55, 40, 26, 410, 395, 402, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (189101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [60, 40, 444, 426, 6, 435], ⟨areaIndex (0, 4, 9), true, ((mkRat (6979) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [60, 40, 444, 426, 403, 437], ⟨areaIndex (1, 4, 9), true, ((mkRat (19857) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [40, 449, 427], ⟨areaIndex (0, 4, 8), true, ((mkRat (337809) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [446, 20, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (72687) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [40, 450, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (38457) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [424, 447, 40], ⟨areaIndex (2, 4, 8), true, ((mkRat (553701) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [426, 444, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (282829) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [39, 40, 445], ⟨areaIndex (4, 7, 8), true, ((mkRat (18497) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [455, 452, 36, 403, 53], ⟨areaIndex (3, 4, 7), true, ((mkRat (76743) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [455, 2, 453, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (566751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 8⟩), [441, 2, 453, 418, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (112451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [457, 451, 456, 6, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (144353) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [60, 47, 456, 6, 451], ⟨areaIndex (3, 4, 7), false, ((mkRat (190419) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [457, 449, 39, 6, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (100981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [462, 451, 40, 6, 60], ⟨areaIndex (0, 4, 9), true, ((mkRat (44677) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [457, 453, 456, 458, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (65129) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [462, 453, 40, 458, 60], ⟨areaIndex (1, 4, 9), true, ((mkRat (51821) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [36, 464, 456, 452, 415], ⟨areaIndex (3, 4, 7), true, ((mkRat (153577) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [462, 427, 40, 434, 129], ⟨areaIndex (3, 8, 9), true, ((mkRat (283543) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [448, 40, 467, 39, 443], ⟨areaIndex (7, 8, 9), true, ((mkRat (95321) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 6), [15, 418, 442, 2, 20, 431, 43], ⟨areaIndex (1, 2, 6), true, ((mkRat (4881) 40000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [53, 47, 452, 451, 36, 2, 6], ⟨areaIndex (1, 7, 8), false, ((mkRat (582027) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [452, 451, 36, 2, 425, 6, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (761067) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 8), [30, 471, 441, 15, 454, 20, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (283031) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [456, 20, 36, 459, 460, 25, 461], ⟨areaIndex (1, 6, 8), true, ((mkRat (143131) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [452, 40, 36, 465, 471, 39, 443], ⟨areaIndex (1, 7, 8), true, ((mkRat (26859) 50000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [452, 40, 36, 465, 471, 39, 470], ⟨areaIndex (3, 4, 9), true, ((mkRat (212801) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 40, 6, 26, 2, 467, 51], ⟨areaIndex (0, 8, 9), true, ((mkRat (235311) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 468, 466, 476, 432, 40, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (287771) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [460, 6, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (197497) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 463, 476], ⟨areaIndex (0, 4, 8), true, ((mkRat (685727) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [40, 465, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (98321) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [475, 477, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (148393) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [39, 40, 468], ⟨areaIndex (4, 7, 8), true, ((mkRat (188321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [48, 40, 476, 463, 6, 60], ⟨areaIndex (3, 4, 9), false, ((mkRat (114583) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [48, 40, 476, 463, 478, 481], ⟨areaIndex (3, 8, 9), true, ((mkRat (28901) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 3, 7, false⟩, [50, 472, 473, 469, 452, 29, 36], ⟨areaIndex (3, 6, 7), true, ((mkRat (18419) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, false⟩, [55, 40, 26, 465, 474, 482], ⟨areaIndex (7, 8, 9), true, ((mkRat (191553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [60, 40, 484, 475, 6, 479], ⟨areaIndex (0, 4, 9), true, ((mkRat (372479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [60, 40, 484, 475, 458, 480], ⟨areaIndex (1, 4, 9), true, ((mkRat (216859) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [40, 487, 476], ⟨areaIndex (0, 4, 8), true, ((mkRat (70079) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [485, 20, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (37019) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [40, 488, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (402859) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [475, 484, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (594811) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [39, 40, 486], ⟨areaIndex (4, 7, 8), true, ((mkRat (377553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [492, 490, 36, 458, 53], ⟨areaIndex (3, 4, 7), true, ((mkRat (8181) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [492, 2, 491, 6, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (593987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [494, 489, 493, 6, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (75943) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [60, 47, 493, 6, 489], ⟨areaIndex (3, 4, 7), false, ((mkRat (356837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [494, 487, 39, 6, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (27153) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [494, 491, 493, 495, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (566149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [498, 491, 40, 495, 60], ⟨areaIndex (1, 4, 9), true, ((mkRat (226959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [494, 40, 496, 39, 483], ⟨areaIndex (4, 7, 8), true, ((mkRat (379353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [36, 499, 501, 490, 497], ⟨areaIndex (1, 7, 8), true, ((mkRat (5411) 10000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [53, 47, 490, 489, 36, 2, 6], ⟨areaIndex (1, 7, 8), false, ((mkRat (113483) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [490, 489, 36, 2, 502, 6, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (202029) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [503, 483, 36, 500, 504, 39, 40], ⟨areaIndex (1, 3, 7), false, ((mkRat (363121) 1000000))⟩⟩]⟩, .interval 490 505⟩

def ppmp_node_rmpppppppEndInput : Box := [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]

def ppmp_node_rmpppppppEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmpppppppEndSignData1 : List SignStep := (ppmp_node_rmpppppppEnd.signs.drop 0).take 8
def ppmp_node_rmpppppppEndFacts1 : List SFact := ppmp_node_rmpppppppEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppppppEndFacts0
theorem ppmp_node_rmpppppppEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts0 ppmp_node_rmpppppppEndSignData1 = some ppmp_node_rmpppppppEndFacts1 := by
  decide +kernel

def ppmp_node_rmpppppppEndSignData2 : List SignStep := (ppmp_node_rmpppppppEnd.signs.drop 8).take 8
def ppmp_node_rmpppppppEndFacts2 : List SFact := ppmp_node_rmpppppppEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppppppEndFacts1
theorem ppmp_node_rmpppppppEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts1 ppmp_node_rmpppppppEndSignData2 = some ppmp_node_rmpppppppEndFacts2 := by
  decide +kernel

def ppmp_node_rmpppppppEndSignData3 : List SignStep := (ppmp_node_rmpppppppEnd.signs.drop 16).take 6
def ppmp_node_rmpppppppEndFacts3 : List SFact := ppmp_node_rmpppppppEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppppppEndFacts2
theorem ppmp_node_rmpppppppEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts2 ppmp_node_rmpppppppEndSignData3 = some ppmp_node_rmpppppppEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmpppppppEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts0 ppmp_node_rmpppppppEnd.signs = some ppmp_node_rmpppppppEndFacts3 := by
  let chunks := ppmp_node_rmpppppppEndSignData1 ++ (ppmp_node_rmpppppppEndSignData2 ++ (ppmp_node_rmpppppppEndSignData3))
  have hSteps : chunks = ppmp_node_rmpppppppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts0 steps = some ppmp_node_rmpppppppEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmpppppppEndSigns1_checked (replaySigns_compose ppmp_node_rmpppppppEndSigns2_checked (ppmp_node_rmpppppppEndSigns3_checked)))

theorem ppmp_node_rmpppppppEndSeeds0_checked :
    (listSlice ppmp_node_rmpppppppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndSeeds1_checked :
    (listSlice ppmp_node_rmpppppppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndSeeds2_checked :
    (listSlice ppmp_node_rmpppppppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndSeeds3_checked :
    (listSlice ppmp_node_rmpppppppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndSeeds4_checked :
    (listSlice ppmp_node_rmpppppppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndSeeds5_checked :
    (listSlice ppmp_node_rmpppppppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndSeeds6_checked :
    (listSlice ppmp_node_rmpppppppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndSeeds7_checked :
    (listSlice ppmp_node_rmpppppppEnd.area.seeds (56,6)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndSeeds_checked : ppmp_node_rmpppppppEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppppppEndSeeds0_checked, ppmp_node_rmpppppppEndSeeds1_checked, ppmp_node_rmpppppppEndSeeds2_checked, ppmp_node_rmpppppppEndSeeds3_checked, ppmp_node_rmpppppppEndSeeds4_checked, ppmp_node_rmpppppppEndSeeds5_checked, ppmp_node_rmpppppppEndSeeds6_checked, ppmp_node_rmpppppppEndSeeds7_checked]

def ppmp_node_rmpppppppEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (17299028007) 100000000000))⟩,
    ⟨13, true, ((mkRat (83313) 200000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (2149225461) 6250000000))⟩,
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
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (279) 1000))⟩,
    ⟨128, true, ((mkRat (151173738073) 500000000000))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (2629611641) 12500000000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨249, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (19330306091) 100000000000))⟩,
    ⟨24, false, ((mkRat (429221) 500000))⟩,
    ⟨34, false, ((mkRat (49419208243) 50000000000))⟩,
    ⟨37, false, ((mkRat (1609569287) 3125000000))⟩,
    ⟨38, false, ((mkRat (47219253577) 50000000000))⟩,
    ⟨39, false, ((mkRat (82641281069) 100000000000))⟩,
    ⟨47, false, ((mkRat (12098449729) 12500000000))⟩,
    ⟨48, false, ((mkRat (368745498709) 500000000000))⟩,
    ⟨124, false, ((mkRat (14843581723) 25000000000))⟩,
    ⟨128, false, ((mkRat (167871081653) 200000000000))⟩,
    ⟨134, false, ((mkRat (2608733631) 4000000000))⟩,
    ⟨137, false, ((mkRat (248083) 500000))⟩,
    ⟨138, false, ((mkRat (33357854213) 40000000000))⟩,
    ⟨147, false, ((mkRat (12190922517) 20000000000))⟩,
    ⟨148, false, ((mkRat (443663958713) 1000000000000))⟩,
    ⟨178, false, ((mkRat (135716192791) 200000000000))⟩,
    ⟨234, false, ((mkRat (163421548703) 250000000000))⟩,
    ⟨248, false, ((mkRat (705357) 1000000))⟩,
    ⟨347, false, ((mkRat (110736064461) 250000000000))⟩,
    ⟨348, false, ((mkRat (62897389047) 100000000000))⟩,
    ⟨478, false, ((mkRat (12352917141) 25000000000))⟩,
    ⟨48, true, ((mkRat (47229) 125000))⟩,
    ⟨367, false, ((mkRat (155083) 500000))⟩,
    ⟨149, false, ((mkRat (4026) 15625))⟩,
    ⟨36, true, ((mkRat (10209) 100000))⟩,
    ⟨46, true, ((mkRat (33601) 250000))⟩,
    ⟨18, true, ((mkRat (54497) 250000))⟩,
    ⟨16, true, ((mkRat (71267) 500000))⟩,
    ⟨36, true, ((mkRat (194879) 1000000))⟩,
    ⟨37, true, ((mkRat (148397) 1000000))⟩,
    ⟨238, true, ((mkRat (110409) 1000000))⟩,
    ⟨347, true, ((mkRat (687) 5000))⟩,
    ⟨134, true, ((mkRat (197301) 500000))⟩,
    ⟨48, true, ((mkRat (446217) 1000000))⟩,
    ⟨147, true, ((mkRat (148241) 500000))⟩,
    ⟨346, true, ((mkRat (135863) 1000000))⟩,
    ⟨247, true, ((mkRat (10237) 50000))⟩,
    ⟨348, true, ((mkRat (337211) 1000000))⟩,
    ⟨349, true, ((mkRat (118521) 1000000))⟩,
    ⟨149, true, ((mkRat (110919) 1000000))⟩,
    ⟨347, true, ((mkRat (9709) 62500))⟩,
    ⟨178, true, ((mkRat (7437) 31250))⟩,
    ⟨278, true, ((mkRat (20313) 200000))⟩,
    ⟨78, true, ((mkRat (73991) 250000))⟩,
    ⟨789, true, ((mkRat (108369) 1000000))⟩,
    ⟨289, true, ((mkRat (134267) 1000000))⟩,
    ⟨389, true, ((mkRat (143479) 1000000))⟩,
    ⟨46, true, ((mkRat (186703) 1000000))⟩,
    ⟨138, true, ((mkRat (371167) 1000000))⟩,
    ⟨146, true, ((mkRat (114161) 1000000))⟩,
    ⟨26, true, ((mkRat (2533) 15625))⟩,
    ⟨46, true, ((mkRat (233129) 1000000))⟩,
    ⟨268, true, ((mkRat (78853) 500000))⟩,
    ⟨168, true, ((mkRat (153347) 1000000))⟩,
    ⟨367, true, ((mkRat (1359) 12500))⟩,
    ⟨368, true, ((mkRat (15617) 100000))⟩,
    ⟨267, true, ((mkRat (6527) 62500))⟩,
    ⟨249, true, ((mkRat (3851) 40000))⟩,
    ⟨168, true, ((mkRat (169411) 1000000))⟩,
    ⟨678, true, ((mkRat (117629) 1000000))⟩,
    ⟨89, true, ((mkRat (107669) 500000))⟩,
    ⟨389, true, ((mkRat (31039) 200000))⟩,
    ⟨17, false, ((mkRat (432349) 500000))⟩,
    ⟨24, true, ((mkRat (488241) 1000000))⟩,
    ⟨38, true, ((mkRat (549787) 1000000))⟩,
    ⟨49, true, ((mkRat (3784) 15625))⟩,
    ⟨48, true, ((mkRat (275257) 500000))⟩,
    ⟨78, true, ((mkRat (303629) 1000000))⟩,
    ⟨127, true, ((mkRat (4538) 15625))⟩,
    ⟨128, true, ((mkRat (420117) 1000000))⟩,
    ⟨137, true, ((mkRat (921) 3125))⟩,
    ⟨148, true, ((mkRat (296919) 1000000))⟩,
    ⟨248, true, ((mkRat (161771) 500000))⟩,
    ⟨348, true, ((mkRat (91679) 250000))⟩,
    ⟨478, true, ((mkRat (294369) 1000000))⟩,
    ⟨468, true, ((mkRat (20137) 62500))⟩,
    ⟨346, true, ((mkRat (20007) 125000))⟩,
    ⟨368, true, ((mkRat (206411) 1000000))⟩,
    ⟨467, true, ((mkRat (148491) 1000000))⟩,
    ⟨146, true, ((mkRat (8239) 50000))⟩,
    ⟨236, true, ((mkRat (104277) 1000000))⟩,
    ⟨349, false, ((mkRat (1231) 5000))⟩,
    ⟨389, true, ((mkRat (88203) 500000))⟩,
    ⟨789, true, ((mkRat (1553) 12500))⟩,
    ⟨367, true, ((mkRat (134361) 1000000))⟩,
    ⟨26, true, ((mkRat (168991) 1000000))⟩,
    ⟨36, true, ((mkRat (237709) 1000000))⟩,
    ⟨39, true, ((mkRat (561703) 1000000))⟩,
    ⟨49, false, ((mkRat (204407) 500000))⟩,
    ⟨79, true, ((mkRat (393203) 1000000))⟩,
    ⟨289, true, ((mkRat (38971) 250000))⟩,
    ⟨49, true, ((mkRat (244213) 1000000))⟩,
    ⟨149, true, ((mkRat (22859) 200000))⟩,
    ⟨249, true, ((mkRat (9943) 100000))⟩,
    ⟨347, true, ((mkRat (190799) 1000000))⟩,
    ⟨24, true, ((mkRat (6189) 12500))⟩,
    ⟨48, true, ((mkRat (552551) 1000000))⟩,
    ⟨124, true, ((mkRat (17539) 50000))⟩,
    ⟨134, true, ((mkRat (104459) 250000))⟩,
    ⟨137, true, ((mkRat (320361) 1000000))⟩,
    ⟨148, true, ((mkRat (60059) 200000))⟩,
    ⟨248, true, ((mkRat (174157) 500000))⟩,
    ⟨348, true, ((mkRat (387927) 1000000))⟩,
    ⟨478, true, ((mkRat (1939) 6250))⟩,
    ⟨37, true, ((mkRat (162311) 1000000))⟩,
    ⟨347, true, ((mkRat (97809) 500000))⟩,
    ⟨238, true, ((mkRat (125617) 1000000))⟩,
    ⟨134, true, ((mkRat (435771) 1000000))⟩,
    ⟨147, true, ((mkRat (160183) 500000))⟩,
    ⟨247, true, ((mkRat (245003) 1000000))⟩,
    ⟨348, true, ((mkRat (26013) 62500))⟩,
    ⟨349, true, ((mkRat (70323) 500000))⟩,
    ⟨49, true, ((mkRat (264033) 1000000))⟩,
    ⟨149, true, ((mkRat (65791) 500000))⟩,
    ⟨178, true, ((mkRat (58329) 200000))⟩,
    ⟨278, true, ((mkRat (58289) 500000))⟩,
    ⟨78, true, ((mkRat (352881) 1000000))⟩,
    ⟨389, true, ((mkRat (201863) 1000000))⟩,
    ⟨789, true, ((mkRat (27687) 200000))⟩,
    ⟨178, false, ((mkRat (163539) 250000))⟩,
    ⟨138, true, ((mkRat (239053) 500000))⟩,
    ⟨26, true, ((mkRat (23039) 125000))⟩,
    ⟨46, true, ((mkRat (271153) 1000000))⟩,
    ⟨268, true, ((mkRat (192901) 1000000))⟩,
    ⟨247, true, ((mkRat (251241) 1000000))⟩,
    ⟨267, true, ((mkRat (78) 625))⟩,
    ⟨368, true, ((mkRat (42251) 200000))⟩,
    ⟨78, true, ((mkRat (14749) 40000))⟩,
    ⟨249, true, ((mkRat (62233) 500000))⟩,
    ⟨178, true, ((mkRat (175659) 500000))⟩,
    ⟨168, true, ((mkRat (196671) 1000000))⟩,
    ⟨89, true, ((mkRat (13979) 62500))⟩,
    ⟨289, true, ((mkRat (16231) 100000))⟩,
    ⟨17, false, ((mkRat (420407) 500000))⟩,
    ⟨24, true, ((mkRat (109693) 200000))⟩,
    ⟨37, true, ((mkRat (177809) 1000000))⟩,
    ⟨38, true, ((mkRat (39299) 62500))⟩,
    ⟨49, true, ((mkRat (264301) 1000000))⟩,
    ⟨39, true, ((mkRat (681899) 1000000))⟩,
    ⟨48, true, ((mkRat (116193) 200000))⟩,
    ⟨127, true, ((mkRat (777) 2500))⟩,
    ⟨128, true, ((mkRat (120643) 250000))⟩,
    ⟨148, true, ((mkRat (158791) 500000))⟩,
    ⟨248, true, ((mkRat (5934) 15625))⟩,
    ⟨348, true, ((mkRat (435509) 1000000))⟩,
    ⟨478, true, ((mkRat (64887) 200000))⟩,
    ⟨468, true, ((mkRat (2783) 8000))⟩,
    ⟨346, true, ((mkRat (84687) 500000))⟩,
    ⟨368, true, ((mkRat (246663) 1000000))⟩,
    ⟨146, true, ((mkRat (45821) 250000))⟩,
    ⟨349, false, ((mkRat (239099) 1000000))⟩,
    ⟨389, true, ((mkRat (211371) 1000000))⟩,
    ⟨789, true, ((mkRat (144891) 1000000))⟩,
    ⟨367, true, ((mkRat (36313) 250000))⟩,
    ⟨36, true, ((mkRat (12183) 50000))⟩,
    ⟨289, true, ((mkRat (180763) 1000000))⟩,
    ⟨379, true, ((mkRat (162169) 1000000))⟩,
    ⟨49, true, ((mkRat (270387) 1000000))⟩,
    ⟨149, true, ((mkRat (16931) 125000))⟩,
    ⟨48, true, ((mkRat (587051) 1000000))⟩,
    ⟨134, true, ((mkRat (222829) 500000))⟩,
    ⟨137, true, ((mkRat (82813) 250000))⟩,
    ⟨148, true, ((mkRat (40181) 125000))⟩,
    ⟨248, true, ((mkRat (398229) 1000000))⟩,
    ⟨348, true, ((mkRat (445017) 1000000))⟩,
    ⟨478, true, ((mkRat (330891) 1000000))⟩,
    ⟨18, true, ((mkRat (306583) 1000000))⟩,
    ⟨239, true, ((mkRat (30481) 200000))⟩,
    ⟨347, true, ((mkRat (7077) 31250))⟩,
    ⟨238, true, ((mkRat (137603) 1000000))⟩,
    ⟨134, true, ((mkRat (470221) 1000000))⟩,
    ⟨348, true, ((mkRat (462161) 1000000))⟩,
    ⟨349, true, ((mkRat (77277) 500000))⟩,
    ⟨49, true, ((mkRat (284729) 1000000))⟩,
    ⟨147, true, ((mkRat (45389) 125000))⟩,
    ⟨149, true, ((mkRat (74257) 500000))⟩,
    ⟨278, true, ((mkRat (16409) 125000))⟩,
    ⟨389, true, ((mkRat (749) 3125))⟩,
    ⟨789, true, ((mkRat (156303) 1000000))⟩,
    ⟨126, true, ((mkRat (51549) 500000))⟩,
    ⟨178, false, ((mkRat (635793) 1000000))⟩,
    ⟨138, true, ((mkRat (277353) 500000))⟩,
    ⟨26, true, ((mkRat (200777) 1000000))⟩,
    ⟨46, true, ((mkRat (36459) 125000))⟩,
    ⟨268, true, ((mkRat (8677) 40000))⟩,
    ⟨267, true, ((mkRat (141591) 1000000))⟩,
    ⟨78, true, ((mkRat (2653) 6250))⟩,
    ⟨249, true, ((mkRat (146713) 1000000))⟩,
    ⟨178, true, ((mkRat (6287) 15625))⟩,
    ⟨278, true, ((mkRat (3669) 25000))⟩,
    ⟨168, true, ((mkRat (214069) 1000000))⟩,
    ⟨89, true, ((mkRat (3579) 15625))⟩,
    ⟨289, true, ((mkRat (23813) 125000))⟩,
    ⟨17, false, ((mkRat (199517) 250000))⟩,
    ⟨24, true, ((mkRat (585449) 1000000))⟩,
    ⟨37, true, ((mkRat (41731) 200000))⟩,
    ⟨38, true, ((mkRat (674737) 1000000))⟩,
    ⟨39, true, ((mkRat (695807) 1000000))⟩,
    ⟨48, true, ((mkRat (121357) 200000))⟩,
    ⟨127, true, ((mkRat (337689) 1000000))⟩,
    ⟨128, true, ((mkRat (133523) 250000))⟩,
    ⟨148, true, ((mkRat (167257) 500000))⟩,
    ⟨248, true, ((mkRat (430217) 1000000))⟩,
    ⟨348, true, ((mkRat (243617) 500000))⟩,
    ⟨478, true, ((mkRat (342303) 1000000))⟩,
    ⟨468, true, ((mkRat (367633) 1000000))⟩,
    ⟨346, true, ((mkRat (174403) 1000000))⟩,
    ⟨368, true, ((mkRat (277567) 1000000))⟩,
    ⟨369, true, ((mkRat (211777) 1000000))⟩,
    ⟨146, true, ((mkRat (9623) 50000))⟩,
    ⟨349, false, ((mkRat (469) 2000))⟩,
    ⟨789, true, ((mkRat (159843) 1000000))⟩,
    ⟨367, true, ((mkRat (77287) 500000))⟩,
    ⟨36, true, ((mkRat (246873) 1000000))⟩,
    ⟨289, true, ((mkRat (25267) 125000))⟩,
    ⟨379, true, ((mkRat (85459) 500000))⟩,
    ⟨19, true, ((mkRat (48331) 250000))⟩,
    ⟨49, true, ((mkRat (144789) 500000))⟩,
    ⟨149, true, ((mkRat (37931) 250000))⟩,
    ⟨48, true, ((mkRat (305817) 500000))⟩,
    ⟨124, true, ((mkRat (194279) 500000))⟩,
    ⟨137, true, ((mkRat (170287) 500000))⟩,
    ⟨148, true, ((mkRat (84431) 250000))⟩,
    ⟨248, true, ((mkRat (441849) 1000000))⟩,
    ⟨478, true, ((mkRat (345843) 1000000))⟩,
    ⟨16, true, ((mkRat (146157) 1000000))⟩,
    ⟨18, true, ((mkRat (321267) 1000000))⟩,
    ⟨234, true, ((mkRat (42487) 200000))⟩,
    ⟨239, true, ((mkRat (9781) 62500))⟩,
    ⟨347, true, ((mkRat (125709) 500000))⟩,
    ⟨238, true, ((mkRat (146901) 1000000))⟩,
    ⟨134, true, ((mkRat (7758) 15625))⟩,
    ⟨348, true, ((mkRat (498359) 1000000))⟩,
    ⟨349, true, ((mkRat (16651) 100000))⟩,
    ⟨49, true, ((mkRat (75599) 250000))⟩,
    ⟨147, true, ((mkRat (81601) 200000))⟩,
    ⟨149, true, ((mkRat (8141) 50000))⟩,
    ⟨346, true, ((mkRat (176429) 1000000))⟩,
    ⟨389, true, ((mkRat (251581) 1000000))⟩,
    ⟨789, true, ((mkRat (83779) 500000))⟩,
    ⟨126, true, ((mkRat (27433) 250000))⟩,
    ⟨178, false, ((mkRat (31061) 50000))⟩,
    ⟨138, true, ((mkRat (619121) 1000000))⟩,
    ⟨26, true, ((mkRat (210831) 1000000))⟩,
    ⟨46, true, ((mkRat (153607) 500000))⟩,
    ⟨268, true, ((mkRat (236933) 1000000))⟩,
    ⟨247, true, ((mkRat (330829) 1000000))⟩,
    ⟨169, true, ((mkRat (155643) 1000000))⟩,
    ⟨267, true, ((mkRat (15931) 100000))⟩,
    ⟨467, true, ((mkRat (64181) 250000))⟩,
    ⟨78, true, ((mkRat (470269) 1000000))⟩,
    ⟨249, true, ((mkRat (6759) 40000))⟩,
    ⟨178, true, ((mkRat (55647) 125000))⟩,
    ⟨349, true, ((mkRat (84023) 500000))⟩,
    ⟨278, true, ((mkRat (32431) 200000))⟩,
    ⟨168, true, ((mkRat (113889) 500000))⟩,
    ⟨89, true, ((mkRat (230753) 1000000))⟩,
    ⟨289, true, ((mkRat (26101) 125000))⟩,
    ⟨17, false, ((mkRat (30127) 40000))⟩,
    ⟨24, true, ((mkRat (122209) 200000))⟩,
    ⟨37, true, ((mkRat (233609) 1000000))⟩,
    ⟨38, true, ((mkRat (142187) 200000))⟩,
    ⟨39, true, ((mkRat (709299) 1000000))⟩,
    ⟨48, true, ((mkRat (626149) 1000000))⟩,
    ⟨127, true, ((mkRat (181021) 500000))⟩,
    ⟨128, true, ((mkRat (574443) 1000000))⟩,
    ⟨139, true, ((mkRat (23021) 50000))⟩,
    ⟨148, true, ((mkRat (17441) 50000))⟩,
    ⟨248, true, ((mkRat (470783) 1000000))⟩,
    ⟨348, true, ((mkRat (512627) 1000000))⟩,
    ⟨478, true, ((mkRat (176779) 500000))⟩,
    ⟨468, true, ((mkRat (383983) 1000000))⟩,
    ⟨368, true, ((mkRat (297827) 1000000))⟩,
    ⟨369, true, ((mkRat (219221) 1000000))⟩,
    ⟨146, true, ((mkRat (19961) 100000))⟩,
    ⟨169, true, ((mkRat (160821) 1000000))⟩,
    ⟨236, true, ((mkRat (26119) 250000))⟩,
    ⟨139, false, ((mkRat (309691) 500000))⟩,
    ⟨349, false, ((mkRat (233053) 1000000))⟩,
    ⟨789, true, ((mkRat (84963) 500000))⟩,
    ⟨367, true, ((mkRat (32577) 200000))⟩,
    ⟨36, true, ((mkRat (253937) 1000000))⟩,
    ⟨239, true, ((mkRat (40423) 250000))⟩,
    ⟨289, true, ((mkRat (109549) 500000))⟩,
    ⟨379, true, ((mkRat (178103) 1000000))⟩,
    ⟨19, true, ((mkRat (201829) 1000000))⟩,
    ⟨49, true, ((mkRat (38471) 125000))⟩,
    ⟨149, true, ((mkRat (16661) 100000))⟩,
    ⟨48, true, ((mkRat (631521) 1000000))⟩,
    ⟨124, true, ((mkRat (201171) 500000))⟩,
    ⟨137, true, ((mkRat (69777) 200000))⟩,
    ⟨148, true, ((mkRat (35261) 100000))⟩,
    ⟨248, true, ((mkRat (481073) 1000000))⟩,
    ⟨478, true, ((mkRat (177963) 500000))⟩,
    ⟨16, true, ((mkRat (38343) 250000))⟩,
    ⟨234, true, ((mkRat (216941) 1000000))⟩,
    ⟨347, true, ((mkRat (269829) 1000000))⟩,
    ⟨238, true, ((mkRat (153179) 1000000))⟩,
    ⟨134, true, ((mkRat (518891) 1000000))⟩,
    ⟨348, true, ((mkRat (105087) 200000))⟩,
    ⟨349, true, ((mkRat (177089) 1000000))⟩,
    ⟨49, true, ((mkRat (318283) 1000000))⟩,
    ⟨147, true, ((mkRat (444901) 1000000))⟩,
    ⟨149, true, ((mkRat (176001) 1000000))⟩,
    ⟨346, true, ((mkRat (11711) 62500))⟩,
    ⟨389, true, ((mkRat (261313) 1000000))⟩,
    ⟨789, true, ((mkRat (175349) 1000000))⟩,
    ⟨126, true, ((mkRat (28637) 250000))⟩,
    ⟨178, false, ((mkRat (608567) 1000000))⟩,
    ⟨138, true, ((mkRat (336781) 500000))⟩,
    ⟨26, true, ((mkRat (218101) 1000000))⟩,
    ⟨46, true, ((mkRat (64019) 200000))⟩,
    ⟨268, true, ((mkRat (127049) 500000))⟩,
    ⟨169, true, ((mkRat (167643) 1000000))⟩,
    ⟨267, true, ((mkRat (2732) 15625))⟩,
    ⟨247, true, ((mkRat (92081) 250000))⟩,
    ⟨467, true, ((mkRat (11317) 40000))⟩,
    ⟨78, true, ((mkRat (125983) 250000))⟩,
    ⟨249, true, ((mkRat (190007) 1000000))⟩,
    ⟨178, true, ((mkRat (478241) 1000000))⟩,
    ⟨349, true, ((mkRat (22893) 125000))⟩,
    ⟨278, true, ((mkRat (8703) 50000))⟩,
    ⟨168, true, ((mkRat (238681) 1000000))⟩,
    ⟨89, true, ((mkRat (232141) 1000000))⟩,
    ⟨289, true, ((mkRat (28397) 125000))⟩,
    ⟨17, false, ((mkRat (716279) 1000000))⟩,
    ⟨24, true, ((mkRat (157799) 250000))⟩,
    ⟨37, true, ((mkRat (12601) 50000))⟩,
    ⟨38, true, ((mkRat (738011) 1000000))⟩,
    ⟨39, true, ((mkRat (724397) 1000000))⟩,
    ⟨48, true, ((mkRat (20107) 31250))⟩,
    ⟨127, true, ((mkRat (95599) 250000))⟩,
    ⟨128, true, ((mkRat (607327) 1000000))⟩,
    ⟨148, true, ((mkRat (362001) 1000000))⟩,
    ⟨248, true, ((mkRat (510183) 1000000))⟩,
    ⟨348, true, ((mkRat (537457) 1000000))⟩,
    ⟨478, true, ((mkRat (361349) 1000000))⟩,
    ⟨468, true, ((mkRat (398057) 1000000))⟩,
    ⟨368, true, ((mkRat (314169) 1000000))⟩,
    ⟨369, true, ((mkRat (228103) 1000000))⟩,
    ⟨146, true, ((mkRat (25909) 125000))⟩,
    ⟨236, true, ((mkRat (104909) 1000000))⟩,
    ⟨139, false, ((mkRat (3869) 6250))⟩,
    ⟨349, false, ((mkRat (231869) 1000000))⟩,
    ⟨389, true, ((mkRat (262241) 1000000))⟩,
    ⟨789, true, ((mkRat (177289) 1000000))⟩,
    ⟨367, true, ((mkRat (5327) 31250))⟩,
    ⟨36, true, ((mkRat (262323) 1000000))⟩,
    ⟨289, true, ((mkRat (937) 4000))⟩,
    ⟨379, true, ((mkRat (22963) 125000))⟩,
    ⟨49, true, ((mkRat (81957) 250000))⟩,
    ⟨149, true, ((mkRat (18213) 100000))⟩,
    ⟨48, true, ((mkRat (652969) 1000000))⟩,
    ⟨124, true, ((mkRat (20741) 50000))⟩,
    ⟨137, true, ((mkRat (22279) 62500))⟩,
    ⟨148, true, ((mkRat (36813) 100000))⟩,
    ⟨248, true, ((mkRat (517257) 1000000))⟩,
    ⟨348, true, ((mkRat (107677) 200000))⟩,
    ⟨478, true, ((mkRat (363289) 1000000))⟩,
    ⟨16, true, ((mkRat (15959) 100000))⟩,
    ⟨234, true, ((mkRat (44053) 200000))⟩,
    ⟨347, true, ((mkRat (143997) 500000))⟩,
    ⟨134, true, ((mkRat (542133) 1000000))⟩,
    ⟨146, true, ((mkRat (26247) 125000))⟩,
    ⟨348, true, ((mkRat (550897) 1000000))⟩,
    ⟨347, false, ((mkRat (16149) 40000))⟩,
    ⟨349, true, ((mkRat (94417) 500000))⟩,
    ⟨49, true, ((mkRat (168257) 500000))⟩,
    ⟨147, true, ((mkRat (481689) 1000000))⟩,
    ⟨149, true, ((mkRat (190681) 1000000))⟩,
    ⟨346, true, ((mkRat (196937) 1000000))⟩,
    ⟨389, true, ((mkRat (136009) 500000))⟩,
    ⟨789, true, ((mkRat (2856) 15625))⟩,
    ⟨126, true, ((mkRat (23693) 200000))⟩,
    ⟨178, false, ((mkRat (297741) 500000))⟩,
    ⟨138, true, ((mkRat (718863) 1000000))⟩,
    ⟨26, true, ((mkRat (8959) 40000))⟩,
    ⟨46, true, ((mkRat (332109) 1000000))⟩,
    ⟨268, true, ((mkRat (268997) 1000000))⟩,
    ⟨168, true, ((mkRat (64739) 250000))⟩,
    ⟨247, true, ((mkRat (406813) 1000000))⟩,
    ⟨467, true, ((mkRat (306499) 1000000))⟩,
    ⟨78, true, ((mkRat (266031) 500000))⟩,
    ⟨249, true, ((mkRat (210307) 1000000))⟩,
    ⟨178, true, ((mkRat (507781) 1000000))⟩,
    ⟨349, true, ((mkRat (4943) 25000))⟩,
    ⟨89, true, ((mkRat (58417) 250000))⟩,
    ⟨389, true, ((mkRat (54633) 200000))⟩,
    ⟨289, true, ((mkRat (244803) 1000000))⟩,
    ⟨17, false, ((mkRat (679491) 1000000))⟩,
    ⟨24, true, ((mkRat (162271) 250000))⟩,
    ⟨37, true, ((mkRat (54037) 200000))⟩,
    ⟨38, true, ((mkRat (763473) 1000000))⟩,
    ⟨39, true, ((mkRat (738973) 1000000))⟩,
    ⟨48, true, ((mkRat (331591) 500000))⟩,
    ⟨128, true, ((mkRat (323209) 500000))⟩,
    ⟨148, true, ((mkRat (376681) 1000000))⟩,
    ⟨248, true, ((mkRat (54811) 100000))⟩,
    ⟨348, true, ((mkRat (112777) 200000))⟩,
    ⟨478, true, ((mkRat (23049) 62500))⟩,
    ⟨468, true, ((mkRat (205079) 500000))⟩,
    ⟨236, true, ((mkRat (26307) 250000))⟩,
    ⟨349, false, ((mkRat (230567) 1000000))⟩,
    ⟨389, true, ((mkRat (137469) 500000))⟩,
    ⟨789, true, ((mkRat (9197) 50000))⟩,
    ⟨367, true, ((mkRat (35487) 200000))⟩,
    ⟨289, true, ((mkRat (125197) 500000))⟩,
    ⟨379, true, ((mkRat (189101) 1000000))⟩,
    ⟨49, true, ((mkRat (6979) 20000))⟩,
    ⟨149, true, ((mkRat (19857) 100000))⟩,
    ⟨48, true, ((mkRat (337809) 500000))⟩,
    ⟨137, true, ((mkRat (72687) 200000))⟩,
    ⟨148, true, ((mkRat (38457) 100000))⟩,
    ⟨248, true, ((mkRat (553701) 1000000))⟩,
    ⟨348, true, ((mkRat (282829) 500000))⟩,
    ⟨478, true, ((mkRat (18497) 50000))⟩,
    ⟨347, true, ((mkRat (76743) 250000))⟩,
    ⟨134, true, ((mkRat (566751) 1000000))⟩,
    ⟨146, true, ((mkRat (112451) 500000))⟩,
    ⟨348, true, ((mkRat (144353) 250000))⟩,
    ⟨347, false, ((mkRat (190419) 500000))⟩,
    ⟨349, true, ((mkRat (100981) 500000))⟩,
    ⟨49, true, ((mkRat (44677) 125000))⟩,
    ⟨147, true, ((mkRat (65129) 125000))⟩,
    ⟨149, true, ((mkRat (51821) 250000))⟩,
    ⟨347, true, ((mkRat (153577) 500000))⟩,
    ⟨389, true, ((mkRat (283543) 1000000))⟩,
    ⟨789, true, ((mkRat (95321) 500000))⟩,
    ⟨126, true, ((mkRat (4881) 40000))⟩,
    ⟨178, false, ((mkRat (582027) 1000000))⟩,
    ⟨138, true, ((mkRat (761067) 1000000))⟩,
    ⟨268, true, ((mkRat (283031) 1000000))⟩,
    ⟨168, true, ((mkRat (143131) 500000))⟩,
    ⟨178, true, ((mkRat (26859) 50000))⟩,
    ⟨349, true, ((mkRat (212801) 1000000))⟩,
    ⟨89, true, ((mkRat (235311) 1000000))⟩,
    ⟨389, true, ((mkRat (287771) 1000000))⟩,
    ⟨38, true, ((mkRat (197497) 250000))⟩,
    ⟨48, true, ((mkRat (685727) 1000000))⟩,
    ⟨148, true, ((mkRat (98321) 250000))⟩,
    ⟨348, true, ((mkRat (148393) 250000))⟩,
    ⟨478, true, ((mkRat (188321) 500000))⟩,
    ⟨349, false, ((mkRat (114583) 500000))⟩,
    ⟨389, true, ((mkRat (28901) 100000))⟩,
    ⟨367, true, ((mkRat (18419) 100000))⟩,
    ⟨789, true, ((mkRat (191553) 1000000))⟩,
    ⟨49, true, ((mkRat (372479) 1000000))⟩,
    ⟨149, true, ((mkRat (216859) 1000000))⟩,
    ⟨48, true, ((mkRat (70079) 100000))⟩,
    ⟨137, true, ((mkRat (37019) 100000))⟩,
    ⟨148, true, ((mkRat (402859) 1000000))⟩,
    ⟨348, true, ((mkRat (594811) 1000000))⟩,
    ⟨478, true, ((mkRat (377553) 1000000))⟩,
    ⟨347, true, ((mkRat (8181) 25000))⟩,
    ⟨134, true, ((mkRat (593987) 1000000))⟩,
    ⟨348, true, ((mkRat (75943) 125000))⟩,
    ⟨347, false, ((mkRat (356837) 1000000))⟩,
    ⟨349, true, ((mkRat (27153) 125000))⟩,
    ⟨147, true, ((mkRat (566149) 1000000))⟩,
    ⟨149, true, ((mkRat (226959) 1000000))⟩,
    ⟨478, true, ((mkRat (379353) 1000000))⟩,
    ⟨178, true, ((mkRat (5411) 10000))⟩,
    ⟨178, false, ((mkRat (113483) 200000))⟩,
    ⟨138, true, ((mkRat (202029) 250000))⟩,
    ⟨137, false, ((mkRat (363121) 1000000))⟩]
theorem ppmp_node_rmpppppppEndRecords_eq : ppmp_node_rmpppppppEndRecords = ppmp_node_rmpppppppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmpppppppEndArea0_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea1_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea2_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea3_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea4_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea5_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea6_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea7_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea8_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea9_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea10_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea11_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea12_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea13_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea14_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea15_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea16_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea17_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea18_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea19_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea20_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea21_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea22_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea23_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea24_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (288,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea25_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (300,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea26_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (312,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea27_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (324,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea28_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (336,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea29_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (348,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea30_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (360,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea31_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (372,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea32_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (384,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea33_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (396,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea34_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (408,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea35_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (420,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea36_checked :
    ppmp_node_rmpppppppEnd.area.checkSlice .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 ppmp_node_rmpppppppEndRecords (432,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppppEndArea_checked :
    ppmp_node_rmpppppppEnd.area.check .ppmp ppmp_node_rmpppppppEndInput ppmp_node_rmpppppppEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmpppppppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12)] ppmp_node_rmpppppppEndRecords_eq (by decide +kernel) ppmp_node_rmpppppppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppppppEndArea0_checked, ppmp_node_rmpppppppEndArea1_checked, ppmp_node_rmpppppppEndArea2_checked, ppmp_node_rmpppppppEndArea3_checked, ppmp_node_rmpppppppEndArea4_checked, ppmp_node_rmpppppppEndArea5_checked, ppmp_node_rmpppppppEndArea6_checked, ppmp_node_rmpppppppEndArea7_checked, ppmp_node_rmpppppppEndArea8_checked, ppmp_node_rmpppppppEndArea9_checked, ppmp_node_rmpppppppEndArea10_checked, ppmp_node_rmpppppppEndArea11_checked, ppmp_node_rmpppppppEndArea12_checked, ppmp_node_rmpppppppEndArea13_checked, ppmp_node_rmpppppppEndArea14_checked, ppmp_node_rmpppppppEndArea15_checked, ppmp_node_rmpppppppEndArea16_checked, ppmp_node_rmpppppppEndArea17_checked, ppmp_node_rmpppppppEndArea18_checked, ppmp_node_rmpppppppEndArea19_checked, ppmp_node_rmpppppppEndArea20_checked, ppmp_node_rmpppppppEndArea21_checked, ppmp_node_rmpppppppEndArea22_checked, ppmp_node_rmpppppppEndArea23_checked, ppmp_node_rmpppppppEndArea24_checked, ppmp_node_rmpppppppEndArea25_checked, ppmp_node_rmpppppppEndArea26_checked, ppmp_node_rmpppppppEndArea27_checked, ppmp_node_rmpppppppEndArea28_checked, ppmp_node_rmpppppppEndArea29_checked, ppmp_node_rmpppppppEndArea30_checked, ppmp_node_rmpppppppEndArea31_checked, ppmp_node_rmpppppppEndArea32_checked, ppmp_node_rmpppppppEndArea33_checked, ppmp_node_rmpppppppEndArea34_checked, ppmp_node_rmpppppppEndArea35_checked, ppmp_node_rmpppppppEndArea36_checked]

theorem ppmp_node_rmpppppppEnd_checked : ppmp_node_rmpppppppEnd.check .ppmp ppmp_node_rmpppppppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmpppppppEndSigns_checked ppmp_node_rmpppppppEndArea_checked
  rw [← ppmp_node_rmpppppppEndRecords_eq]
  decide +kernel

def ppmp_node_rmppppppp : Branch :=
  .area ppmp_node_rmpppppppEnd

theorem ppmp_node_rmppppppp_checked : ppmp_node_rmppppppp.check .ppmp [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmpppppppEnd.check .ppmp ppmp_node_rmpppppppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmpppppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
