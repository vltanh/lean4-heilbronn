module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppppppm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppppppmStage0 : Stage :=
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
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 8, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (17299028007) 100000000000))),
    (.floor (0, 1, 3) false, ((mkRat (83313) 200000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (2149225461) 6250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (95006783799) 100000000000))),
    (.floor (0, 3, 8) true, ((mkRat (518479897677) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (8633803343) 12500000000))),
    (.floor (0, 4, 9) false, ((mkRat (2397905281) 12500000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (19330306091) 100000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (49419208243) 50000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47219253577) 50000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (82641281069) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (12098449729) 12500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (368745498709) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (2608733631) 4000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (248083) 500000))),
    (.cap (1, 3, 8) true .box, ((mkRat (33357854213) 40000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (443663958713) 1000000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (135716192791) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (163421548703) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (110736064461) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (62897389047) 100000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (12352917141) 25000000000)))], #[⟨.relation (.fan (1, 4, 8) 9), [38, 28, 16], ⟨areaIndex (1, 4, 9), false, ((mkRat (4026) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [11, 3, 15, 1, 36], ⟨areaIndex (0, 1, 6), true, ((mkRat (71267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [20, 1, 11, 5, 35], ⟨areaIndex (0, 3, 6), true, ((mkRat (194879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 5, 21, 4, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (148397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [22, 47, 24, 5, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (687) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [22, 2, 14, 5, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (197301) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [22, 2, 14, 5, 35], ⟨areaIndex (0, 4, 8), true, ((mkRat (446217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [26, 2, 14, 7, 34], ⟨areaIndex (1, 4, 7), true, ((mkRat (148241) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [48, 50, 26, 5, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (337211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [48, 8, 27, 5, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (118521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [53, 14, 28, 49, 42], ⟨areaIndex (1, 4, 9), true, ((mkRat (110919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [24, 51, 26, 12, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (9709) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [24, 51, 26, 12, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (7437) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [24, 50, 26, 6, 42], ⟨areaIndex (0, 7, 8), true, ((mkRat (73991) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [26, 16, 28, 56, 38], ⟨areaIndex (7, 8, 9), true, ((mkRat (108369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [53, 16, 28, 13, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (143479) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [25, 1, 10, 49, 50, 11, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (233129) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 5, 16, 2, 59, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (107669) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 58, 55, 61, 47, 28, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (31039) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [51, 33, 29], ⟨areaIndex (0, 1, 7), false, ((mkRat (432349) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [52, 5, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (549787) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [53, 5, 32], ⟨areaIndex (0, 4, 9), true, ((mkRat (3784) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 65, 61], ⟨areaIndex (0, 4, 8), true, ((mkRat (275257) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 54, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (296919) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [53, 62, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (91679) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 58], ⟨areaIndex (4, 7, 8), true, ((mkRat (294369) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 6, 3, 7, 8) true)) ⟨areaIndex (4, 6, 8), areaIndex (4, 7, 8), areaIndex (4, 6, 7), (mkRat (1023) 1000)⟩, [25, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (1803) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [63, 15, 9, 45, 66, 67, 69], ⟨areaIndex (4, 6, 8), true, ((mkRat (20137) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [33, 70, 9, 60, 4, 17, 18], ⟨areaIndex (2, 3, 6), true, ((mkRat (13859) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [34, 28, 61, 65, 5, 42], ⟨areaIndex (3, 4, 9), false, ((mkRat (1231) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [34, 28, 61, 65, 64, 68], ⟨areaIndex (3, 8, 9), true, ((mkRat (88203) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 61, 65, 57, 69], ⟨areaIndex (7, 8, 9), true, ((mkRat (61637) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 3, false⟩, [38, 28, 16, 54, 1, 5, 64], ⟨areaIndex (0, 3, 9), true, ((mkRat (561703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [38, 28, 16, 54, 2, 34], ⟨areaIndex (0, 4, 9), false, ((mkRat (204407) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 7, false⟩, [38, 28, 16, 54, 3, 7, 57], ⟨areaIndex (0, 7, 9), true, ((mkRat (388751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 7, false⟩, [38, 28, 16, 54, 12, 55, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (145057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [40, 20, 19, 72, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (150413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [42, 28, 74, 53, 5, 66], ⟨areaIndex (0, 4, 9), true, ((mkRat (244213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [42, 28, 74, 53, 49, 67], ⟨areaIndex (1, 4, 9), true, ((mkRat (22859) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 7, 8, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (110736064461) 250000000000))⟩, ⟨.seed (.cost (1, 3, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 7) false .box), ((mkRat (12190922517) 20000000000))⟩⟩) ⟨areaIndex (1, 3, 7), areaIndex (1, 3, 4), areaIndex (3, 4, 7), (mkRat (1156) 625)⟩, [12, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (90311) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 81, 61], ⟨areaIndex (0, 4, 8), true, ((mkRat (552551) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 82, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (60059) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [72, 19, 20], ⟨areaIndex (2, 3, 4), true, ((mkRat (37109) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [53, 74, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (387927) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 75], ⟨areaIndex (4, 7, 8), true, ((mkRat (154637) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 5, 83, 4, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (160863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [53, 89, 79, 5, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (23729) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [87, 2, 85, 5, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (435771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [88, 2, 85, 7, 34], ⟨areaIndex (1, 4, 7), true, ((mkRat (80061) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [90, 84, 88, 5, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (102989) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [90, 81, 27, 5, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (69593) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [94, 84, 28, 5, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (262751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [94, 85, 28, 91, 42], ⟨areaIndex (1, 4, 9), true, ((mkRat (26177) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [94, 61, 28, 76, 77], ⟨areaIndex (3, 8, 9), true, ((mkRat (100547) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [27, 61, 28, 78, 77], ⟨areaIndex (7, 8, 9), true, ((mkRat (68711) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [71, 1, 10, 91, 84, 11, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (271153) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [89, 28, 24, 95, 64, 27, 73], ⟨areaIndex (0, 7, 8), true, ((mkRat (183847) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 5, 16, 2, 97, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (111777) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [92, 33, 29], ⟨areaIndex (0, 1, 7), false, ((mkRat (105117) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [90, 5, 33], ⟨areaIndex (0, 3, 7), true, ((mkRat (172023) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [93, 5, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (156133) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [94, 5, 32], ⟨areaIndex (0, 4, 9), true, ((mkRat (262841) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [94, 5, 77], ⟨areaIndex (0, 3, 9), true, ((mkRat (680439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 105, 101], ⟨areaIndex (0, 4, 8), true, ((mkRat (115879) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 96, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (63377) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [94, 97, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (1354) 3125))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 98], ⟨areaIndex (4, 7, 8), true, ((mkRat (161711) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 6, 3, 7, 8) true)) ⟨areaIndex (4, 6, 8), areaIndex (4, 7, 8), areaIndex (4, 6, 7), (mkRat (1023) 1000)⟩, [71, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (16657) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [102, 15, 9, 80, 107, 108, 110], ⟨areaIndex (4, 6, 8), true, ((mkRat (69417) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [33, 111, 9, 99, 4, 86, 18], ⟨areaIndex (2, 3, 6), true, ((mkRat (112589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [34, 28, 101, 105, 5, 42], ⟨areaIndex (3, 4, 9), false, ((mkRat (239193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [34, 28, 101, 105, 104, 109], ⟨areaIndex (3, 8, 9), true, ((mkRat (105047) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 101, 105, 100, 110], ⟨areaIndex (7, 8, 9), true, ((mkRat (28881) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 7, false⟩, [38, 28, 16, 96, 12, 90, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (76143) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [42, 28, 115, 94, 5, 107], ⟨areaIndex (0, 4, 9), true, ((mkRat (268691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [42, 28, 115, 94, 91, 108], ⟨areaIndex (1, 4, 9), true, ((mkRat (33639) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 118, 101], ⟨areaIndex (0, 4, 8), true, ((mkRat (117049) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 119, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (80139) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [113, 19, 20], ⟨areaIndex (2, 3, 4), true, ((mkRat (298589) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [94, 115, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (11057) 25000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 116], ⟨areaIndex (4, 7, 8), true, ((mkRat (66081) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [94, 103, 117, 5, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (51011) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [123, 2, 121, 5, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (468727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [125, 120, 124, 5, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (55963) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [125, 118, 27, 5, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (147933) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [128, 120, 28, 5, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (69531) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [125, 121, 124, 126, 42], ⟨areaIndex (1, 4, 7), true, ((mkRat (43777) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [128, 121, 28, 126, 42], ⟨areaIndex (1, 4, 9), true, ((mkRat (144699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [24, 120, 124, 104, 42], ⟨areaIndex (0, 7, 8), true, ((mkRat (82921) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [124, 101, 28, 132, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (152437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [128, 101, 28, 106, 77], ⟨areaIndex (3, 8, 9), true, ((mkRat (117843) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [112, 1, 10, 126, 120, 11, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (290909) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [103, 28, 24, 129, 104, 27, 114], ⟨areaIndex (0, 7, 8), true, ((mkRat (417843) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 5, 16, 2, 134, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (228487) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [130, 33, 29], ⟨areaIndex (0, 1, 7), false, ((mkRat (202741) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [125, 5, 33], ⟨areaIndex (0, 3, 7), true, ((mkRat (37247) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [127, 5, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (16507) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [128, 5, 77], ⟨areaIndex (0, 3, 9), true, ((mkRat (344593) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 129, 137], ⟨areaIndex (0, 4, 8), true, ((mkRat (599611) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 131, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (330699) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [128, 134, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (476619) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 133], ⟨areaIndex (4, 7, 8), true, ((mkRat (338437) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 6, 3, 7, 8) true)) ⟨areaIndex (4, 6, 8), areaIndex (4, 7, 8), areaIndex (4, 6, 7), (mkRat (1023) 1000)⟩, [112, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (2243) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [138, 15, 9, 80, 142, 143, 145], ⟨areaIndex (4, 6, 8), true, ((mkRat (90743) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [30, 20, 135, 46, 136, 24, 145], ⟨areaIndex (6, 7, 8), true, ((mkRat (85979) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [33, 146, 9, 135, 4, 122, 18], ⟨areaIndex (2, 3, 6), true, ((mkRat (56377) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 137, 129, 136, 145], ⟨areaIndex (7, 8, 9), true, ((mkRat (19693) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 7, false⟩, [38, 28, 16, 131, 12, 125, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (31053) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [42, 28, 134, 128, 5, 142], ⟨areaIndex (0, 4, 9), true, ((mkRat (281503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [42, 28, 134, 128, 126, 143], ⟨areaIndex (1, 4, 9), true, ((mkRat (29417) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 152, 137], ⟨areaIndex (0, 4, 8), true, ((mkRat (60299) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 153, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (66617) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [149, 19, 20], ⟨areaIndex (2, 3, 4), true, ((mkRat (149377) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 150], ⟨areaIndex (4, 7, 8), true, ((mkRat (42943) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [128, 139, 151, 5, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (105917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [144, 2, 155, 5, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (489197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [158, 152, 27, 5, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (152899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [160, 154, 28, 5, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (287059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [158, 155, 157, 159, 42], ⟨areaIndex (1, 4, 7), true, ((mkRat (189689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [160, 155, 28, 159, 42], ⟨areaIndex (1, 4, 9), true, ((mkRat (153303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [24, 154, 157, 140, 42], ⟨areaIndex (0, 7, 8), true, ((mkRat (449801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [157, 137, 28, 164, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (163157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [160, 137, 28, 141, 77], ⟨areaIndex (3, 8, 9), true, ((mkRat (60559) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [147, 1, 10, 159, 154, 11, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (151553) 500000))⟩⟩,
    ⟨.relation (.six 6 7 1 3 4 8), [159, 148, 144, 15, 155, 23, 37], ⟨areaIndex (4, 6, 7), true, ((mkRat (191167) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 5, 16, 2, 166, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (229421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [162, 33, 29], ⟨areaIndex (0, 1, 7), false, ((mkRat (390901) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [144, 5, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (137839) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [160, 5, 77], ⟨areaIndex (0, 3, 9), true, ((mkRat (86769) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 161, 169], ⟨areaIndex (0, 4, 8), true, ((mkRat (15237) 25000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 163, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (339303) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [160, 166, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (97627) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 165], ⟨areaIndex (4, 7, 8), true, ((mkRat (349157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [170, 15, 9, 80, 173, 174, 176], ⟨areaIndex (4, 6, 8), true, ((mkRat (373337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [30, 20, 167, 46, 164, 24, 176], ⟨areaIndex (6, 7, 8), true, ((mkRat (88539) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [33, 168, 9, 167, 4, 156, 18], ⟨areaIndex (2, 3, 6), true, ((mkRat (11277) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 169, 161, 164, 176], ⟨areaIndex (7, 8, 9), true, ((mkRat (82669) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [42, 28, 166, 160, 5, 173], ⟨areaIndex (0, 4, 9), true, ((mkRat (288637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [42, 28, 166, 160, 159, 174], ⟨areaIndex (1, 4, 9), true, ((mkRat (77407) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 181, 169], ⟨areaIndex (0, 4, 8), true, ((mkRat (305529) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 182, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (170407) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [179, 19, 20], ⟨areaIndex (2, 3, 4), true, ((mkRat (29877) 100000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 180], ⟨areaIndex (4, 7, 8), true, ((mkRat (175669) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [175, 12, 24, 159, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (217861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [175, 2, 184, 5, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (250303) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [187, 181, 27, 5, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (78129) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [189, 183, 28, 5, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (73071) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [187, 184, 186, 188, 42], ⟨areaIndex (1, 4, 7), true, ((mkRat (198841) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [189, 184, 28, 188, 42], ⟨areaIndex (1, 4, 9), true, ((mkRat (158689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [24, 183, 186, 171, 42], ⟨areaIndex (0, 7, 8), true, ((mkRat (475327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [186, 169, 28, 193, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (33847) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [189, 169, 28, 172, 77], ⟨areaIndex (3, 8, 9), true, ((mkRat (307) 1250))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [177, 1, 10, 188, 183, 11, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (38807) 125000))⟩⟩,
    ⟨.relation (.six 6 7 1 3 4 8), [188, 178, 175, 15, 184, 23, 37], ⟨areaIndex (4, 6, 7), true, ((mkRat (9937) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 5, 16, 2, 195, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (229901) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [191, 33, 29], ⟨areaIndex (0, 1, 7), false, ((mkRat (381749) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [175, 5, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (700711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [189, 5, 77], ⟨areaIndex (0, 3, 9), true, ((mkRat (697511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 190, 198], ⟨areaIndex (0, 4, 8), true, ((mkRat (123037) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 192, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (344689) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [189, 195, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (247429) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 194], ⟨areaIndex (4, 7, 8), true, ((mkRat (71047) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [199, 15, 9, 80, 202, 203, 205], ⟨areaIndex (4, 6, 8), true, ((mkRat (75943) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [33, 197, 9, 196, 4, 185, 18], ⟨areaIndex (2, 3, 6), true, ((mkRat (112771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 198, 190, 193, 205], ⟨areaIndex (7, 8, 9), true, ((mkRat (170679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [42, 28, 195, 189, 5, 202], ⟨areaIndex (0, 4, 9), true, ((mkRat (293309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [42, 28, 195, 189, 188, 203], ⟨areaIndex (1, 4, 9), true, ((mkRat (159651) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 209, 198], ⟨areaIndex (0, 4, 8), true, ((mkRat (61621) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 210, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (345651) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [207, 19, 20], ⟨areaIndex (2, 3, 4), true, ((mkRat (298771) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 208], ⟨areaIndex (4, 7, 8), true, ((mkRat (356679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [204, 12, 24, 188, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (221383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [204, 2, 212, 5, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (101537) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [215, 209, 27, 5, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (158377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [217, 211, 28, 5, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (295639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [215, 212, 214, 216, 42], ⟨areaIndex (1, 4, 7), true, ((mkRat (204779) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [217, 212, 28, 216, 42], ⟨areaIndex (1, 4, 9), true, ((mkRat (162101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [24, 211, 214, 200, 42], ⟨areaIndex (0, 7, 8), true, ((mkRat (61059) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [214, 198, 28, 221, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (86393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [217, 198, 28, 201, 77], ⟨areaIndex (3, 8, 9), true, ((mkRat (247739) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [206, 1, 10, 216, 211, 11, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (157503) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 5, 16, 2, 223, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (115103) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [219, 33, 29], ⟨areaIndex (0, 1, 7), false, ((mkRat (375811) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [204, 5, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (353717) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [217, 5, 77], ⟨areaIndex (0, 3, 9), true, ((mkRat (69963) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 218, 225], ⟨areaIndex (0, 4, 8), true, ((mkRat (123769) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 220, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (348101) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [217, 223, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (124779) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 222], ⟨areaIndex (4, 7, 8), true, ((mkRat (179393) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [226, 15, 9, 80, 229, 230, 232], ⟨areaIndex (4, 6, 8), true, ((mkRat (383739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, true⟩, [30, 20, 224, 46, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (151099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 225, 218, 221, 232], ⟨areaIndex (7, 8, 9), true, ((mkRat (21699) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [42, 28, 223, 217, 5, 229], ⟨areaIndex (0, 4, 9), true, ((mkRat (296303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [42, 28, 223, 217, 216, 230], ⟨areaIndex (1, 4, 9), true, ((mkRat (81359) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 236, 225], ⟨areaIndex (0, 4, 8), true, ((mkRat (619509) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 237, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (174359) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 235], ⟨areaIndex (4, 7, 8), true, ((mkRat (44949) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [231, 12, 24, 216, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (223597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [231, 2, 239, 5, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (512173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [241, 236, 27, 5, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (7987) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [243, 238, 28, 5, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (297813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [241, 239, 240, 242, 42], ⟨areaIndex (1, 4, 7), true, ((mkRat (208391) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [243, 239, 28, 242, 42], ⟨areaIndex (1, 4, 9), true, ((mkRat (164293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [24, 238, 240, 227, 42], ⟨areaIndex (0, 7, 8), true, ((mkRat (496049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [240, 225, 28, 247, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (174799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [243, 225, 28, 228, 77], ⟨areaIndex (3, 8, 9), true, ((mkRat (249107) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [233, 1, 10, 242, 238, 11, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (79471) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 5, 16, 2, 249, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (230401) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [245, 33, 29], ⟨areaIndex (0, 1, 7), false, ((mkRat (372199) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [231, 5, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (177923) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [243, 5, 77], ⟨areaIndex (0, 3, 9), true, ((mkRat (700993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 244, 251], ⟨areaIndex (0, 4, 8), true, ((mkRat (310607) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 246, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (350293) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [243, 249, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (501847) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 248], ⟨areaIndex (4, 7, 8), true, ((mkRat (360799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [252, 15, 9, 234, 255, 256, 258], ⟨areaIndex (4, 6, 8), true, ((mkRat (12071) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, true⟩, [30, 20, 250, 46, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (19039) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 251, 244, 247, 258], ⟨areaIndex (7, 8, 9), true, ((mkRat (175271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [42, 28, 249, 243, 5, 255], ⟨areaIndex (0, 4, 9), true, ((mkRat (149123) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [42, 28, 249, 243, 242, 256], ⟨areaIndex (1, 4, 9), true, ((mkRat (164693) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 262, 251], ⟨areaIndex (0, 4, 8), true, ((mkRat (621647) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 263, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (350693) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 261], ⟨areaIndex (4, 7, 8), true, ((mkRat (361271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [257, 12, 24, 242, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (225011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [257, 2, 265, 5, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (257531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [267, 262, 27, 5, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (10039) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [269, 264, 28, 5, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (299229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [267, 265, 266, 268, 42], ⟨areaIndex (1, 4, 7), true, ((mkRat (4213) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [269, 265, 28, 268, 42], ⟨areaIndex (1, 4, 9), true, ((mkRat (33143) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [24, 264, 266, 253, 42], ⟨areaIndex (0, 7, 8), true, ((mkRat (500699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [266, 251, 28, 273, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (35201) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [269, 251, 28, 254, 77], ⟨areaIndex (3, 8, 9), true, ((mkRat (31249) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [259, 1, 10, 268, 264, 11, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (31971) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 5, 16, 2, 275, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (230527) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [271, 33, 29], ⟨areaIndex (0, 1, 7), false, ((mkRat (18497) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [257, 5, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (714423) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [269, 5, 77], ⟨areaIndex (0, 3, 9), true, ((mkRat (701877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 270, 277], ⟨areaIndex (0, 4, 8), true, ((mkRat (155689) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 272, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (70343) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [269, 275, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (7869) 15625))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 274], ⟨areaIndex (4, 7, 8), true, ((mkRat (72401) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [278, 15, 9, 260, 281, 282, 284], ⟨areaIndex (4, 6, 8), true, ((mkRat (193951) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, true⟩, [30, 20, 276, 46, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (153081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 277, 270, 273, 284], ⟨areaIndex (7, 8, 9), true, ((mkRat (22037) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [42, 28, 275, 269, 5, 281], ⟨areaIndex (0, 4, 9), true, ((mkRat (299513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [42, 28, 275, 269, 268, 282], ⟨areaIndex (1, 4, 9), true, ((mkRat (20747) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 288, 277], ⟨areaIndex (0, 4, 8), true, ((mkRat (1947) 3125))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 289, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (43997) 125000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 287], ⟨areaIndex (4, 7, 8), true, ((mkRat (45287) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [283, 12, 24, 268, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (9037) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [283, 2, 291, 5, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (258469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 8⟩), [285, 2, 291, 276, 34], ⟨areaIndex (1, 4, 6), true, ((mkRat (403) 2000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [42, 33, 292, 5, 290], ⟨areaIndex (3, 4, 7), false, ((mkRat (424633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [293, 288, 27, 5, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (80601) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [297, 290, 28, 5, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (150079) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [293, 291, 292, 294, 42], ⟨areaIndex (1, 4, 7), true, ((mkRat (42419) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [297, 291, 28, 294, 42], ⟨areaIndex (1, 4, 9), true, ((mkRat (166643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [24, 290, 292, 279, 42], ⟨areaIndex (0, 7, 8), true, ((mkRat (251819) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [292, 277, 28, 301, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (176757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [297, 277, 28, 280, 77], ⟨areaIndex (3, 8, 9), true, ((mkRat (31321) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [285, 1, 10, 294, 290, 11, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (320889) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [292, 11, 24, 295, 283, 15, 296], ⟨areaIndex (1, 6, 8), true, ((mkRat (14611) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 5, 16, 2, 303, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (230609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [299, 33, 29], ⟨areaIndex (0, 1, 7), false, ((mkRat (73699) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [283, 5, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (22381) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [297, 5, 77], ⟨areaIndex (0, 3, 9), true, ((mkRat (140491) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 298, 306], ⟨areaIndex (0, 4, 8), true, ((mkRat (623767) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 300, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (352643) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [297, 303, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (50477) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 302], ⟨areaIndex (4, 7, 8), true, ((mkRat (362757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [307, 15, 9, 286, 310, 311, 313], ⟨areaIndex (4, 6, 8), true, ((mkRat (97239) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 306, 298, 301, 313], ⟨areaIndex (7, 8, 9), true, ((mkRat (88471) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [42, 28, 303, 297, 5, 310], ⟨areaIndex (0, 4, 9), true, ((mkRat (37543) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [42, 28, 303, 297, 294, 311], ⟨areaIndex (1, 4, 9), true, ((mkRat (83407) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 316, 306], ⟨areaIndex (0, 4, 8), true, ((mkRat (623953) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 317, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (176407) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 315], ⟨areaIndex (4, 7, 8), true, ((mkRat (181471) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [308, 2, 318, 1, 30], ⟨areaIndex (0, 1, 8), true, ((mkRat (8259) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [11, 321, 305, 1, 37], ⟨areaIndex (0, 1, 6), true, ((mkRat (76807) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [312, 12, 24, 294, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (5663) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [213, 24, 18, 312, 296], ⟨areaIndex (2, 3, 8), true, ((mkRat (35197) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [312, 2, 319, 5, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (518163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 8⟩), [314, 2, 319, 304, 34], ⟨areaIndex (1, 4, 6), true, ((mkRat (202561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [42, 33, 320, 5, 318], ⟨areaIndex (3, 4, 7), false, ((mkRat (105757) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [323, 316, 27, 5, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (8079) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [328, 318, 28, 5, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (300767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [42, 77, 328, 318, 5], ⟨areaIndex (4, 8, 9), false, ((mkRat (164531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [323, 319, 320, 325, 42], ⟨areaIndex (1, 4, 7), true, ((mkRat (426063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [328, 319, 28, 325, 42], ⟨areaIndex (1, 4, 9), true, ((mkRat (167251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [24, 318, 320, 308, 42], ⟨areaIndex (0, 7, 8), true, ((mkRat (505527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [320, 306, 28, 333, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (88619) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [328, 306, 28, 309, 77], ⟨areaIndex (3, 8, 9), true, ((mkRat (50189) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [314, 1, 10, 325, 318, 11, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (160827) 500000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [320, 11, 24, 326, 312, 15, 327], ⟨areaIndex (1, 6, 8), true, ((mkRat (58823) 250000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [320, 46, 333, 20, 318, 23, 33], ⟨areaIndex (3, 6, 8), true, ((mkRat (36321) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 5, 16, 2, 335, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (230663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [325, 30, 29], ⟨areaIndex (0, 1, 3), false, ((mkRat (26541) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [331, 33, 29], ⟨areaIndex (0, 1, 7), false, ((mkRat (735117) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [312, 5, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (358673) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 329, 339], ⟨areaIndex (0, 4, 8), true, ((mkRat (62443) 100000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 332, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (353251) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [328, 335, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (20221) 40000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 334], ⟨areaIndex (4, 7, 8), true, ((mkRat (181619) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [341, 15, 9, 322, 343, 344, 346], ⟨areaIndex (4, 6, 8), true, ((mkRat (97411) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [37, 338, 337, 11, 1, 321], ⟨areaIndex (0, 1, 6), true, ((mkRat (154371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 6, false⟩, [38, 28, 16, 332, 348, 336, 10], ⟨areaIndex (0, 6, 9), true, ((mkRat (76897) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 3, 7, false⟩, [38, 28, 16, 332, 12, 323, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (159977) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 342 (0, 3, 8) true, [((mkRat (-358673) 500000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 340 (0, 1, 3) false, [((mkRat (26541) 40000), []), (-1, [0])]⟩,
    ⟨.endpoint 343 (0, 4, 8) false, [((mkRat (-62443) 100000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 18 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 324 (2, 3, 8) true, [((mkRat (-35197) 200000), []), (1, [1, 2]), (-1, [1, 11]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 24 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 345 (3, 4, 8) false, [((mkRat (-60221) 40000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 325 (1, 3, 4) true, [((mkRat (481837) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 346 (4, 7, 8) true, [((mkRat (-181619) 500000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 344 (1, 4, 8) false, [((mkRat (-353251) 1000000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 326 (1, 4, 6) false, [((mkRat (-202561) 1000000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 23 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 347 (4, 6, 8) true, [((mkRat (-97411) 250000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 348 (0, 1, 6) false, [((mkRat (-154371) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 350 (3, 7, 9) true, [((mkRat (-159977) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 28 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 330 (4, 8, 9) false, [((mkRat (164531) 1000000), []), (1, [3, 11]), (-1, [3, 13]), (-1, [10]), (1, [10, 13]), (-1, [11, 12]), (1, [12])]⟩,
    ⟨.endpoint 328 (3, 4, 9) false, [((mkRat (-58079) 50000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 27 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 349 (0, 6, 9) true, [((mkRat (-76897) 500000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 339 (0, 8, 9) true, [((mkRat (-230663) 1000000), []), (1, [10, 13]), (-1, [11, 12])]⟩],
    [⟨0, 1, true, ((mkRat (207681) 500000))⟩,
    ⟨0, 2, true, ((mkRat (21667) 200000))⟩,
    ⟨1, 11, true, ((mkRat (96623) 125000))⟩,
    ⟨2, 0, false, ((mkRat (26541) 40000))⟩,
    ⟨3, 10, true, ((mkRat (44209) 62500))⟩,
    ⟨4, 0, true, ((mkRat (417021) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (438) 3125))⟩,
    ⟨5, 1, false, ((mkRat (429143) 500000))⟩,
    ⟨6, 1, false, ((mkRat (34307) 40000))⟩,
    ⟨7, 8, true, ((mkRat (921473) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (213057) 500000))⟩,
    ⟨7, 10, false, ((mkRat (406273) 500000))⟩,
    ⟨8, 11, true, ((mkRat (27833) 31250))⟩,
    ⟨9, 0, false, ((mkRat (589039) 1000000))⟩,
    ⟨10, 3, false, ((mkRat (89801) 500000))⟩,
    ⟨10, 9, false, ((mkRat (229889) 500000))⟩,
    ⟨10, 10, true, ((mkRat (48319) 62500))⟩,
    ⟨10, 11, true, ((mkRat (971029) 1000000))⟩,
    ⟨11, 0, false, ((mkRat (48067) 100000))⟩,
    ⟨12, 6, true, ((mkRat (149399) 500000))⟩,
    ⟨13, 6, false, ((mkRat (735377) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (210253) 500000))⟩,
    ⟨15, 6, true, ((mkRat (321157) 1000000))⟩,
    ⟨16, 2, false, ((mkRat (199467) 1000000))⟩,
    ⟨16, 12, false, ((mkRat (681) 1250))⟩,
    ⟨17, 13, false, ((mkRat (861687) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (88119) 125000))⟩,
    ⟨19, 12, true, ((mkRat (454747) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (768301) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (245259) 500000))⟩,
    ⟨20, 13, true, ((mkRat (102727) 125000))⟩,
    ⟨21, 6, true, ((mkRat (325957) 1000000))⟩],
    [((mkRat (417021) 1000000), (mkRat (48067) 100000)), ((mkRat (207681) 500000), (mkRat (34307) 40000)), ((mkRat (21667) 200000), (mkRat (199467) 1000000)), ((mkRat (438) 3125), (mkRat (89801) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (325957) 1000000), (mkRat (735377) 1000000)), ((mkRat (4048) 15625), (mkRat (210253) 500000)), ((mkRat (921473) 1000000), 1), ((mkRat (213057) 500000), (mkRat (229889) 500000)), ((mkRat (48319) 62500), (mkRat (406273) 500000)), ((mkRat (971029) 1000000), 1), ((mkRat (245259) 500000), (mkRat (681) 1250)), ((mkRat (102727) 125000), (mkRat (861687) 1000000))]⟩⟩

def ppmp_node_rmppppppmEnd : CoordinateLeaf := ⟨ppmp_node_rmppppppmStage0, 22⟩

def ppmp_node_rmppppppmStage0Input : Box := [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]

def ppmp_node_rmppppppmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmppppppmStage0SignData1 : List SignStep := (ppmp_node_rmppppppmStage0.signs.drop 0).take 8
def ppmp_node_rmppppppmStage0Facts1 : List SFact := ppmp_node_rmppppppmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppppmStage0Facts0
theorem ppmp_node_rmppppppmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts0 ppmp_node_rmppppppmStage0SignData1 = some ppmp_node_rmppppppmStage0Facts1 := by
  decide +kernel

def ppmp_node_rmppppppmStage0SignData2 : List SignStep := (ppmp_node_rmppppppmStage0.signs.drop 8).take 8
def ppmp_node_rmppppppmStage0Facts2 : List SFact := ppmp_node_rmppppppmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppppmStage0Facts1
theorem ppmp_node_rmppppppmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts1 ppmp_node_rmppppppmStage0SignData2 = some ppmp_node_rmppppppmStage0Facts2 := by
  decide +kernel

def ppmp_node_rmppppppmStage0SignData3 : List SignStep := (ppmp_node_rmppppppmStage0.signs.drop 16).take 4
def ppmp_node_rmppppppmStage0Facts3 : List SFact := ppmp_node_rmppppppmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppppmStage0Facts2
theorem ppmp_node_rmppppppmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts2 ppmp_node_rmppppppmStage0SignData3 = some ppmp_node_rmppppppmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts0 ppmp_node_rmppppppmStage0.signs = some ppmp_node_rmppppppmStage0Facts3 := by
  let chunks := ppmp_node_rmppppppmStage0SignData1 ++ (ppmp_node_rmppppppmStage0SignData2 ++ (ppmp_node_rmppppppmStage0SignData3))
  have hSteps : chunks = ppmp_node_rmppppppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts0 steps = some ppmp_node_rmppppppmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmppppppmStage0Signs1_checked (replaySigns_compose ppmp_node_rmppppppmStage0Signs2_checked (ppmp_node_rmppppppmStage0Signs3_checked)))

theorem ppmp_node_rmppppppmStage0Seeds0_checked :
    (listSlice ppmp_node_rmppppppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Seeds1_checked :
    (listSlice ppmp_node_rmppppppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Seeds2_checked :
    (listSlice ppmp_node_rmppppppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Seeds3_checked :
    (listSlice ppmp_node_rmppppppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Seeds4_checked :
    (listSlice ppmp_node_rmppppppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Seeds5_checked :
    (listSlice ppmp_node_rmppppppmStage0.area.seeds (40,4)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Seeds_checked : ppmp_node_rmppppppmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppppppmStage0Seeds0_checked, ppmp_node_rmppppppmStage0Seeds1_checked, ppmp_node_rmppppppmStage0Seeds2_checked, ppmp_node_rmppppppmStage0Seeds3_checked, ppmp_node_rmppppppmStage0Seeds4_checked, ppmp_node_rmppppppmStage0Seeds5_checked]

def ppmp_node_rmppppppmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (17299028007) 100000000000))⟩,
    ⟨13, true, ((mkRat (83313) 200000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (2149225461) 6250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (95006783799) 100000000000))⟩,
    ⟨38, true, ((mkRat (518479897677) 1000000000000))⟩,
    ⟨47, true, ((mkRat (8633803343) 12500000000))⟩,
    ⟨49, true, ((mkRat (2397905281) 12500000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (19330306091) 100000000000))⟩,
    ⟨34, false, ((mkRat (49419208243) 50000000000))⟩,
    ⟨38, false, ((mkRat (47219253577) 50000000000))⟩,
    ⟨39, false, ((mkRat (82641281069) 100000000000))⟩,
    ⟨47, false, ((mkRat (12098449729) 12500000000))⟩,
    ⟨48, false, ((mkRat (368745498709) 500000000000))⟩,
    ⟨134, false, ((mkRat (2608733631) 4000000000))⟩,
    ⟨137, false, ((mkRat (248083) 500000))⟩,
    ⟨138, false, ((mkRat (33357854213) 40000000000))⟩,
    ⟨148, false, ((mkRat (443663958713) 1000000000000))⟩,
    ⟨178, false, ((mkRat (135716192791) 200000000000))⟩,
    ⟨234, false, ((mkRat (163421548703) 250000000000))⟩,
    ⟨347, false, ((mkRat (110736064461) 250000000000))⟩,
    ⟨348, false, ((mkRat (62897389047) 100000000000))⟩,
    ⟨478, false, ((mkRat (12352917141) 25000000000))⟩,
    ⟨149, false, ((mkRat (4026) 15625))⟩,
    ⟨16, true, ((mkRat (71267) 500000))⟩,
    ⟨36, true, ((mkRat (194879) 1000000))⟩,
    ⟨37, true, ((mkRat (148397) 1000000))⟩,
    ⟨347, true, ((mkRat (687) 5000))⟩,
    ⟨134, true, ((mkRat (197301) 500000))⟩,
    ⟨48, true, ((mkRat (446217) 1000000))⟩,
    ⟨147, true, ((mkRat (148241) 500000))⟩,
    ⟨348, true, ((mkRat (337211) 1000000))⟩,
    ⟨349, true, ((mkRat (118521) 1000000))⟩,
    ⟨149, true, ((mkRat (110919) 1000000))⟩,
    ⟨347, true, ((mkRat (9709) 62500))⟩,
    ⟨178, true, ((mkRat (7437) 31250))⟩,
    ⟨78, true, ((mkRat (73991) 250000))⟩,
    ⟨789, true, ((mkRat (108369) 1000000))⟩,
    ⟨389, true, ((mkRat (143479) 1000000))⟩,
    ⟨46, true, ((mkRat (233129) 1000000))⟩,
    ⟨89, true, ((mkRat (107669) 500000))⟩,
    ⟨389, true, ((mkRat (31039) 200000))⟩,
    ⟨17, false, ((mkRat (432349) 500000))⟩,
    ⟨38, true, ((mkRat (549787) 1000000))⟩,
    ⟨49, true, ((mkRat (3784) 15625))⟩,
    ⟨48, true, ((mkRat (275257) 500000))⟩,
    ⟨148, true, ((mkRat (296919) 1000000))⟩,
    ⟨348, true, ((mkRat (91679) 250000))⟩,
    ⟨478, true, ((mkRat (294369) 1000000))⟩,
    ⟨467, true, ((mkRat (1803) 12500))⟩,
    ⟨468, true, ((mkRat (20137) 62500))⟩,
    ⟨236, true, ((mkRat (13859) 125000))⟩,
    ⟨349, false, ((mkRat (1231) 5000))⟩,
    ⟨389, true, ((mkRat (88203) 500000))⟩,
    ⟨789, true, ((mkRat (61637) 500000))⟩,
    ⟨39, true, ((mkRat (561703) 1000000))⟩,
    ⟨49, false, ((mkRat (204407) 500000))⟩,
    ⟨79, true, ((mkRat (388751) 1000000))⟩,
    ⟨379, true, ((mkRat (145057) 1000000))⟩,
    ⟨16, true, ((mkRat (150413) 1000000))⟩,
    ⟨49, true, ((mkRat (244213) 1000000))⟩,
    ⟨149, true, ((mkRat (22859) 200000))⟩,
    ⟨347, true, ((mkRat (90311) 500000))⟩,
    ⟨48, true, ((mkRat (552551) 1000000))⟩,
    ⟨148, true, ((mkRat (60059) 200000))⟩,
    ⟨234, true, ((mkRat (37109) 125000))⟩,
    ⟨348, true, ((mkRat (387927) 1000000))⟩,
    ⟨478, true, ((mkRat (154637) 500000))⟩,
    ⟨37, true, ((mkRat (160863) 1000000))⟩,
    ⟨347, true, ((mkRat (23729) 125000))⟩,
    ⟨134, true, ((mkRat (435771) 1000000))⟩,
    ⟨147, true, ((mkRat (80061) 250000))⟩,
    ⟨348, true, ((mkRat (102989) 250000))⟩,
    ⟨349, true, ((mkRat (69593) 500000))⟩,
    ⟨49, true, ((mkRat (262751) 1000000))⟩,
    ⟨149, true, ((mkRat (26177) 200000))⟩,
    ⟨389, true, ((mkRat (100547) 500000))⟩,
    ⟨789, true, ((mkRat (68711) 500000))⟩,
    ⟨46, true, ((mkRat (271153) 1000000))⟩,
    ⟨78, true, ((mkRat (183847) 500000))⟩,
    ⟨89, true, ((mkRat (111777) 500000))⟩,
    ⟨17, false, ((mkRat (105117) 125000))⟩,
    ⟨37, true, ((mkRat (172023) 1000000))⟩,
    ⟨38, true, ((mkRat (156133) 250000))⟩,
    ⟨49, true, ((mkRat (262841) 1000000))⟩,
    ⟨39, true, ((mkRat (680439) 1000000))⟩,
    ⟨48, true, ((mkRat (115879) 200000))⟩,
    ⟨148, true, ((mkRat (63377) 200000))⟩,
    ⟨348, true, ((mkRat (1354) 3125))⟩,
    ⟨478, true, ((mkRat (161711) 500000))⟩,
    ⟨467, true, ((mkRat (16657) 100000))⟩,
    ⟨468, true, ((mkRat (69417) 200000))⟩,
    ⟨236, true, ((mkRat (112589) 1000000))⟩,
    ⟨349, false, ((mkRat (239193) 1000000))⟩,
    ⟨389, true, ((mkRat (105047) 500000))⟩,
    ⟨789, true, ((mkRat (28881) 200000))⟩,
    ⟨379, true, ((mkRat (76143) 500000))⟩,
    ⟨49, true, ((mkRat (268691) 1000000))⟩,
    ⟨149, true, ((mkRat (33639) 250000))⟩,
    ⟨48, true, ((mkRat (117049) 200000))⟩,
    ⟨148, true, ((mkRat (80139) 250000))⟩,
    ⟨234, true, ((mkRat (298589) 1000000))⟩,
    ⟨348, true, ((mkRat (11057) 25000))⟩,
    ⟨478, true, ((mkRat (66081) 200000))⟩,
    ⟨347, true, ((mkRat (51011) 250000))⟩,
    ⟨134, true, ((mkRat (468727) 1000000))⟩,
    ⟨348, true, ((mkRat (55963) 125000))⟩,
    ⟨349, true, ((mkRat (147933) 1000000))⟩,
    ⟨49, true, ((mkRat (69531) 250000))⟩,
    ⟨147, true, ((mkRat (43777) 125000))⟩,
    ⟨149, true, ((mkRat (144699) 1000000))⟩,
    ⟨78, true, ((mkRat (82921) 200000))⟩,
    ⟨789, true, ((mkRat (152437) 1000000))⟩,
    ⟨389, true, ((mkRat (117843) 500000))⟩,
    ⟨46, true, ((mkRat (290909) 1000000))⟩,
    ⟨78, true, ((mkRat (417843) 1000000))⟩,
    ⟨89, true, ((mkRat (228487) 1000000))⟩,
    ⟨17, false, ((mkRat (202741) 250000))⟩,
    ⟨37, true, ((mkRat (37247) 200000))⟩,
    ⟨38, true, ((mkRat (16507) 25000))⟩,
    ⟨39, true, ((mkRat (344593) 500000))⟩,
    ⟨48, true, ((mkRat (599611) 1000000))⟩,
    ⟨148, true, ((mkRat (330699) 1000000))⟩,
    ⟨348, true, ((mkRat (476619) 1000000))⟩,
    ⟨478, true, ((mkRat (338437) 1000000))⟩,
    ⟨467, true, ((mkRat (2243) 12500))⟩,
    ⟨468, true, ((mkRat (90743) 250000))⟩,
    ⟨678, true, ((mkRat (85979) 500000))⟩,
    ⟨236, true, ((mkRat (56377) 500000))⟩,
    ⟨789, true, ((mkRat (19693) 125000))⟩,
    ⟨379, true, ((mkRat (31053) 200000))⟩,
    ⟨49, true, ((mkRat (281503) 1000000))⟩,
    ⟨149, true, ((mkRat (29417) 200000))⟩,
    ⟨48, true, ((mkRat (60299) 100000))⟩,
    ⟨148, true, ((mkRat (66617) 200000))⟩,
    ⟨234, true, ((mkRat (149377) 500000))⟩,
    ⟨478, true, ((mkRat (42943) 125000))⟩,
    ⟨347, true, ((mkRat (105917) 500000))⟩,
    ⟨134, true, ((mkRat (489197) 1000000))⟩,
    ⟨349, true, ((mkRat (152899) 1000000))⟩,
    ⟨49, true, ((mkRat (287059) 1000000))⟩,
    ⟨147, true, ((mkRat (189689) 500000))⟩,
    ⟨149, true, ((mkRat (153303) 1000000))⟩,
    ⟨78, true, ((mkRat (449801) 1000000))⟩,
    ⟨789, true, ((mkRat (163157) 1000000))⟩,
    ⟨389, true, ((mkRat (60559) 250000))⟩,
    ⟨46, true, ((mkRat (151553) 500000))⟩,
    ⟨467, true, ((mkRat (191167) 1000000))⟩,
    ⟨89, true, ((mkRat (229421) 1000000))⟩,
    ⟨17, false, ((mkRat (390901) 500000))⟩,
    ⟨38, true, ((mkRat (137839) 200000))⟩,
    ⟨39, true, ((mkRat (86769) 125000))⟩,
    ⟨48, true, ((mkRat (15237) 25000))⟩,
    ⟨148, true, ((mkRat (339303) 1000000))⟩,
    ⟨348, true, ((mkRat (97627) 200000))⟩,
    ⟨478, true, ((mkRat (349157) 1000000))⟩,
    ⟨468, true, ((mkRat (373337) 1000000))⟩,
    ⟨678, true, ((mkRat (88539) 500000))⟩,
    ⟨236, true, ((mkRat (11277) 100000))⟩,
    ⟨789, true, ((mkRat (82669) 500000))⟩,
    ⟨49, true, ((mkRat (288637) 1000000))⟩,
    ⟨149, true, ((mkRat (77407) 500000))⟩,
    ⟨48, true, ((mkRat (305529) 500000))⟩,
    ⟨148, true, ((mkRat (170407) 500000))⟩,
    ⟨234, true, ((mkRat (29877) 100000))⟩,
    ⟨478, true, ((mkRat (175669) 500000))⟩,
    ⟨347, true, ((mkRat (217861) 1000000))⟩,
    ⟨134, true, ((mkRat (250303) 500000))⟩,
    ⟨349, true, ((mkRat (78129) 500000))⟩,
    ⟨49, true, ((mkRat (73071) 250000))⟩,
    ⟨147, true, ((mkRat (198841) 500000))⟩,
    ⟨149, true, ((mkRat (158689) 1000000))⟩,
    ⟨78, true, ((mkRat (475327) 1000000))⟩,
    ⟨789, true, ((mkRat (33847) 200000))⟩,
    ⟨389, true, ((mkRat (307) 1250))⟩,
    ⟨46, true, ((mkRat (38807) 125000))⟩,
    ⟨467, true, ((mkRat (9937) 50000))⟩,
    ⟨89, true, ((mkRat (229901) 1000000))⟩,
    ⟨17, false, ((mkRat (381749) 500000))⟩,
    ⟨38, true, ((mkRat (700711) 1000000))⟩,
    ⟨39, true, ((mkRat (697511) 1000000))⟩,
    ⟨48, true, ((mkRat (123037) 200000))⟩,
    ⟨148, true, ((mkRat (344689) 1000000))⟩,
    ⟨348, true, ((mkRat (247429) 500000))⟩,
    ⟨478, true, ((mkRat (71047) 200000))⟩,
    ⟨468, true, ((mkRat (75943) 200000))⟩,
    ⟨236, true, ((mkRat (112771) 1000000))⟩,
    ⟨789, true, ((mkRat (170679) 1000000))⟩,
    ⟨49, true, ((mkRat (293309) 1000000))⟩,
    ⟨149, true, ((mkRat (159651) 1000000))⟩,
    ⟨48, true, ((mkRat (61621) 100000))⟩,
    ⟨148, true, ((mkRat (345651) 1000000))⟩,
    ⟨234, true, ((mkRat (298771) 1000000))⟩,
    ⟨478, true, ((mkRat (356679) 1000000))⟩,
    ⟨347, true, ((mkRat (221383) 1000000))⟩,
    ⟨134, true, ((mkRat (101537) 200000))⟩,
    ⟨349, true, ((mkRat (158377) 1000000))⟩,
    ⟨49, true, ((mkRat (295639) 1000000))⟩,
    ⟨147, true, ((mkRat (204779) 500000))⟩,
    ⟨149, true, ((mkRat (162101) 1000000))⟩,
    ⟨78, true, ((mkRat (61059) 125000))⟩,
    ⟨789, true, ((mkRat (86393) 500000))⟩,
    ⟨389, true, ((mkRat (247739) 1000000))⟩,
    ⟨46, true, ((mkRat (157503) 500000))⟩,
    ⟨89, true, ((mkRat (115103) 500000))⟩,
    ⟨17, false, ((mkRat (375811) 500000))⟩,
    ⟨38, true, ((mkRat (353717) 500000))⟩,
    ⟨39, true, ((mkRat (69963) 100000))⟩,
    ⟨48, true, ((mkRat (123769) 200000))⟩,
    ⟨148, true, ((mkRat (348101) 1000000))⟩,
    ⟨348, true, ((mkRat (124779) 250000))⟩,
    ⟨478, true, ((mkRat (179393) 500000))⟩,
    ⟨468, true, ((mkRat (383739) 1000000))⟩,
    ⟨16, true, ((mkRat (151099) 1000000))⟩,
    ⟨789, true, ((mkRat (21699) 125000))⟩,
    ⟨49, true, ((mkRat (296303) 1000000))⟩,
    ⟨149, true, ((mkRat (81359) 500000))⟩,
    ⟨48, true, ((mkRat (619509) 1000000))⟩,
    ⟨148, true, ((mkRat (174359) 500000))⟩,
    ⟨478, true, ((mkRat (44949) 125000))⟩,
    ⟨347, true, ((mkRat (223597) 1000000))⟩,
    ⟨134, true, ((mkRat (512173) 1000000))⟩,
    ⟨349, true, ((mkRat (7987) 50000))⟩,
    ⟨49, true, ((mkRat (297813) 1000000))⟩,
    ⟨147, true, ((mkRat (208391) 500000))⟩,
    ⟨149, true, ((mkRat (164293) 1000000))⟩,
    ⟨78, true, ((mkRat (496049) 1000000))⟩,
    ⟨789, true, ((mkRat (174799) 1000000))⟩,
    ⟨389, true, ((mkRat (249107) 1000000))⟩,
    ⟨46, true, ((mkRat (79471) 250000))⟩,
    ⟨89, true, ((mkRat (230401) 1000000))⟩,
    ⟨17, false, ((mkRat (372199) 500000))⟩,
    ⟨38, true, ((mkRat (177923) 250000))⟩,
    ⟨39, true, ((mkRat (700993) 1000000))⟩,
    ⟨48, true, ((mkRat (310607) 500000))⟩,
    ⟨148, true, ((mkRat (350293) 1000000))⟩,
    ⟨348, true, ((mkRat (501847) 1000000))⟩,
    ⟨478, true, ((mkRat (360799) 1000000))⟩,
    ⟨468, true, ((mkRat (12071) 31250))⟩,
    ⟨16, true, ((mkRat (19039) 125000))⟩,
    ⟨789, true, ((mkRat (175271) 1000000))⟩,
    ⟨49, true, ((mkRat (149123) 500000))⟩,
    ⟨149, true, ((mkRat (164693) 1000000))⟩,
    ⟨48, true, ((mkRat (621647) 1000000))⟩,
    ⟨148, true, ((mkRat (350693) 1000000))⟩,
    ⟨478, true, ((mkRat (361271) 1000000))⟩,
    ⟨347, true, ((mkRat (225011) 1000000))⟩,
    ⟨134, true, ((mkRat (257531) 500000))⟩,
    ⟨349, true, ((mkRat (10039) 62500))⟩,
    ⟨49, true, ((mkRat (299229) 1000000))⟩,
    ⟨147, true, ((mkRat (4213) 10000))⟩,
    ⟨149, true, ((mkRat (33143) 200000))⟩,
    ⟨78, true, ((mkRat (500699) 1000000))⟩,
    ⟨789, true, ((mkRat (35201) 200000))⟩,
    ⟨389, true, ((mkRat (31249) 125000))⟩,
    ⟨46, true, ((mkRat (31971) 100000))⟩,
    ⟨89, true, ((mkRat (230527) 1000000))⟩,
    ⟨17, false, ((mkRat (18497) 25000))⟩,
    ⟨38, true, ((mkRat (714423) 1000000))⟩,
    ⟨39, true, ((mkRat (701877) 1000000))⟩,
    ⟨48, true, ((mkRat (155689) 250000))⟩,
    ⟨148, true, ((mkRat (70343) 200000))⟩,
    ⟨348, true, ((mkRat (7869) 15625))⟩,
    ⟨478, true, ((mkRat (72401) 200000))⟩,
    ⟨468, true, ((mkRat (193951) 500000))⟩,
    ⟨16, true, ((mkRat (153081) 1000000))⟩,
    ⟨789, true, ((mkRat (22037) 125000))⟩,
    ⟨49, true, ((mkRat (299513) 1000000))⟩,
    ⟨149, true, ((mkRat (20747) 125000))⟩,
    ⟨48, true, ((mkRat (1947) 3125))⟩,
    ⟨148, true, ((mkRat (43997) 125000))⟩,
    ⟨478, true, ((mkRat (45287) 125000))⟩,
    ⟨347, true, ((mkRat (9037) 40000))⟩,
    ⟨134, true, ((mkRat (258469) 500000))⟩,
    ⟨146, true, ((mkRat (403) 2000))⟩,
    ⟨347, false, ((mkRat (424633) 1000000))⟩,
    ⟨349, true, ((mkRat (80601) 500000))⟩,
    ⟨49, true, ((mkRat (150079) 500000))⟩,
    ⟨147, true, ((mkRat (42419) 100000))⟩,
    ⟨149, true, ((mkRat (166643) 1000000))⟩,
    ⟨78, true, ((mkRat (251819) 500000))⟩,
    ⟨789, true, ((mkRat (176757) 1000000))⟩,
    ⟨389, true, ((mkRat (31321) 125000))⟩,
    ⟨46, true, ((mkRat (320889) 1000000))⟩,
    ⟨168, true, ((mkRat (14611) 62500))⟩,
    ⟨89, true, ((mkRat (230609) 1000000))⟩,
    ⟨17, false, ((mkRat (73699) 100000))⟩,
    ⟨38, true, ((mkRat (22381) 31250))⟩,
    ⟨39, true, ((mkRat (140491) 200000))⟩,
    ⟨48, true, ((mkRat (623767) 1000000))⟩,
    ⟨148, true, ((mkRat (352643) 1000000))⟩,
    ⟨348, true, ((mkRat (50477) 100000))⟩,
    ⟨478, true, ((mkRat (362757) 1000000))⟩,
    ⟨468, true, ((mkRat (97239) 250000))⟩,
    ⟨789, true, ((mkRat (88471) 500000))⟩,
    ⟨49, true, ((mkRat (37543) 125000))⟩,
    ⟨149, true, ((mkRat (83407) 500000))⟩,
    ⟨48, true, ((mkRat (623953) 1000000))⟩,
    ⟨148, true, ((mkRat (176407) 500000))⟩,
    ⟨478, true, ((mkRat (181471) 500000))⟩,
    ⟨18, true, ((mkRat (8259) 25000))⟩,
    ⟨16, true, ((mkRat (76807) 500000))⟩,
    ⟨347, true, ((mkRat (5663) 25000))⟩,
    ⟨238, true, ((mkRat (35197) 200000))⟩,
    ⟨134, true, ((mkRat (518163) 1000000))⟩,
    ⟨146, true, ((mkRat (202561) 1000000))⟩,
    ⟨347, false, ((mkRat (105757) 250000))⟩,
    ⟨349, true, ((mkRat (8079) 50000))⟩,
    ⟨49, true, ((mkRat (300767) 1000000))⟩,
    ⟨489, false, ((mkRat (164531) 1000000))⟩,
    ⟨147, true, ((mkRat (426063) 1000000))⟩,
    ⟨149, true, ((mkRat (167251) 1000000))⟩,
    ⟨78, true, ((mkRat (505527) 1000000))⟩,
    ⟨789, true, ((mkRat (88619) 500000))⟩,
    ⟨389, true, ((mkRat (50189) 200000))⟩,
    ⟨46, true, ((mkRat (160827) 500000))⟩,
    ⟨168, true, ((mkRat (58823) 250000))⟩,
    ⟨368, true, ((mkRat (36321) 200000))⟩,
    ⟨89, true, ((mkRat (230663) 1000000))⟩,
    ⟨13, false, ((mkRat (26541) 40000))⟩,
    ⟨17, false, ((mkRat (735117) 1000000))⟩,
    ⟨38, true, ((mkRat (358673) 500000))⟩,
    ⟨48, true, ((mkRat (62443) 100000))⟩,
    ⟨148, true, ((mkRat (353251) 1000000))⟩,
    ⟨348, true, ((mkRat (20221) 40000))⟩,
    ⟨478, true, ((mkRat (181619) 500000))⟩,
    ⟨468, true, ((mkRat (97411) 250000))⟩,
    ⟨16, true, ((mkRat (154371) 1000000))⟩,
    ⟨69, true, ((mkRat (76897) 500000))⟩,
    ⟨379, true, ((mkRat (159977) 1000000))⟩]
theorem ppmp_node_rmppppppmStage0Records_eq : ppmp_node_rmppppppmStage0Records = ppmp_node_rmppppppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppppppmStage0Area0_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area1_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area2_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area3_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area4_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area5_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area6_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area7_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area8_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area9_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area10_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area11_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area12_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area13_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area14_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area15_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area16_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area17_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area18_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area19_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area20_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area21_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area22_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area23_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area24_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (288,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area25_checked :
    ppmp_node_rmppppppmStage0.area.checkSlice .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records (300,7) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Area_checked :
    ppmp_node_rmppppppmStage0.area.check .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppppppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 7)] ppmp_node_rmppppppmStage0Records_eq (by decide +kernel) ppmp_node_rmppppppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppppppmStage0Area0_checked, ppmp_node_rmppppppmStage0Area1_checked, ppmp_node_rmppppppmStage0Area2_checked, ppmp_node_rmppppppmStage0Area3_checked, ppmp_node_rmppppppmStage0Area4_checked, ppmp_node_rmppppppmStage0Area5_checked, ppmp_node_rmppppppmStage0Area6_checked, ppmp_node_rmppppppmStage0Area7_checked, ppmp_node_rmppppppmStage0Area8_checked, ppmp_node_rmppppppmStage0Area9_checked, ppmp_node_rmppppppmStage0Area10_checked, ppmp_node_rmppppppmStage0Area11_checked, ppmp_node_rmppppppmStage0Area12_checked, ppmp_node_rmppppppmStage0Area13_checked, ppmp_node_rmppppppmStage0Area14_checked, ppmp_node_rmppppppmStage0Area15_checked, ppmp_node_rmppppppmStage0Area16_checked, ppmp_node_rmppppppmStage0Area17_checked, ppmp_node_rmppppppmStage0Area18_checked, ppmp_node_rmppppppmStage0Area19_checked, ppmp_node_rmppppppmStage0Area20_checked, ppmp_node_rmppppppmStage0Area21_checked, ppmp_node_rmppppppmStage0Area22_checked, ppmp_node_rmppppppmStage0Area23_checked, ppmp_node_rmppppppmStage0Area24_checked, ppmp_node_rmppppppmStage0Area25_checked]

theorem ppmp_node_rmppppppmStage0Factors0_checked :
    (listSlice ppmp_node_rmppppppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Factors1_checked :
    (listSlice ppmp_node_rmppppppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Factors2_checked :
    (listSlice ppmp_node_rmppppppmStage0.coordinate.factors (16,7)).all (CoordinateFactor.check .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Factors_checked : ppmp_node_rmppppppmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppppppmStage0Factors0_checked, ppmp_node_rmppppppmStage0Factors1_checked, ppmp_node_rmppppppmStage0Factors2_checked]

def ppmp_node_rmppppppmStage0CutData1 : List Cut := (ppmp_node_rmppppppmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmppppppmStage0CutBox1 : Box := [((mkRat (83313) 200000), (mkRat (26541) 40000)), ((mkRat (207681) 500000), (mkRat (429221) 500000)), ((mkRat (21667) 200000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (44209) 62500), (mkRat (812623) 1000000)), ((mkRat (96623) 125000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]
theorem ppmp_node_rmppppppmStage0Cut1_checked : fastRefineBox (ppmp_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0CutData1 = some ppmp_node_rmppppppmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmppppppmStage0CutData2 : List Cut := (ppmp_node_rmppppppmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmppppppmStage0CutBox2 : Box := [((mkRat (417021) 1000000), (mkRat (26541) 40000)), ((mkRat (207681) 500000), (mkRat (34307) 40000)), ((mkRat (21667) 200000), (mkRat (223901) 1000000)), ((mkRat (438) 3125), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (921473) 1000000), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (44209) 62500), (mkRat (812623) 1000000)), ((mkRat (96623) 125000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]
theorem ppmp_node_rmppppppmStage0Cut2_checked : fastRefineBox (ppmp_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppppmStage0CutBox1 ppmp_node_rmppppppmStage0CutData2 = some ppmp_node_rmppppppmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmppppppmStage0CutData3 : List Cut := (ppmp_node_rmppppppmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmppppppmStage0CutBox3 : Box := [((mkRat (417021) 1000000), (mkRat (589039) 1000000)), ((mkRat (207681) 500000), (mkRat (34307) 40000)), ((mkRat (21667) 200000), (mkRat (223901) 1000000)), ((mkRat (438) 3125), (mkRat (89801) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (921473) 1000000), 1), ((mkRat (213057) 500000), (mkRat (75557) 125000)), ((mkRat (44209) 62500), (mkRat (406273) 500000)), ((mkRat (27833) 31250), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]
theorem ppmp_node_rmppppppmStage0Cut3_checked : fastRefineBox (ppmp_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppppmStage0CutBox2 ppmp_node_rmppppppmStage0CutData3 = some ppmp_node_rmppppppmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmppppppmStage0CutData4 : List Cut := (ppmp_node_rmppppppmStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rmppppppmStage0CutBox4 : Box := [((mkRat (417021) 1000000), (mkRat (48067) 100000)), ((mkRat (207681) 500000), (mkRat (34307) 40000)), ((mkRat (21667) 200000), (mkRat (223901) 1000000)), ((mkRat (438) 3125), (mkRat (89801) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (149399) 500000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (921473) 1000000), 1), ((mkRat (213057) 500000), (mkRat (229889) 500000)), ((mkRat (48319) 62500), (mkRat (406273) 500000)), ((mkRat (971029) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]
theorem ppmp_node_rmppppppmStage0Cut4_checked : fastRefineBox (ppmp_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppppmStage0CutBox3 ppmp_node_rmppppppmStage0CutData4 = some ppmp_node_rmppppppmStage0CutBox4 := by
  decide +kernel

def ppmp_node_rmppppppmStage0CutData5 : List Cut := (ppmp_node_rmppppppmStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rmppppppmStage0CutBox5 : Box := [((mkRat (417021) 1000000), (mkRat (48067) 100000)), ((mkRat (207681) 500000), (mkRat (34307) 40000)), ((mkRat (21667) 200000), (mkRat (199467) 1000000)), ((mkRat (438) 3125), (mkRat (89801) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (321157) 1000000), (mkRat (735377) 1000000)), ((mkRat (4048) 15625), (mkRat (210253) 500000)), ((mkRat (921473) 1000000), 1), ((mkRat (213057) 500000), (mkRat (229889) 500000)), ((mkRat (48319) 62500), (mkRat (406273) 500000)), ((mkRat (971029) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (681) 1250)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]
theorem ppmp_node_rmppppppmStage0Cut5_checked : fastRefineBox (ppmp_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppppmStage0CutBox4 ppmp_node_rmppppppmStage0CutData5 = some ppmp_node_rmppppppmStage0CutBox5 := by
  decide +kernel

def ppmp_node_rmppppppmStage0CutData6 : List Cut := (ppmp_node_rmppppppmStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rmppppppmStage0CutBox6 : Box := [((mkRat (417021) 1000000), (mkRat (48067) 100000)), ((mkRat (207681) 500000), (mkRat (34307) 40000)), ((mkRat (21667) 200000), (mkRat (199467) 1000000)), ((mkRat (438) 3125), (mkRat (89801) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (321157) 1000000), (mkRat (735377) 1000000)), ((mkRat (4048) 15625), (mkRat (210253) 500000)), ((mkRat (921473) 1000000), 1), ((mkRat (213057) 500000), (mkRat (229889) 500000)), ((mkRat (48319) 62500), (mkRat (406273) 500000)), ((mkRat (971029) 1000000), 1), ((mkRat (245259) 500000), (mkRat (681) 1250)), ((mkRat (768301) 1000000), (mkRat (861687) 1000000))]
theorem ppmp_node_rmppppppmStage0Cut6_checked : fastRefineBox (ppmp_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppppmStage0CutBox5 ppmp_node_rmppppppmStage0CutData6 = some ppmp_node_rmppppppmStage0CutBox6 := by
  decide +kernel

def ppmp_node_rmppppppmStage0CutData7 : List Cut := (ppmp_node_rmppppppmStage0.coordinate.updates.drop 30).take 2
def ppmp_node_rmppppppmStage0CutBox7 : Box := [((mkRat (417021) 1000000), (mkRat (48067) 100000)), ((mkRat (207681) 500000), (mkRat (34307) 40000)), ((mkRat (21667) 200000), (mkRat (199467) 1000000)), ((mkRat (438) 3125), (mkRat (89801) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (325957) 1000000), (mkRat (735377) 1000000)), ((mkRat (4048) 15625), (mkRat (210253) 500000)), ((mkRat (921473) 1000000), 1), ((mkRat (213057) 500000), (mkRat (229889) 500000)), ((mkRat (48319) 62500), (mkRat (406273) 500000)), ((mkRat (971029) 1000000), 1), ((mkRat (245259) 500000), (mkRat (681) 1250)), ((mkRat (102727) 125000), (mkRat (861687) 1000000))]
theorem ppmp_node_rmppppppmStage0Cut7_checked : fastRefineBox (ppmp_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppppmStage0CutBox6 ppmp_node_rmppppppmStage0CutData7 = some ppmp_node_rmppppppmStage0CutBox7 := by
  decide +kernel

theorem ppmp_node_rmppppppmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0.coordinate.updates = some ppmp_node_rmppppppmStage0.coordinate.final := by
  let chunks := ppmp_node_rmppppppmStage0CutData1 ++ (ppmp_node_rmppppppmStage0CutData2 ++ (ppmp_node_rmppppppmStage0CutData3 ++ (ppmp_node_rmppppppmStage0CutData4 ++ (ppmp_node_rmppppppmStage0CutData5 ++ (ppmp_node_rmppppppmStage0CutData6 ++ (ppmp_node_rmppppppmStage0CutData7))))))
  have hUpdates : chunks = ppmp_node_rmppppppmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmppppppmStage0CutBox7 = ppmp_node_rmppppppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppppmStage0Input updates = some ppmp_node_rmppppppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmppppppmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmppppppmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmppppppmStage0Cut3_checked (fastRefineBox_compose ppmp_node_rmppppppmStage0Cut4_checked (fastRefineBox_compose ppmp_node_rmppppppmStage0Cut5_checked (fastRefineBox_compose ppmp_node_rmppppppmStage0Cut6_checked (ppmp_node_rmppppppmStage0Cut7_checked))))))))

theorem ppmp_node_rmppppppmStage0Coordinate_checked :
    ppmp_node_rmppppppmStage0.coordinate.check .ppmp ppmp_node_rmppppppmStage0Input ppmp_node_rmppppppmStage0Facts3 ppmp_node_rmppppppmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmppppppmStage0Factors_checked ppmp_node_rmppppppmStage0Cuts_checked

theorem ppmp_node_rmppppppmStage0_checked : ppmp_node_rmppppppmStage0.check .ppmp ppmp_node_rmppppppmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmppppppmStage0Signs_checked ppmp_node_rmppppppmStage0Area_checked (ppmp_node_rmppppppmStage0Records_eq ▸ ppmp_node_rmppppppmStage0Coordinate_checked)

theorem ppmp_node_rmppppppmEnd_checked : ppmp_node_rmppppppmEnd.check .ppmp [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply CoordinateLeaf.check_of_parts ppmp_node_rmppppppmStage0_checked
  decide +kernel

def ppmp_node_rmppppppm : Branch :=
  .coordinateEnd ppmp_node_rmppppppmEnd

theorem ppmp_node_rmppppppm_checked : ppmp_node_rmppppppm.check .ppmp [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmppppppmEnd.check .ppmp [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmppppppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
