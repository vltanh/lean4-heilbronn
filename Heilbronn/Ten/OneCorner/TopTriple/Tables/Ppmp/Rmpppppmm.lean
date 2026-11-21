module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppppmm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmpppppmmStage0 : Stage :=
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
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (83313) 200000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 9) false, ((mkRat (32112079407) 200000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (95006783799) 100000000000))),
    (.floor (0, 3, 8) true, ((mkRat (518479897677) 1000000000000))),
    (.floor (0, 4, 9) false, ((mkRat (2397905281) 12500000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (866791) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (19330306091) 100000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (866791) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (704374302793) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (49419208243) 50000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47219253577) 50000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (82641281069) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (12098449729) 12500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (368745498709) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (2608733631) 4000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (33357854213) 40000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (135716192791) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (163421548703) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (110736064461) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (62897389047) 100000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (12352917141) 25000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [18, 2, 9], ⟨areaIndex (0, 1, 8), true, ((mkRat (1083) 3125))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [31, 6, 9], ⟨areaIndex (0, 4, 8), true, ((mkRat (47229) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [44, 11, 17], ⟨areaIndex (3, 6, 8), false, ((mkRat (461947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [11, 50, 17, 0, 44], ⟨areaIndex (0, 1, 6), true, ((mkRat (178011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 0, 11, 4, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (194879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 4, 22, 3, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (148397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [23, 55, 26, 4, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (687) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [56, 51, 29, 4, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (327503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [21, 17, 28, 11, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (112337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [13, 9, 18, 5, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (80043) 500000))⟩⟩,
    ⟨.relation (.six 1 8 3 4 7 9), [56, 18, 30, 13, 27, 14, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (126689) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [50, 60, 18, 4, 9, 10, 48], ⟨areaIndex (0, 1, 9), true, ((mkRat (125767) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 8 9), [17, 60, 32, 10, 18, 21, 48], ⟨areaIndex (1, 6, 9), true, ((mkRat (139) 1250))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [12, 31, 26, 15, 13, 30, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (9131) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 61, 9], ⟨areaIndex (0, 1, 8), true, ((mkRat (218767) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [57, 4, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (540079) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [63, 4, 40], ⟨areaIndex (0, 4, 9), true, ((mkRat (269751) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (298337) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [18, 62, 32], ⟨areaIndex (1, 6, 8), true, ((mkRat (743) 2500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [63, 59, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (199591) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [36, 16, 7, 53, 66, 15, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (27991) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [37, 18, 9, 61, 34, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (202363) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [37, 18, 9, 61, 1, 42], ⟨areaIndex (0, 4, 9), false, ((mkRat (132617) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [37, 18, 9, 61, 0, 44], ⟨areaIndex (1, 3, 9), false, ((mkRat (139683) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [37, 18, 9, 61, 55, 12, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (15609) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [37, 18, 9, 61, 65, 13], ⟨areaIndex (3, 8, 9), true, ((mkRat (81469) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [71, 25, 8, 54, 1, 67, 15], ⟨areaIndex (1, 4, 6), true, ((mkRat (116591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [43, 21, 76, 11, 13, 69], ⟨areaIndex (3, 6, 8), true, ((mkRat (31177) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 4, true⟩, [44, 77, 68, 11, 67, 14], ⟨areaIndex (1, 4, 6), true, ((mkRat (116691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 8, true⟩, [44, 77, 68, 11, 44], ⟨areaIndex (3, 6, 8), false, ((mkRat (443747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [49, 33, 31, 30, 78, 16, 68], ⟨areaIndex (1, 6, 9), true, ((mkRat (33973) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [49, 33, 31, 30, 21, 24, 77], ⟨areaIndex (3, 6, 9), true, ((mkRat (20967) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 7, 8, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (110736064461) 250000000000))⟩, ⟨.seed (.cost (1, 3, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 7) false .box), ((mkRat (12190922517) 20000000000))⟩⟩) ⟨areaIndex (1, 3, 7), areaIndex (1, 3, 4), areaIndex (3, 4, 7), (mkRat (20164) 15625)⟩, [12, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (69) 500))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [21, 11, 78], ⟨areaIndex (1, 3, 4), true, ((mkRat (302691) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [18, 80, 32], ⟨areaIndex (1, 6, 8), true, ((mkRat (80473) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [63, 75, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (201017) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [31, 70, 32], ⟨areaIndex (4, 6, 8), true, ((mkRat (74491) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [11, 64, 84, 0, 44], ⟨areaIndex (0, 1, 6), true, ((mkRat (209581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 4, 82, 3, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (154799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [63, 88, 74, 4, 71], ⟨areaIndex (3, 4, 7), true, ((mkRat (174503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 8, 9⟩), [75, 11, 81, 13, 73], ⟨areaIndex (3, 6, 8), true, ((mkRat (19667) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [21, 84, 86, 11, 79], ⟨areaIndex (1, 4, 6), true, ((mkRat (32477) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [64, 63, 18, 4, 9, 83, 48], ⟨areaIndex (0, 1, 9), true, ((mkRat (286861) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 92, 9], ⟨areaIndex (0, 1, 8), true, ((mkRat (472861) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [89, 4, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (78347) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [85, 4, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (61461) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [63, 4, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (286711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [63, 4, 72], ⟨areaIndex (0, 3, 9), true, ((mkRat (113139) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 91], ⟨areaIndex (1, 3, 4), true, ((mkRat (78977) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [44, 11, 84], ⟨areaIndex (3, 6, 8), false, ((mkRat (83811) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [36, 16, 7, 87, 96, 15, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (113783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [37, 18, 9, 92, 4, 98, 48], ⟨areaIndex (3, 4, 9), false, ((mkRat (36967) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [37, 18, 9, 92, 94, 12, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (125967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [37, 18, 9, 92, 95, 13], ⟨areaIndex (3, 8, 9), true, ((mkRat (86389) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 4, true⟩, [44, 90, 84, 11, 98, 14], ⟨areaIndex (1, 4, 6), true, ((mkRat (132307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 3, 8, false⟩, [73, 81, 80, 11, 13, 103], ⟨areaIndex (3, 6, 8), true, ((mkRat (158973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [49, 33, 31, 30, 104, 16, 84], ⟨areaIndex (1, 6, 9), true, ((mkRat (71739) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [49, 33, 31, 30, 21, 24, 105], ⟨areaIndex (3, 6, 9), true, ((mkRat (105417) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [21, 11, 104], ⟨areaIndex (1, 3, 4), true, ((mkRat (318307) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [18, 106, 32], ⟨areaIndex (1, 6, 8), true, ((mkRat (164739) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [63, 103, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (205937) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [31, 100, 32], ⟨areaIndex (4, 6, 8), true, ((mkRat (299783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 4, 89, 3, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (19999) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [63, 112, 102, 4, 71], ⟨areaIndex (3, 4, 7), true, ((mkRat (88363) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [21, 109, 111, 11, 99], ⟨areaIndex (1, 4, 6), true, ((mkRat (2793) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [102, 31, 103, 30, 101], ⟨areaIndex (7, 8, 9), true, ((mkRat (46973) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [93, 63, 18, 4, 9, 108, 48], ⟨areaIndex (0, 1, 9), true, ((mkRat (9293) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [108, 38, 35], ⟨areaIndex (0, 1, 3), false, ((mkRat (863381) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 116, 9], ⟨areaIndex (0, 1, 8), true, ((mkRat (30211) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [110, 4, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (12489) 20000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 114], ⟨areaIndex (1, 3, 4), true, ((mkRat (6513) 20000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [44, 11, 109], ⟨areaIndex (3, 6, 8), false, ((mkRat (411469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [37, 18, 9, 116, 117, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (809001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [37, 18, 9, 116, 4, 120, 48], ⟨areaIndex (3, 4, 9), false, ((mkRat (294449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [37, 18, 9, 116, 112, 12, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (126403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [37, 18, 9, 116, 119, 13], ⟨areaIndex (3, 8, 9), true, ((mkRat (174077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 3, 8, false⟩, [73, 107, 106, 11, 13, 125], ⟨areaIndex (3, 6, 8), true, ((mkRat (159913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [49, 115, 31, 30, 114, 16, 109], ⟨areaIndex (1, 6, 9), true, ((mkRat (73189) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [49, 115, 31, 30, 21, 24, 126], ⟨areaIndex (3, 6, 9), true, ((mkRat (52797) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [18, 127, 32], ⟨areaIndex (1, 6, 8), true, ((mkRat (166189) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [63, 125, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (413173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [11, 118, 129, 0, 44], ⟨areaIndex (0, 1, 6), true, ((mkRat (219931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 4, 113, 3, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (160309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [63, 132, 124, 4, 122], ⟨areaIndex (3, 4, 7), true, ((mkRat (88697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [21, 129, 111, 11, 121], ⟨areaIndex (1, 4, 6), true, ((mkRat (893) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [124, 31, 125, 30, 123], ⟨areaIndex (7, 8, 9), true, ((mkRat (11863) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [118, 63, 18, 4, 9, 120, 48], ⟨areaIndex (0, 1, 9), true, ((mkRat (37613) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [120, 38, 35], ⟨areaIndex (0, 1, 3), false, ((mkRat (428019) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 136, 9], ⟨areaIndex (0, 1, 8), true, ((mkRat (60863) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [130, 4, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (625749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [63, 4, 122], ⟨areaIndex (0, 4, 9), true, ((mkRat (143581) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 134], ⟨areaIndex (1, 3, 4), true, ((mkRat (4111) 12500))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [44, 11, 129], ⟨areaIndex (3, 6, 8), false, ((mkRat (408569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [36, 16, 7, 131, 140, 15, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (14229) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [37, 18, 9, 136, 137, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (25251) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [37, 18, 9, 136, 4, 141, 48], ⟨areaIndex (3, 4, 9), false, ((mkRat (294023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [37, 18, 9, 136, 132, 12, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (31611) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [37, 18, 9, 136, 139, 13], ⟨areaIndex (3, 8, 9), true, ((mkRat (174249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 3, 8, false⟩, [73, 128, 127, 11, 13, 147], ⟨areaIndex (3, 6, 8), true, ((mkRat (160161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [49, 135, 31, 30, 134, 16, 129], ⟨areaIndex (1, 6, 9), true, ((mkRat (73817) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [49, 135, 31, 30, 21, 24, 148], ⟨areaIndex (3, 6, 9), true, ((mkRat (2641) 25000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [18, 149, 32], ⟨areaIndex (1, 6, 8), true, ((mkRat (166817) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [63, 147, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (82669) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [31, 143, 32], ⟨areaIndex (4, 6, 8), true, ((mkRat (37479) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [11, 138, 151, 0, 44], ⟨areaIndex (0, 1, 6), true, ((mkRat (27619) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 4, 133, 3, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (40101) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [63, 155, 146, 4, 144], ⟨areaIndex (3, 4, 7), true, ((mkRat (22209) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [21, 151, 153, 11, 142], ⟨areaIndex (1, 4, 6), true, ((mkRat (144191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [146, 31, 147, 30, 145], ⟨areaIndex (7, 8, 9), true, ((mkRat (95109) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [138, 63, 18, 4, 9, 141, 48], ⟨areaIndex (0, 1, 9), true, ((mkRat (302201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [141, 38, 35], ⟨areaIndex (0, 1, 3), false, ((mkRat (106601) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 159, 9], ⟨areaIndex (0, 1, 8), true, ((mkRat (488201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [152, 4, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (625921) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [63, 4, 144], ⟨areaIndex (0, 4, 9), true, ((mkRat (288131) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 157], ⟨areaIndex (1, 3, 4), true, ((mkRat (330191) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [44, 11, 151], ⟨areaIndex (3, 6, 8), false, ((mkRat (407313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [36, 16, 7, 154, 163, 15, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (7121) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [37, 18, 9, 159, 160, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (161521) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [37, 18, 9, 159, 4, 164, 48], ⟨areaIndex (3, 4, 9), false, ((mkRat (5877) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [37, 18, 9, 159, 155, 12, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (126457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [37, 18, 9, 159, 162, 13], ⟨areaIndex (3, 8, 9), true, ((mkRat (174271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 3, 8, false⟩, [73, 150, 149, 11, 13, 170], ⟨areaIndex (3, 6, 8), true, ((mkRat (80111) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [49, 158, 31, 30, 157, 16, 151], ⟨areaIndex (1, 6, 9), true, ((mkRat (9259) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [49, 158, 31, 30, 21, 24, 171], ⟨areaIndex (3, 6, 9), true, ((mkRat (26413) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [18, 172, 32], ⟨areaIndex (1, 6, 8), true, ((mkRat (5221) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [63, 170, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (413367) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [31, 166, 32], ⟨areaIndex (4, 6, 8), true, ((mkRat (9373) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [11, 161, 174, 0, 44], ⟨areaIndex (0, 1, 6), true, ((mkRat (221351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 4, 156, 3, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (160443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [63, 178, 169, 4, 167], ⟨areaIndex (3, 4, 7), true, ((mkRat (44447) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 8, 9⟩), [170, 11, 173, 13, 73], ⟨areaIndex (3, 6, 8), true, ((mkRat (160237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [21, 174, 176, 11, 165], ⟨areaIndex (1, 4, 6), true, ((mkRat (18097) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [169, 31, 170, 30, 168], ⟨areaIndex (7, 8, 9), true, ((mkRat (11897) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [161, 63, 18, 4, 9, 164, 48], ⟨areaIndex (0, 1, 9), true, ((mkRat (37837) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [164, 38, 35], ⟨areaIndex (0, 1, 3), false, ((mkRat (851497) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 183, 9], ⟨areaIndex (0, 1, 8), true, ((mkRat (61087) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [175, 4, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (625943) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [63, 4, 167], ⟨areaIndex (0, 4, 9), true, ((mkRat (144279) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 181], ⟨areaIndex (1, 3, 4), true, ((mkRat (41347) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [44, 11, 174], ⟨areaIndex (3, 6, 8), false, ((mkRat (406803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [36, 16, 7, 177, 187, 15, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (113981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [37, 18, 9, 183, 184, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (100929) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [37, 18, 9, 183, 4, 188, 48], ⟨areaIndex (3, 4, 9), false, ((mkRat (73443) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [37, 18, 9, 183, 178, 12, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (63231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [37, 18, 9, 183, 186, 13], ⟨areaIndex (3, 8, 9), true, ((mkRat (87137) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [49, 182, 31, 30, 181, 16, 174], ⟨areaIndex (1, 6, 9), true, ((mkRat (148359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [49, 182, 31, 30, 21, 24, 180], ⟨areaIndex (3, 6, 9), true, ((mkRat (52827) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [18, 195, 32], ⟨areaIndex (1, 6, 8), true, ((mkRat (334359) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [63, 194, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (41337) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [31, 190, 32], ⟨areaIndex (4, 6, 8), true, ((mkRat (299981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [11, 185, 197, 0, 44], ⟨areaIndex (0, 1, 6), true, ((mkRat (110757) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 4, 179, 3, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (8023) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [63, 201, 193, 4, 191], ⟨areaIndex (3, 4, 7), true, ((mkRat (35567) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 8, 9⟩), [194, 11, 196, 13, 73], ⟨areaIndex (3, 6, 8), true, ((mkRat (2003) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [21, 197, 199, 11, 189], ⟨areaIndex (1, 4, 6), true, ((mkRat (145017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [193, 31, 194, 30, 192], ⟨areaIndex (7, 8, 9), true, ((mkRat (23801) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [185, 63, 18, 4, 9, 188, 48], ⟨areaIndex (0, 1, 9), true, ((mkRat (151449) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [188, 38, 35], ⟨areaIndex (0, 1, 3), false, ((mkRat (26591) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 206, 9], ⟨areaIndex (0, 1, 8), true, ((mkRat (244449) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [198, 4, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (312973) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [63, 4, 191], ⟨areaIndex (0, 4, 9), true, ((mkRat (288731) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 204], ⟨areaIndex (1, 3, 4), true, ((mkRat (331017) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [44, 11, 197], ⟨areaIndex (3, 6, 8), false, ((mkRat (101647) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [36, 16, 7, 200, 210, 15, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (57) 500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [37, 18, 9, 206, 207, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (161471) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [37, 18, 9, 206, 4, 211, 48], ⟨areaIndex (3, 4, 9), false, ((mkRat (293741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [37, 18, 9, 206, 201, 12, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (1976) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [37, 18, 9, 206, 209, 13], ⟨areaIndex (3, 8, 9), true, ((mkRat (6971) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [49, 205, 31, 30, 204, 16, 197], ⟨areaIndex (1, 6, 9), true, ((mkRat (148449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [49, 205, 31, 30, 21, 24, 203], ⟨areaIndex (3, 6, 9), true, ((mkRat (21131) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [18, 218, 32], ⟨areaIndex (1, 6, 8), true, ((mkRat (334449) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [63, 217, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (413371) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [31, 213, 32], ⟨areaIndex (4, 6, 8), true, ((mkRat (3) 10))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [11, 208, 220, 0, 44], ⟨areaIndex (0, 1, 6), true, ((mkRat (221581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 4, 202, 3, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (80233) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [63, 224, 216, 4, 214], ⟨areaIndex (3, 4, 7), true, ((mkRat (35571) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 8, 9⟩), [217, 11, 219, 13, 73], ⟨areaIndex (3, 6, 8), true, ((mkRat (160241) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [21, 220, 222, 11, 212], ⟨areaIndex (1, 4, 6), true, ((mkRat (145119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [216, 31, 217, 30, 215], ⟨areaIndex (7, 8, 9), true, ((mkRat (19043) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [208, 63, 18, 4, 9, 211, 48], ⟨areaIndex (0, 1, 9), true, ((mkRat (15149) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [211, 38, 35], ⟨areaIndex (0, 1, 3), false, ((mkRat (850671) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 229, 9], ⟨areaIndex (0, 1, 8), true, ((mkRat (24449) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [63, 4, 214], ⟨areaIndex (0, 4, 9), true, ((mkRat (36101) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 227], ⟨areaIndex (1, 3, 4), true, ((mkRat (331119) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [44, 11, 220], ⟨areaIndex (3, 6, 8), false, ((mkRat (203249) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [36, 16, 7, 223, 232, 15, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (14251) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [37, 18, 9, 229, 230, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (807323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [37, 18, 9, 229, 4, 233, 48], ⟨areaIndex (3, 4, 9), false, ((mkRat (293727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [37, 18, 9, 229, 224, 12, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (25293) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [49, 228, 31, 30, 227, 16, 220], ⟨areaIndex (1, 6, 9), true, ((mkRat (148487) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [18, 239, 32], ⟨areaIndex (1, 6, 8), true, ((mkRat (334487) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [31, 235, 32], ⟨areaIndex (4, 6, 8), true, ((mkRat (37501) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [11, 231, 240, 0, 44], ⟨areaIndex (0, 1, 6), true, ((mkRat (221609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 4, 225, 3, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (160469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [63, 243, 238, 4, 236], ⟨areaIndex (3, 4, 7), true, ((mkRat (22233) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [21, 240, 241, 11, 234], ⟨areaIndex (1, 4, 6), true, ((mkRat (145161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [238, 31, 217, 30, 237], ⟨areaIndex (7, 8, 9), true, ((mkRat (4761) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [231, 63, 18, 4, 9, 233, 48], ⟨areaIndex (0, 1, 9), true, ((mkRat (151507) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [233, 38, 35], ⟨areaIndex (0, 1, 3), false, ((mkRat (850569) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 247, 9], ⟨areaIndex (0, 1, 8), true, ((mkRat (244507) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [63, 4, 236], ⟨areaIndex (0, 4, 9), true, ((mkRat (7221) 25000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 245], ⟨areaIndex (1, 3, 4), true, ((mkRat (331161) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [44, 11, 240], ⟨areaIndex (3, 6, 8), false, ((mkRat (20323) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [36, 16, 7, 242, 250, 15, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (28503) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [37, 18, 9, 247, 248, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (80731) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [37, 18, 9, 247, 4, 251, 48], ⟨areaIndex (3, 4, 9), false, ((mkRat (146861) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [37, 18, 9, 247, 243, 12, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (63233) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [49, 246, 31, 30, 245, 16, 240], ⟨areaIndex (1, 6, 9), true, ((mkRat (148503) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [18, 257, 32], ⟨areaIndex (1, 6, 8), true, ((mkRat (334503) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [31, 253, 32], ⟨areaIndex (4, 6, 8), true, ((mkRat (75003) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 4, 244, 3, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (16047) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [21, 258, 259, 11, 252], ⟨areaIndex (1, 4, 6), true, ((mkRat (7259) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [256, 31, 217, 30, 255], ⟨areaIndex (7, 8, 9), true, ((mkRat (47611) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [249, 63, 18, 4, 9, 251, 48], ⟨areaIndex (0, 1, 9), true, ((mkRat (75757) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [251, 38, 35], ⟨areaIndex (0, 1, 3), false, ((mkRat (850527) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 263, 9], ⟨areaIndex (0, 1, 8), true, ((mkRat (122257) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [63, 4, 254], ⟨areaIndex (0, 4, 9), true, ((mkRat (288853) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [31, 266, 9], ⟨areaIndex (0, 4, 8), true, ((mkRat (474853) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 261], ⟨areaIndex (1, 3, 4), true, ((mkRat (16559) 50000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [30, 31, 262], ⟨areaIndex (4, 7, 8), true, ((mkRat (140611) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [44, 226, 258, 11, 0, 265], ⟨areaIndex (0, 1, 6), true, ((mkRat (221623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 4, true⟩, [44, 226, 258, 11, 35, 4, 267], ⟨areaIndex (0, 4, 6), true, ((mkRat (21239) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [49, 262, 31, 30, 268, 12, 13], ⟨areaIndex (1, 3, 9), true, ((mkRat (91791) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 264 (0, 1, 3) false, [((mkRat (850527) 1000000), []), (-1, [0])]⟩,
    ⟨.endpoint 267 (0, 4, 8) false, [((mkRat (-474853) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 265 (0, 1, 8) false, [((mkRat (-122257) 250000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 19 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 26 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 12 (1, 3, 7) true, [((mkRat (-279) 1000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 221 (3, 4, 8) false, [((mkRat (-1413371) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 13 (1, 3, 8) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 268 (1, 3, 4) true, [((mkRat (33441) 50000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 269 (4, 7, 8) true, [((mkRat (-140611) 500000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 24 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 259 (4, 6, 8) true, [((mkRat (-75003) 250000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 270 (0, 1, 6) false, [((mkRat (-221623) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 256 (3, 7, 9) true, [((mkRat (-63233) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 31 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 63 (3, 4, 9) false, [((mkRat (-71631) 62500), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 30 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 217 (3, 8, 9) true, [((mkRat (-6971) 40000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 9 (0, 8, 9) true, [((mkRat (-93) 1000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 11 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 20 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 97 (0, 3, 9) true, [((mkRat (-113139) 200000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 271 (0, 4, 6) false, [((mkRat (-21239) 62500), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 272 (1, 3, 9) true, [((mkRat (-91791) 250000), []), (-1, [0]), (1, [0, 12]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 32 (6, 8, 9) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 226 (3, 6, 8) false, [((mkRat (-160241) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (1, 3, 7, 8) [6, 9] false), [((mkRat (-93) 125), []), (-1, [0]), (1, [0, 10]), (-1, [2, 8]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (5303) 10000), (mkRat (689) 1000)), ⟨.record 26, (mkRat (93) 1000)⟩, ⟨.record 269, (mkRat (140611) 500000)⟩, ⟨.record 267, (mkRat (474853) 1000000)⟩, ⟨.record 260, (mkRat (16047) 100000)⟩, ⟨.record 47, (mkRat (110736064461) 250000000000)⟩, ⟨.record 4, (mkRat (95006783799) 100000000000)⟩, ⟨.record 41, (mkRat (12098449729) 12500000000)⟩⟩, false, ⟨.record 38, (mkRat (49419208243) 50000000000)⟩⟩, [((mkRat (-58079641) 25000000), []), ((mkRat (58079641) 25000000), [2, 3]), ((mkRat (-49419208243) 50000000000), [2, 8]), ((mkRat (-58079641) 25000000), [3, 9]), ((mkRat (58079641) 25000000), [8]), ((mkRat (49419208243) 50000000000), [9])]⟩],
    [⟨0, 1, true, ((mkRat (207681) 500000))⟩,
    ⟨0, 2, true, ((mkRat (21667) 200000))⟩,
    ⟨1, 0, false, ((mkRat (850527) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (109997) 200000))⟩,
    ⟨3, 0, true, ((mkRat (601789) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (57497) 100000))⟩,
    ⟨4, 3, true, ((mkRat (109343) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (429143) 500000))⟩,
    ⟨6, 9, true, ((mkRat (327143) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (406273) 500000))⟩,
    ⟨7, 9, true, ((mkRat (77467) 200000))⟩,
    ⟨8, 11, true, ((mkRat (19003) 25000))⟩,
    ⟨9, 10, true, ((mkRat (23977) 40000))⟩,
    ⟨9, 11, true, ((mkRat (447417) 500000))⟩,
    ⟨10, 0, false, ((mkRat (82969) 100000))⟩,
    ⟨11, 9, false, ((mkRat (120017) 200000))⟩,
    ⟨12, 6, false, ((mkRat (2534) 3125))⟩,
    ⟨13, 7, false, ((mkRat (143341) 250000))⟩,
    ⟨14, 6, true, ((mkRat (53423) 200000))⟩,
    ⟨15, 12, false, ((mkRat (29713) 40000))⟩,
    ⟨16, 13, false, ((mkRat (867749) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (40529) 100000))⟩,
    ⟨18, 12, true, ((mkRat (41573) 100000))⟩,
    ⟨18, 13, true, ((mkRat (146981) 250000))⟩,
    ⟨19, 12, false, ((mkRat (43983) 62500))⟩,
    ⟨20, 12, false, ((mkRat (342011) 500000))⟩,
    ⟨21, 7, true, ((mkRat (294657) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (332901) 1000000))⟩,
    ⟨23, 13, true, ((mkRat (610733) 1000000))⟩,
    ⟨24, 6, true, ((mkRat (186021) 500000))⟩,
    ⟨25, 13, true, ((mkRat (631419) 1000000))⟩,
    ⟨26, 12, false, ((mkRat (680383) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (2441) 3125))⟩,
    ⟨28, 2, false, ((mkRat (55523) 250000))⟩,
    ⟨28, 3, false, ((mkRat (222971) 1000000))⟩,
    ⟨29, 8, true, ((mkRat (13043) 15625))⟩,
    ⟨30, 8, true, ((mkRat (837047) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (83749) 200000))⟩,
    ⟨0, 2, true, ((mkRat (21671) 200000))⟩,
    ⟨3, 0, true, ((mkRat (300923) 500000))⟩,
    ⟨4, 3, true, ((mkRat (11209) 100000))⟩,
    ⟨5, 1, false, ((mkRat (212427) 250000))⟩,
    ⟨6, 8, true, ((mkRat (867797) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (101359) 125000))⟩,
    ⟨7, 9, true, ((mkRat (77471) 200000))⟩,
    ⟨9, 10, true, ((mkRat (74937) 125000))⟩,
    ⟨9, 11, true, ((mkRat (895687) 1000000))⟩,
    ⟨10, 0, false, ((mkRat (51853) 62500))⟩,
    ⟨11, 9, false, ((mkRat (119511) 200000))⟩,
    ⟨13, 7, false, ((mkRat (114133) 200000))⟩,
    ⟨16, 13, false, ((mkRat (27091) 31250))⟩,
    ⟨18, 12, true, ((mkRat (53507) 125000))⟩,
    ⟨18, 13, true, ((mkRat (662353) 1000000))⟩,
    ⟨21, 7, true, ((mkRat (30937) 100000))⟩,
    ⟨24, 6, true, ((mkRat (374501) 1000000))⟩,
    ⟨26, 12, false, ((mkRat (670479) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (777649) 1000000))⟩,
    ⟨28, 2, false, ((mkRat (43937) 200000))⟩,
    ⟨28, 3, false, ((mkRat (111477) 500000))⟩,
    ⟨0, 1, true, ((mkRat (423333) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (109449) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (603089) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (104889) 125000))⟩,
    ⟨6, 8, true, ((mkRat (869647) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (202367) 250000))⟩,
    ⟨7, 9, true, ((mkRat (388449) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (601833) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (897503) 1000000))⟩,
    ⟨10, 0, false, ((mkRat (414659) 500000))⟩,
    ⟨11, 9, false, ((mkRat (74593) 125000))⟩,
    ⟨13, 7, false, ((mkRat (569801) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (216661) 250000))⟩,
    ⟨18, 12, true, ((mkRat (107339) 250000))⟩,
    ⟨18, 13, true, ((mkRat (671993) 1000000))⟩,
    ⟨21, 7, true, ((mkRat (31221) 100000))⟩,
    ⟨24, 6, true, ((mkRat (374819) 1000000))⟩,
    ⟨26, 12, false, ((mkRat (668083) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (155337) 200000))⟩,
    ⟨28, 3, false, ((mkRat (221999) 1000000))⟩],
    [((mkRat (603089) 1000000), (mkRat (414659) 500000)), ((mkRat (423333) 1000000), (mkRat (104889) 125000)), ((mkRat (109449) 1000000), (mkRat (43937) 200000)), ((mkRat (11209) 100000), (mkRat (221999) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (374819) 1000000), (mkRat (155337) 200000)), ((mkRat (31221) 100000), (mkRat (569801) 1000000)), ((mkRat (869647) 1000000), 1), ((mkRat (388449) 1000000), (mkRat (74593) 125000)), ((mkRat (601833) 1000000), (mkRat (202367) 250000)), ((mkRat (897503) 1000000), 1), ((mkRat (107339) 250000), (mkRat (668083) 1000000)), ((mkRat (671993) 1000000), (mkRat (216661) 250000))]⟩⟩

def ppmp_node_rmpppppmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-5663358231) 40000000000)),
    .box (0, 3, 9) true ((mkRat (-105045037229) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-248323747801) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-59240474661) 250000000000)),
    .box (0, 7, 9) true ((mkRat (-185722174719) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-7001855119) 31250000000)),
    .box (1, 3, 9) true ((mkRat (-26106146587) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-13038577797) 100000000000)),
    .box (1, 6, 9) true ((mkRat (10766786573) 1000000000000)),
    .box (1, 7, 9) true ((mkRat (7183494707) 125000000000)),
    .box (2, 4, 9) false ((mkRat (-4939616209) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (17879247987) 250000000000)),
    .box (2, 7, 9) true ((mkRat (-21738837569) 250000000000)),
    .box (3, 6, 8) false ((mkRat (3656347887) 500000000000)),
    .box (4, 6, 7) true ((mkRat (40266736501) 500000000000)),
    .box (4, 6, 9) true ((mkRat (92736116759) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (6686104513) 125000000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (603089) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 9) false, ((mkRat (64734970171) 250000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (190246029937) 200000000000))),
    (.floor (0, 3, 7) true, ((mkRat (42191) 250000))),
    (.floor (0, 3, 8) true, ((mkRat (35983751121) 50000000000))),
    (.floor (0, 4, 7) false, ((mkRat (92146303593) 125000000000))),
    (.floor (0, 4, 9) false, ((mkRat (59240474661) 250000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 4, 6) false, ((mkRat (2908253659) 31250000000))),
    (.floor (1, 4, 7) false, ((mkRat (87251154457) 500000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (414659) 500000))),
    (.cap (0, 1, 4) false .box, ((mkRat (92053883341) 500000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (414659) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (83913297853) 125000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (98773186159) 100000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (934129979983) 1000000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (204912853789) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (95645875159) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (70886688873) 100000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (12662464659) 25000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (4978104897) 6250000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (27864024) 48828125))),
    (.cap (3, 4, 8) false .box, ((mkRat (310525337639) 500000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (213241106639) 500000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [22, 2, 11], ⟨areaIndex (0, 1, 8), true, ((mkRat (444939) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [29, 8, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (422961) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [39, 29, 11], ⟨areaIndex (0, 4, 9), false, ((mkRat (522867) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [24, 12, 16], ⟨areaIndex (1, 3, 4), true, ((mkRat (34883) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [41, 12, 21], ⟨areaIndex (3, 6, 8), false, ((mkRat (424497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 45, 21, 0, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (65801) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [24, 0, 12, 4, 40], ⟨areaIndex (0, 3, 6), true, ((mkRat (142697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [24, 21, 26, 12, 49], ⟨areaIndex (1, 4, 6), true, ((mkRat (15281) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [14, 11, 22, 6, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (48961) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [25, 18, 27, 14, 43], ⟨areaIndex (1, 7, 8), true, ((mkRat (162849) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 7, 9⟩), [25, 29, 53, 27, 43], ⟨areaIndex (7, 8, 9), true, ((mkRat (101907) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [26, 0, 10, 48, 46, 12, 41], ⟨areaIndex (0, 4, 6), true, ((mkRat (293221) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [10, 15, 30, 0, 11, 12, 41], ⟨areaIndex (0, 6, 9), true, ((mkRat (28463) 250000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [13, 26, 25, 52, 54, 24, 41], ⟨areaIndex (4, 6, 7), true, ((mkRat (150031) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [45, 28, 22, 7, 11, 17, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (147913) 500000))⟩⟩,
    ⟨.relation (.six 4 7 1 6 8 9), [21, 28, 30, 17, 22, 58, 44], ⟨areaIndex (1, 6, 9), true, ((mkRat (16451) 125000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [13, 29, 25, 19, 14, 28, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (86863) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [22, 59, 11], ⟨areaIndex (0, 1, 8), true, ((mkRat (240913) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [61, 4, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (38163) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [61, 4, 47], ⟨areaIndex (0, 3, 9), true, ((mkRat (602089) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 12, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (38531) 125000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [22, 60, 30], ⟨areaIndex (1, 6, 8), true, ((mkRat (39701) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [61, 53, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (46257) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 55], ⟨areaIndex (4, 7, 8), true, ((mkRat (287907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [33, 20, 9, 50, 63, 19, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (116807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [34, 22, 11, 59, 31, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (3951) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [34, 22, 11, 59, 4, 65, 43], ⟨areaIndex (3, 4, 9), false, ((mkRat (274493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [34, 22, 11, 59, 5, 13, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (129263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [35, 24, 56, 51, 64, 61], ⟨areaIndex (3, 6, 9), true, ((mkRat (21377) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [70, 73, 57, 51, 1, 65, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (31003) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 4, false⟩, [40, 24, 74, 12, 1, 35], ⟨areaIndex (0, 4, 6), false, ((mkRat (303967) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [40, 24, 74, 12, 14, 67], ⟨areaIndex (3, 6, 8), true, ((mkRat (212361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 4, true⟩, [41, 76, 66, 12, 65, 18], ⟨areaIndex (1, 4, 6), true, ((mkRat (66887) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 8, true⟩, [41, 76, 66, 12, 41], ⟨areaIndex (3, 6, 8), false, ((mkRat (385889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 7, 8, false⟩, [43, 29, 53, 61, 25, 68], ⟨areaIndex (7, 8, 9), true, ((mkRat (20943) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [44, 79, 29, 28, 77, 20, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (15199) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [24, 12, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (159887) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [22, 80, 30], ⟨areaIndex (1, 6, 8), true, ((mkRat (33799) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [29, 69, 30], ⟨areaIndex (4, 6, 8), true, ((mkRat (302807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 62, 82, 0, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (19511) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [67, 13, 25, 81, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (24921) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [24, 82, 83, 12, 78], ⟨areaIndex (1, 4, 6), true, ((mkRat (154433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [72, 29, 53, 28, 71], ⟨areaIndex (7, 8, 9), true, ((mkRat (27537) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [62, 61, 22, 4, 11, 81, 43], ⟨areaIndex (0, 1, 9), true, ((mkRat (81277) 250000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 8 9), [82, 61, 30, 81, 22, 24, 43], ⟨areaIndex (1, 6, 9), true, ((mkRat (156357) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [22, 88, 11], ⟨areaIndex (0, 1, 8), true, ((mkRat (127777) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [85, 4, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (194139) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [61, 4, 70], ⟨areaIndex (0, 4, 9), true, ((mkRat (83689) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 12, 86], ⟨areaIndex (1, 3, 4), true, ((mkRat (340433) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [22, 89, 30], ⟨areaIndex (1, 6, 8), true, ((mkRat (342357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [33, 20, 9, 84, 92, 19, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (12011) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [34, 22, 11, 88, 4, 93, 43], ⟨areaIndex (3, 4, 9), false, ((mkRat (135017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [34, 22, 11, 88, 91, 13, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (132779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 4, true⟩, [41, 76, 94, 12, 93, 18], ⟨areaIndex (1, 4, 6), true, ((mkRat (78593) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 8, true⟩, [41, 76, 94, 12, 41], ⟨areaIndex (3, 6, 8), false, ((mkRat (18057) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [44, 87, 29, 28, 98, 20, 94], ⟨areaIndex (1, 6, 9), true, ((mkRat (10247) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [24, 12, 98], ⟨areaIndex (1, 3, 4), true, ((mkRat (171593) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [22, 100, 30], ⟨areaIndex (1, 6, 8), true, ((mkRat (5468) 15625))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [29, 95, 30], ⟨areaIndex (4, 6, 8), true, ((mkRat (30611) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [61, 91, 97, 4, 70], ⟨areaIndex (3, 4, 7), true, ((mkRat (101259) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [24, 102, 103, 12, 99], ⟨areaIndex (1, 4, 6), true, ((mkRat (168947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [97, 29, 53, 28, 96], ⟨areaIndex (7, 8, 9), true, ((mkRat (56589) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [90, 61, 22, 4, 11, 101, 43], ⟨areaIndex (0, 1, 9), true, ((mkRat (67361) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [91, 29, 25, 92, 6, 28, 96], ⟨areaIndex (0, 7, 8), true, ((mkRat (53751) 125000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [101, 106, 18, 97, 14, 28, 43], ⟨areaIndex (1, 7, 9), true, ((mkRat (46587) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [101, 35, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (414327) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [22, 107, 11], ⟨areaIndex (0, 1, 8), true, ((mkRat (104561) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [104, 4, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (197289) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 12, 105], ⟨areaIndex (1, 3, 4), true, ((mkRat (354947) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [41, 12, 102], ⟨areaIndex (3, 6, 8), false, ((mkRat (70709) 200000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [109, 22, 106], ⟨areaIndex (1, 7, 8), true, ((mkRat (196263) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [34, 22, 11, 107, 110, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (197527) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [34, 22, 11, 107, 4, 113, 43], ⟨areaIndex (3, 4, 9), false, ((mkRat (268023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [34, 22, 11, 107, 112, 13, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (26643) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [34, 22, 11, 107, 108, 115], ⟨areaIndex (7, 8, 9), true, ((mkRat (2279) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [44, 119, 29, 28, 105, 20, 102], ⟨areaIndex (1, 6, 9), true, ((mkRat (169323) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [22, 120, 30], ⟨areaIndex (1, 6, 8), true, ((mkRat (355323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 111, 121, 0, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (66017) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [61, 112, 118, 4, 116], ⟨areaIndex (3, 4, 7), true, ((mkRat (203759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [24, 121, 103, 12, 114], ⟨areaIndex (1, 4, 6), true, ((mkRat (173989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [118, 29, 53, 28, 117], ⟨areaIndex (7, 8, 9), true, ((mkRat (57089) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [111, 61, 22, 4, 11, 113, 43], ⟨areaIndex (0, 1, 9), true, ((mkRat (170919) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [112, 29, 25, 92, 6, 28, 117], ⟨areaIndex (0, 7, 8), true, ((mkRat (54291) 125000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [113, 125, 18, 118, 14, 28, 43], ⟨areaIndex (1, 7, 9), true, ((mkRat (23641) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [113, 35, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (816893) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [22, 126, 11], ⟨areaIndex (0, 1, 8), true, ((mkRat (263919) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [123, 4, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (19853) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [61, 4, 116], ⟨areaIndex (0, 4, 9), true, ((mkRat (5232) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 12, 124], ⟨areaIndex (1, 3, 4), true, ((mkRat (359989) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [41, 12, 121], ⟨areaIndex (3, 6, 8), false, ((mkRat (174087) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [128, 22, 125], ⟨areaIndex (1, 7, 8), true, ((mkRat (198153) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [33, 20, 9, 122, 132, 19, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (3003) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [34, 22, 11, 126, 129, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (394239) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [34, 22, 11, 126, 4, 133, 43], ⟨areaIndex (3, 4, 9), false, ((mkRat (10693) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [34, 22, 11, 126, 131, 13, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (133387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [34, 22, 11, 126, 127, 135], ⟨areaIndex (7, 8, 9), true, ((mkRat (1798) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [44, 140, 29, 28, 124, 20, 121], ⟨areaIndex (1, 6, 9), true, ((mkRat (34411) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [22, 141, 30], ⟨areaIndex (1, 6, 8), true, ((mkRat (71611) 200000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [128, 22, 140], ⟨areaIndex (1, 7, 8), true, ((mkRat (993) 2500))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [29, 136, 30], ⟨areaIndex (4, 6, 8), true, ((mkRat (7653) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 130, 142, 0, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (166371) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [61, 131, 139, 4, 137], ⟨areaIndex (3, 4, 7), true, ((mkRat (102331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [24, 142, 144, 12, 134], ⟨areaIndex (1, 4, 6), true, ((mkRat (88703) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [143, 11, 22, 127, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (28799) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [130, 61, 22, 4, 11, 133, 43], ⟨areaIndex (0, 1, 9), true, ((mkRat (344001) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [131, 29, 25, 132, 6, 28, 138], ⟨areaIndex (0, 7, 8), true, ((mkRat (217963) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [133, 148, 18, 139, 14, 28, 43], ⟨areaIndex (1, 7, 9), true, ((mkRat (19067) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [133, 35, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (811851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [22, 149, 11], ⟨areaIndex (0, 1, 8), true, ((mkRat (530001) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [146, 4, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (199433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [61, 4, 137], ⟨areaIndex (0, 4, 9), true, ((mkRat (168239) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 12, 147], ⟨areaIndex (1, 3, 4), true, ((mkRat (181703) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [41, 12, 142], ⟨areaIndex (3, 6, 8), false, ((mkRat (172721) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [151, 22, 148], ⟨areaIndex (1, 7, 8), true, ((mkRat (199433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [33, 20, 9, 145, 155, 19, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (120303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [34, 22, 11, 149, 152, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (39389) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [34, 22, 11, 149, 4, 156, 43], ⟨areaIndex (3, 4, 9), false, ((mkRat (266851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [34, 22, 11, 149, 154, 13, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (16689) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [34, 22, 11, 149, 150, 158], ⟨areaIndex (7, 8, 9), true, ((mkRat (1807) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [44, 163, 29, 28, 147, 20, 142], ⟨areaIndex (1, 6, 9), true, ((mkRat (86843) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [22, 164, 30], ⟨areaIndex (1, 6, 8), true, ((mkRat (179843) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [151, 22, 163], ⟨areaIndex (1, 7, 8), true, ((mkRat (199659) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [29, 159, 30], ⟨areaIndex (4, 6, 8), true, ((mkRat (306303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 153, 165, 0, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (334229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [61, 154, 162, 4, 160], ⟨areaIndex (3, 4, 7), true, ((mkRat (205193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [24, 165, 167, 12, 157], ⟨areaIndex (1, 4, 6), true, ((mkRat (179297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [166, 11, 22, 150, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (115711) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [153, 61, 22, 4, 11, 156, 43], ⟨areaIndex (0, 1, 9), true, ((mkRat (172559) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [154, 29, 25, 155, 6, 28, 161], ⟨areaIndex (0, 7, 8), true, ((mkRat (437583) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [156, 171, 18, 162, 14, 28, 43], ⟨areaIndex (1, 7, 9), true, ((mkRat (23953) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [156, 35, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (404217) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [22, 172, 11], ⟨areaIndex (0, 1, 8), true, ((mkRat (265559) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [169, 4, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (49991) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [61, 4, 160], ⟨areaIndex (0, 4, 9), true, ((mkRat (42147) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 12, 170], ⟨areaIndex (1, 3, 4), true, ((mkRat (365297) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [41, 12, 165], ⟨areaIndex (3, 6, 8), false, ((mkRat (343811) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [174, 22, 171], ⟨areaIndex (1, 7, 8), true, ((mkRat (80067) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [33, 20, 9, 168, 178, 19, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (120381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [34, 22, 11, 172, 175, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (787307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [34, 22, 11, 172, 4, 179, 43], ⟨areaIndex (3, 4, 9), false, ((mkRat (266589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [34, 22, 11, 172, 177, 13, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (66793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [34, 22, 11, 172, 173, 181], ⟨areaIndex (7, 8, 9), true, ((mkRat (116081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [44, 186, 29, 28, 170, 20, 165], ⟨areaIndex (1, 6, 9), true, ((mkRat (87321) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [22, 187, 30], ⟨areaIndex (1, 6, 8), true, ((mkRat (180321) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [174, 22, 186], ⟨areaIndex (1, 7, 8), true, ((mkRat (80141) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [29, 182, 30], ⟨areaIndex (4, 6, 8), true, ((mkRat (306381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 176, 188, 0, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (335083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [61, 177, 185, 4, 183], ⟨areaIndex (3, 4, 7), true, ((mkRat (205523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [24, 188, 190, 12, 180], ⟨areaIndex (1, 4, 6), true, ((mkRat (45107) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [189, 11, 22, 173, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (29033) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [176, 61, 22, 4, 11, 179, 43], ⟨areaIndex (0, 1, 9), true, ((mkRat (172857) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [177, 29, 25, 178, 6, 28, 184], ⟨areaIndex (0, 7, 8), true, ((mkRat (438441) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [179, 194, 18, 185, 14, 28, 43], ⟨areaIndex (1, 7, 9), true, ((mkRat (38447) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [179, 35, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (806543) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [22, 195, 11], ⟨areaIndex (0, 1, 8), true, ((mkRat (265857) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [192, 4, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (100147) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [61, 4, 183], ⟨areaIndex (0, 4, 9), true, ((mkRat (337649) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 12, 193], ⟨areaIndex (1, 3, 4), true, ((mkRat (91607) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [41, 12, 188], ⟨areaIndex (3, 6, 8), false, ((mkRat (68571) 200000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [197, 22, 194], ⟨areaIndex (1, 7, 8), true, ((mkRat (401367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [33, 20, 9, 191, 201, 19, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (24087) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [34, 22, 11, 195, 198, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (157409) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [34, 22, 11, 195, 4, 202, 43], ⟨areaIndex (3, 4, 9), false, ((mkRat (266433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [34, 22, 11, 195, 200, 13, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (133631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [34, 22, 11, 195, 196, 204], ⟨areaIndex (7, 8, 9), true, ((mkRat (116343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [44, 209, 29, 28, 193, 20, 188], ⟨areaIndex (1, 6, 9), true, ((mkRat (43803) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [22, 210, 30], ⟨areaIndex (1, 6, 8), true, ((mkRat (90303) 250000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [197, 22, 209], ⟨areaIndex (1, 7, 8), true, ((mkRat (200789) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [29, 205, 30], ⟨areaIndex (4, 6, 8), true, ((mkRat (61287) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 199, 211, 0, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (67117) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [61, 200, 208, 4, 206], ⟨areaIndex (3, 4, 7), true, ((mkRat (205719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [24, 211, 213, 12, 203], ⟨areaIndex (1, 4, 6), true, ((mkRat (1811) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [212, 11, 22, 196, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (29093) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [199, 61, 22, 4, 11, 202, 43], ⟨areaIndex (0, 1, 9), true, ((mkRat (6921) 20000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [200, 29, 25, 201, 6, 28, 207], ⟨areaIndex (0, 7, 8), true, ((mkRat (219489) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [202, 217, 18, 208, 14, 28, 43], ⟨areaIndex (1, 7, 9), true, ((mkRat (38519) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [202, 35, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (201353) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [22, 218, 11], ⟨areaIndex (0, 1, 8), true, ((mkRat (10641) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [215, 4, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (20049) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [61, 4, 206], ⟨areaIndex (0, 4, 9), true, ((mkRat (337911) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 12, 216], ⟨areaIndex (1, 3, 4), true, ((mkRat (3671) 10000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [41, 12, 211], ⟨areaIndex (3, 6, 8), false, ((mkRat (68457) 200000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [220, 22, 217], ⟨areaIndex (1, 7, 8), true, ((mkRat (401967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [33, 20, 9, 214, 224, 19, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (7529) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [34, 22, 11, 218, 221, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (98361) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [34, 22, 11, 218, 4, 225, 43], ⟨areaIndex (3, 4, 9), false, ((mkRat (13317) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [34, 22, 11, 218, 223, 13, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (66829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [34, 22, 11, 218, 219, 227], ⟨areaIndex (7, 8, 9), true, ((mkRat (116501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [44, 232, 29, 28, 216, 20, 211], ⟨areaIndex (1, 6, 9), true, ((mkRat (175553) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [22, 233, 30], ⟨areaIndex (1, 6, 8), true, ((mkRat (361553) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [220, 22, 232], ⟨areaIndex (1, 7, 8), true, ((mkRat (25131) 62500))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [29, 228, 30], ⟨areaIndex (4, 6, 8), true, ((mkRat (9577) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 222, 234, 0, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (167941) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [61, 223, 231, 4, 229], ⟨areaIndex (3, 4, 7), true, ((mkRat (41167) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [24, 234, 236, 12, 226], ⟨areaIndex (1, 4, 6), true, ((mkRat (90751) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [235, 11, 22, 219, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (58259) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [222, 61, 22, 4, 11, 225, 43], ⟨areaIndex (0, 1, 9), true, ((mkRat (86561) 250000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [223, 29, 25, 224, 6, 28, 230], ⟨areaIndex (0, 7, 8), true, ((mkRat (109823) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [225, 240, 18, 231, 14, 28, 43], ⟨areaIndex (1, 7, 9), true, ((mkRat (192811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [225, 35, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (40237) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [22, 241, 11], ⟨areaIndex (0, 1, 8), true, ((mkRat (133061) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [238, 4, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (100303) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [61, 4, 229], ⟨areaIndex (0, 4, 9), true, ((mkRat (84517) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 12, 239], ⟨areaIndex (1, 3, 4), true, ((mkRat (183751) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [41, 12, 234], ⟨areaIndex (3, 6, 8), false, ((mkRat (42743) 125000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [243, 22, 240], ⟨areaIndex (1, 7, 8), true, ((mkRat (402329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [33, 20, 9, 237, 247, 19, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (60241) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [34, 22, 11, 241, 244, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (157359) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [34, 22, 11, 241, 4, 248, 43], ⟨areaIndex (3, 4, 9), false, ((mkRat (66571) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [34, 22, 11, 241, 246, 13, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (66837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [34, 22, 11, 241, 242, 250], ⟨areaIndex (7, 8, 9), true, ((mkRat (58297) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [44, 255, 29, 28, 239, 20, 234], ⟨areaIndex (1, 6, 9), true, ((mkRat (43939) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [22, 256, 30], ⟨areaIndex (1, 6, 8), true, ((mkRat (90439) 250000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [243, 22, 255], ⟨areaIndex (1, 7, 8), true, ((mkRat (80481) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [29, 251, 30], ⟨areaIndex (4, 6, 8), true, ((mkRat (153241) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [24, 257, 259, 12, 249], ⟨areaIndex (1, 4, 6), true, ((mkRat (181743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [258, 11, 22, 242, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (23321) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [245, 61, 22, 4, 11, 248, 43], ⟨areaIndex (0, 1, 9), true, ((mkRat (346359) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [246, 29, 25, 247, 6, 28, 253], ⟨areaIndex (0, 7, 8), true, ((mkRat (439479) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [248, 261, 18, 254, 14, 28, 43], ⟨areaIndex (1, 7, 9), true, ((mkRat (192941) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [248, 35, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (402169) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [22, 262, 11], ⟨areaIndex (0, 1, 8), true, ((mkRat (532359) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [61, 4, 252], ⟨areaIndex (0, 4, 9), true, ((mkRat (338161) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [29, 267, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (524161) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 12, 260], ⟨areaIndex (1, 3, 4), true, ((mkRat (367743) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [264, 22, 261], ⟨areaIndex (1, 7, 8), true, ((mkRat (201273) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 261], ⟨areaIndex (4, 7, 8), true, ((mkRat (60521) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [34, 22, 11, 262, 263, 270], ⟨areaIndex (7, 8, 9), true, ((mkRat (2333) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 7, 8, false⟩, [40, 24, 260, 12, 270, 25, 271], ⟨areaIndex (6, 7, 8), true, ((mkRat (188323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [41, 76, 257, 12, 0, 266], ⟨areaIndex (0, 1, 6), true, ((mkRat (42009) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 4, true⟩, [41, 76, 257, 12, 32, 4, 268], ⟨areaIndex (0, 4, 6), true, ((mkRat (207121) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [44, 272, 29, 28, 269, 13, 14], ⟨areaIndex (1, 3, 9), true, ((mkRat (49221) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 265 (0, 1, 3) false, [((mkRat (402169) 500000), []), (-1, [0])]⟩,
    ⟨.endpoint 268 (0, 4, 8) false, [((mkRat (-524161) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 266 (0, 1, 8) false, [((mkRat (-532359) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 23 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 25 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 13 (1, 3, 7) true, [((mkRat (-279) 1000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 14 (1, 3, 8) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 269 (1, 3, 4) true, [((mkRat (632257) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 271 (4, 7, 8) true, [((mkRat (-60521) 200000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 273 (6, 7, 8) true, [((mkRat (-188323) 1000000), []), (1, [6, 9]), (-1, [6, 11]), (-1, [7, 8]), (1, [7, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 259 (4, 6, 8) true, [((mkRat (-153241) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 274 (0, 1, 6) false, [((mkRat (-42009) 125000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 29 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 61 (3, 4, 9) false, [((mkRat (-586863) 500000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 28 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 53 (3, 8, 9) true, [((mkRat (-48961) 250000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 12 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 22 (1, 8, 9) false, [((mkRat (-93) 1000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 275 (0, 4, 6) false, [((mkRat (-207121) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 75 (0, 4, 6) false, [((mkRat (303967) 500000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 276 (1, 3, 9) true, [((mkRat (-49221) 125000), []), (-1, [0]), (1, [0, 12]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 257 (1, 6, 8) true, [((mkRat (-90439) 250000), []), (-1, [0, 6]), (1, [0, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 76 (3, 6, 8) false, [((mkRat (-212361) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 30 (6, 8, 9) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.endpoint 11 (0, 8, 9) true, [((mkRat (-93) 1000), []), (1, [10, 13]), (-1, [11, 12])]⟩],
    [⟨0, 2, true, ((mkRat (110831) 1000000))⟩,
    ⟨1, 0, false, ((mkRat (402169) 500000))⟩,
    ⟨2, 10, true, ((mkRat (312381) 500000))⟩,
    ⟨3, 0, true, ((mkRat (131533) 200000))⟩,
    ⟨3, 10, true, ((mkRat (661859) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (115623) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (41917) 50000))⟩,
    ⟨6, 8, true, ((mkRat (181871) 200000))⟩,
    ⟨6, 10, false, ((mkRat (25269) 31250))⟩,
    ⟨7, 9, true, ((mkRat (389831) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (90949) 100000))⟩,
    ⟨9, 0, false, ((mkRat (195261) 250000))⟩,
    ⟨10, 9, false, ((mkRat (140833) 250000))⟩,
    ⟨11, 6, false, ((mkRat (190797) 250000))⟩,
    ⟨12, 7, false, ((mkRat (557737) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (86057) 200000))⟩,
    ⟨14, 13, false, ((mkRat (432899) 500000))⟩,
    ⟨15, 12, true, ((mkRat (444481) 1000000))⟩,
    ⟨16, 13, true, ((mkRat (692473) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (163637) 250000))⟩,
    ⟨18, 7, true, ((mkRat (333327) 1000000))⟩,
    ⟨19, 13, false, ((mkRat (857069) 1000000))⟩,
    ⟨20, 6, true, ((mkRat (226391) 500000))⟩,
    ⟨21, 6, false, ((mkRat (91469) 125000))⟩,
    ⟨22, 13, true, ((mkRat (693503) 1000000))⟩,
    ⟨23, 7, false, ((mkRat (16619) 31250))⟩,
    ⟨24, 6, false, ((mkRat (356639) 500000))⟩,
    ⟨25, 12, false, ((mkRat (20271) 31250))⟩,
    ⟨26, 2, false, ((mkRat (27071) 125000))⟩,
    ⟨26, 3, false, ((mkRat (22079) 100000))⟩,
    ⟨0, 1, true, ((mkRat (214713) 500000))⟩,
    ⟨0, 2, true, ((mkRat (110933) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (164591) 250000))⟩,
    ⟨3, 10, true, ((mkRat (681599) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (119071) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (816657) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (936079) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (403017) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (79443) 100000))⟩,
    ⟨8, 2, false, ((mkRat (214821) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (229367) 250000))⟩,
    ⟨9, 0, false, ((mkRat (31199) 40000))⟩,
    ⟨10, 9, false, ((mkRat (110387) 200000))⟩,
    ⟨15, 12, true, ((mkRat (14253) 31250))⟩,
    ⟨16, 12, true, ((mkRat (7351) 15625))⟩,
    ⟨16, 13, true, ((mkRat (726853) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (637307) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (360893) 1000000))⟩,
    ⟨19, 13, false, ((mkRat (849259) 1000000))⟩,
    ⟨20, 6, true, ((mkRat (457213) 1000000))⟩,
    ⟨23, 7, false, ((mkRat (522159) 1000000))⟩,
    ⟨24, 6, false, ((mkRat (703347) 1000000))⟩,
    ⟨25, 12, false, ((mkRat (78429) 125000))⟩,
    ⟨26, 2, false, ((mkRat (213501) 1000000))⟩,
    ⟨26, 3, false, ((mkRat (2207) 10000))⟩,
    ⟨0, 1, true, ((mkRat (87119) 200000))⟩,
    ⟨0, 2, true, ((mkRat (56939) 500000))⟩,
    ⟨3, 0, true, ((mkRat (335057) 500000))⟩,
    ⟨3, 10, true, ((mkRat (682533) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (59617) 500000))⟩,
    ⟨5, 1, false, ((mkRat (201079) 250000))⟩,
    ⟨6, 8, true, ((mkRat (942671) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (406821) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (787699) 1000000))⟩,
    ⟨8, 2, false, ((mkRat (25983) 125000))⟩,
    ⟨8, 11, true, ((mkRat (925967) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (97383) 125000))⟩,
    ⟨10, 9, false, ((mkRat (273657) 500000))⟩,
    ⟨16, 12, true, ((mkRat (485271) 1000000))⟩,
    ⟨16, 13, true, ((mkRat (14937) 20000))⟩,
    ⟨17, 12, false, ((mkRat (313669) 500000))⟩,
    ⟨27, 12, false, ((mkRat (62201) 100000))⟩,
    ⟨18, 7, true, ((mkRat (371887) 1000000))⟩,
    ⟨19, 13, false, ((mkRat (105519) 125000))⟩,
    ⟨20, 6, true, ((mkRat (458583) 1000000))⟩,
    ⟨23, 7, false, ((mkRat (103417) 200000))⟩,
    ⟨24, 6, false, ((mkRat (698533) 1000000))⟩,
    ⟨25, 12, false, ((mkRat (617513) 1000000))⟩,
    ⟨26, 3, false, ((mkRat (21811) 100000))⟩],
    [((mkRat (335057) 500000), (mkRat (97383) 125000)), ((mkRat (87119) 200000), (mkRat (201079) 250000)), ((mkRat (56939) 500000), (mkRat (25983) 125000)), ((mkRat (59617) 500000), (mkRat (21811) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (458583) 1000000), (mkRat (698533) 1000000)), ((mkRat (371887) 1000000), (mkRat (103417) 200000)), ((mkRat (942671) 1000000), 1), ((mkRat (406821) 1000000), (mkRat (273657) 500000)), ((mkRat (682533) 1000000), (mkRat (787699) 1000000)), ((mkRat (925967) 1000000), 1), ((mkRat (485271) 1000000), (mkRat (617513) 1000000)), ((mkRat (14937) 20000), (mkRat (105519) 125000))]⟩⟩

def ppmp_node_rmpppppmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-28335892061) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-77311409721) 125000000000)),
    .box (0, 4, 6) false ((mkRat (-6916031813) 20000000000)),
    .box (0, 4, 9) false ((mkRat (-3764412591) 12500000000)),
    .box (0, 7, 9) true ((mkRat (-91515081567) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-2200918317) 6250000000)),
    .box (1, 3, 9) true ((mkRat (-153107997) 625000000)),
    .box (1, 6, 8) true ((mkRat (-55444294689) 250000000000)),
    .box (1, 6, 9) true ((mkRat (-104628269247) 1000000000000)),
    .box (1, 7, 9) true ((mkRat (-320990217) 4000000000)),
    .box (2, 4, 9) false ((mkRat (-1187629511) 10000000000)),
    .box (2, 6, 7) false ((mkRat (-1116633097) 25000000000)),
    .box (2, 7, 9) true ((mkRat (-179325815013) 1000000000000)),
    .box (2, 8, 9) true ((mkRat (-25076453) 10000000000)),
    .box (3, 6, 8) false ((mkRat (-58406558947) 500000000000)),
    .box (3, 6, 9) false ((mkRat (16722165979) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-27011038667) 500000000000)),
    .box (4, 6, 9) true ((mkRat (-1479394373) 200000000000)),
    .box (6, 7, 9) true ((mkRat (-16289623201) 500000000000)),
    .box (6, 8, 9) true ((mkRat (63234523) 2500000000)),
    .capacity ⟨(2, 4, 8), [9], 6, ((2, 6, 8), true)⟩ false ((mkRat (133693) 200000)),
    .capacity ⟨(6, 8, 9), [], 2, ((2, 6, 9), true)⟩ true ((mkRat (44015653899) 250000000000))],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (29189830783) 100000000000))),
    (.floor (0, 1, 3) false, ((mkRat (335057) 500000))),
    (.floor (0, 1, 9) false, ((mkRat (162593445447) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (87119) 200000))),
    (.floor (0, 2, 8) true, ((mkRat (80669319073) 200000000000))),
    (.floor (0, 3, 4) true, ((mkRat (11933284787) 12500000000))),
    (.floor (0, 3, 8) true, ((mkRat (95279091883) 125000000000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 4, 7) false, ((mkRat (58975609889) 250000000000))),
    (.floor (1, 4, 8) false, ((mkRat (12825969991) 125000000000))),
    (.floor (1, 4, 9) false, ((mkRat (11627186247) 125000000000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.floor (1, 6, 9) true, ((mkRat (104628269247) 1000000000000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 8) false, ((mkRat (210512205601) 500000000000))),
    (.cost (2, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (97383) 125000))),
    (.cap (0, 1, 8) false .box, ((mkRat (76708491717) 125000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (246605467637) 250000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (232431242563) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (461137253513) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (11280165849) 25000000000))),
    (.cap (1, 6, 8) true .box, ((mkRat (475064002611) 1000000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (537281632807) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (78770632863) 125000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (134071048609) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (59234154273) 100000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [17, 2, 8], ⟨areaIndex (0, 1, 8), true, ((mkRat (255593) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [30, 17, 8], ⟨areaIndex (0, 1, 9), false, ((mkRat (106917) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [22, 9, 16], ⟨areaIndex (1, 3, 9), true, ((mkRat (72657) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [17, 16, 28], ⟨areaIndex (1, 6, 8), true, ((mkRat (72657) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [38, 18, 20], ⟨areaIndex (3, 6, 8), false, ((mkRat (70057) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 1, 9, 6, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (325051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 1, 9, 6, 34], ⟨areaIndex (0, 3, 6), true, ((mkRat (334889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [11, 6, 34, 33, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (79069) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 8⟩), [47, 9, 21, 11, 34], ⟨areaIndex (3, 6, 8), true, ((mkRat (26029) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [21, 43, 24, 9, 44], ⟨areaIndex (1, 4, 6), true, ((mkRat (30247) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [23, 12, 25, 10, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (11607) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [11, 8, 17, 7, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (13793) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 6⟩), [20, 7, 48, 5, 38], ⟨areaIndex (0, 6, 8), true, ((mkRat (288797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 7, 9⟩), [23, 27, 51, 25, 39], ⟨areaIndex (7, 8, 9), true, ((mkRat (29637) 250000))⟩⟩,
    ⟨.relation (.six 0 2 1 3 4 6), [21, 0, 49, 3, 9, 4, 34], ⟨areaIndex (0, 2, 6), true, ((mkRat (90559) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [9, 8, 22, 40, 42, 52, 33], ⟨areaIndex (1, 6, 9), true, ((mkRat (15193) 100000))⟩⟩,
    ⟨.relation (.six 1 6 3 7 8 9), [23, 55, 53, 9, 51, 15, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (12019) 125000))⟩⟩,
    ⟨.relation (.six 1 8 3 4 7 9), [50, 17, 26, 11, 56, 13, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (34127) 200000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 4 6), [6, 20, 21, 5, 46, 19, 38], ⟨areaIndex (0, 4, 6), true, ((mkRat (498413) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [40, 57, 17, 6, 8, 45, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (241121) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [54, 59, 20, 6, 5, 21, 37], ⟨areaIndex (0, 6, 8), true, ((mkRat (169509) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [10, 27, 23, 14, 11, 26, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (4613) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [48, 46, 60], ⟨areaIndex (0, 3, 8), true, ((mkRat (882139) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [33, 46, 60], ⟨areaIndex (3, 6, 8), false, ((mkRat (15523) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [61, 51, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (15569) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [31, 21, 58, 46, 62, 64], ⟨areaIndex (3, 6, 8), true, ((mkRat (252309) 1000000))⟩⟩]⟩, .interval 65 63⟩

def ppmp_node_rmpppppmmStage0Input : Box := [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]

def ppmp_node_rmpppppmmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmpppppmmStage0SignData1 : List SignStep := (ppmp_node_rmpppppmmStage0.signs.drop 0).take 8
def ppmp_node_rmpppppmmStage0Facts1 : List SFact := ppmp_node_rmpppppmmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppppmmStage0Facts0
theorem ppmp_node_rmpppppmmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts0 ppmp_node_rmpppppmmStage0SignData1 = some ppmp_node_rmpppppmmStage0Facts1 := by
  decide +kernel

def ppmp_node_rmpppppmmStage0SignData2 : List SignStep := (ppmp_node_rmpppppmmStage0.signs.drop 8).take 8
def ppmp_node_rmpppppmmStage0Facts2 : List SFact := ppmp_node_rmpppppmmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppppmmStage0Facts1
theorem ppmp_node_rmpppppmmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts1 ppmp_node_rmpppppmmStage0SignData2 = some ppmp_node_rmpppppmmStage0Facts2 := by
  decide +kernel

def ppmp_node_rmpppppmmStage0SignData3 : List SignStep := (ppmp_node_rmpppppmmStage0.signs.drop 16).take 4
def ppmp_node_rmpppppmmStage0Facts3 : List SFact := ppmp_node_rmpppppmmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppppmmStage0Facts2
theorem ppmp_node_rmpppppmmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts2 ppmp_node_rmpppppmmStage0SignData3 = some ppmp_node_rmpppppmmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts0 ppmp_node_rmpppppmmStage0.signs = some ppmp_node_rmpppppmmStage0Facts3 := by
  let chunks := ppmp_node_rmpppppmmStage0SignData1 ++ (ppmp_node_rmpppppmmStage0SignData2 ++ (ppmp_node_rmpppppmmStage0SignData3))
  have hSteps : chunks = ppmp_node_rmpppppmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts0 steps = some ppmp_node_rmpppppmmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmpppppmmStage0Signs1_checked (replaySigns_compose ppmp_node_rmpppppmmStage0Signs2_checked (ppmp_node_rmpppppmmStage0Signs3_checked)))

theorem ppmp_node_rmpppppmmStage0Seeds0_checked :
    (listSlice ppmp_node_rmpppppmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Seeds1_checked :
    (listSlice ppmp_node_rmpppppmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Seeds2_checked :
    (listSlice ppmp_node_rmpppppmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Seeds3_checked :
    (listSlice ppmp_node_rmpppppmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Seeds4_checked :
    (listSlice ppmp_node_rmpppppmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Seeds5_checked :
    (listSlice ppmp_node_rmpppppmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Seeds6_checked :
    (listSlice ppmp_node_rmpppppmmStage0.area.seeds (48,2)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Seeds_checked : ppmp_node_rmpppppmmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppppmmStage0Seeds0_checked, ppmp_node_rmpppppmmStage0Seeds1_checked, ppmp_node_rmpppppmmStage0Seeds2_checked, ppmp_node_rmpppppmmStage0Seeds3_checked, ppmp_node_rmpppppmmStage0Seeds4_checked, ppmp_node_rmpppppmmStage0Seeds5_checked, ppmp_node_rmpppppmmStage0Seeds6_checked]

def ppmp_node_rmpppppmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (83313) 200000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨19, true, ((mkRat (32112079407) 200000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (95006783799) 100000000000))⟩,
    ⟨38, true, ((mkRat (518479897677) 1000000000000))⟩,
    ⟨49, true, ((mkRat (2397905281) 12500000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (866791) 1000000))⟩,
    ⟨14, false, ((mkRat (19330306091) 100000000000))⟩,
    ⟨17, false, ((mkRat (866791) 1000000))⟩,
    ⟨18, false, ((mkRat (704374302793) 1000000000000))⟩,
    ⟨34, false, ((mkRat (49419208243) 50000000000))⟩,
    ⟨38, false, ((mkRat (47219253577) 50000000000))⟩,
    ⟨39, false, ((mkRat (82641281069) 100000000000))⟩,
    ⟨47, false, ((mkRat (12098449729) 12500000000))⟩,
    ⟨48, false, ((mkRat (368745498709) 500000000000))⟩,
    ⟨134, false, ((mkRat (2608733631) 4000000000))⟩,
    ⟨138, false, ((mkRat (33357854213) 40000000000))⟩,
    ⟨178, false, ((mkRat (135716192791) 200000000000))⟩,
    ⟨234, false, ((mkRat (163421548703) 250000000000))⟩,
    ⟨347, false, ((mkRat (110736064461) 250000000000))⟩,
    ⟨348, false, ((mkRat (62897389047) 100000000000))⟩,
    ⟨478, false, ((mkRat (12352917141) 25000000000))⟩,
    ⟨18, true, ((mkRat (1083) 3125))⟩,
    ⟨48, true, ((mkRat (47229) 125000))⟩,
    ⟨368, false, ((mkRat (461947) 1000000))⟩,
    ⟨16, true, ((mkRat (178011) 1000000))⟩,
    ⟨36, true, ((mkRat (194879) 1000000))⟩,
    ⟨37, true, ((mkRat (148397) 1000000))⟩,
    ⟨347, true, ((mkRat (687) 5000))⟩,
    ⟨348, true, ((mkRat (327503) 1000000))⟩,
    ⟨146, true, ((mkRat (112337) 1000000))⟩,
    ⟨389, true, ((mkRat (80043) 500000))⟩,
    ⟨349, true, ((mkRat (126689) 1000000))⟩,
    ⟨19, true, ((mkRat (125767) 500000))⟩,
    ⟨169, true, ((mkRat (139) 1250))⟩,
    ⟨349, true, ((mkRat (9131) 62500))⟩,
    ⟨18, true, ((mkRat (218767) 500000))⟩,
    ⟨38, true, ((mkRat (540079) 1000000))⟩,
    ⟨49, true, ((mkRat (269751) 1000000))⟩,
    ⟨134, true, ((mkRat (298337) 1000000))⟩,
    ⟨168, true, ((mkRat (743) 2500))⟩,
    ⟨348, true, ((mkRat (199591) 500000))⟩,
    ⟨469, true, ((mkRat (27991) 250000))⟩,
    ⟨39, false, ((mkRat (202363) 250000))⟩,
    ⟨49, false, ((mkRat (132617) 250000))⟩,
    ⟨139, false, ((mkRat (139683) 250000))⟩,
    ⟨379, true, ((mkRat (15609) 125000))⟩,
    ⟨389, true, ((mkRat (81469) 500000))⟩,
    ⟨146, true, ((mkRat (116591) 1000000))⟩,
    ⟨368, true, ((mkRat (31177) 200000))⟩,
    ⟨146, true, ((mkRat (116691) 1000000))⟩,
    ⟨368, false, ((mkRat (443747) 1000000))⟩,
    ⟨169, true, ((mkRat (33973) 250000))⟩,
    ⟨369, true, ((mkRat (20967) 200000))⟩,
    ⟨347, true, ((mkRat (69) 500))⟩,
    ⟨134, true, ((mkRat (302691) 1000000))⟩,
    ⟨168, true, ((mkRat (80473) 250000))⟩,
    ⟨348, true, ((mkRat (201017) 500000))⟩,
    ⟨468, true, ((mkRat (74491) 250000))⟩,
    ⟨16, true, ((mkRat (209581) 1000000))⟩,
    ⟨37, true, ((mkRat (154799) 1000000))⟩,
    ⟨347, true, ((mkRat (174503) 1000000))⟩,
    ⟨368, true, ((mkRat (19667) 125000))⟩,
    ⟨146, true, ((mkRat (32477) 250000))⟩,
    ⟨19, true, ((mkRat (286861) 1000000))⟩,
    ⟨18, true, ((mkRat (472861) 1000000))⟩,
    ⟨37, true, ((mkRat (78347) 500000))⟩,
    ⟨38, true, ((mkRat (61461) 100000))⟩,
    ⟨49, true, ((mkRat (286711) 1000000))⟩,
    ⟨39, true, ((mkRat (113139) 200000))⟩,
    ⟨134, true, ((mkRat (78977) 250000))⟩,
    ⟨368, false, ((mkRat (83811) 200000))⟩,
    ⟨469, true, ((mkRat (113783) 1000000))⟩,
    ⟨349, false, ((mkRat (36967) 125000))⟩,
    ⟨379, true, ((mkRat (125967) 1000000))⟩,
    ⟨389, true, ((mkRat (86389) 500000))⟩,
    ⟨146, true, ((mkRat (132307) 1000000))⟩,
    ⟨368, true, ((mkRat (158973) 1000000))⟩,
    ⟨169, true, ((mkRat (71739) 500000))⟩,
    ⟨369, true, ((mkRat (105417) 1000000))⟩,
    ⟨134, true, ((mkRat (318307) 1000000))⟩,
    ⟨168, true, ((mkRat (164739) 500000))⟩,
    ⟨348, true, ((mkRat (205937) 500000))⟩,
    ⟨468, true, ((mkRat (299783) 1000000))⟩,
    ⟨37, true, ((mkRat (19999) 125000))⟩,
    ⟨347, true, ((mkRat (88363) 500000))⟩,
    ⟨146, true, ((mkRat (2793) 20000))⟩,
    ⟨789, true, ((mkRat (46973) 500000))⟩,
    ⟨19, true, ((mkRat (9293) 31250))⟩,
    ⟨13, false, ((mkRat (863381) 1000000))⟩,
    ⟨18, true, ((mkRat (30211) 62500))⟩,
    ⟨38, true, ((mkRat (12489) 20000))⟩,
    ⟨134, true, ((mkRat (6513) 20000))⟩,
    ⟨368, false, ((mkRat (411469) 1000000))⟩,
    ⟨39, false, ((mkRat (809001) 1000000))⟩,
    ⟨349, false, ((mkRat (294449) 1000000))⟩,
    ⟨379, true, ((mkRat (126403) 1000000))⟩,
    ⟨389, true, ((mkRat (174077) 1000000))⟩,
    ⟨368, true, ((mkRat (159913) 1000000))⟩,
    ⟨169, true, ((mkRat (73189) 500000))⟩,
    ⟨369, true, ((mkRat (52797) 500000))⟩,
    ⟨168, true, ((mkRat (166189) 500000))⟩,
    ⟨348, true, ((mkRat (413173) 1000000))⟩,
    ⟨16, true, ((mkRat (219931) 1000000))⟩,
    ⟨37, true, ((mkRat (160309) 1000000))⟩,
    ⟨347, true, ((mkRat (88697) 500000))⟩,
    ⟨146, true, ((mkRat (893) 6250))⟩,
    ⟨789, true, ((mkRat (11863) 125000))⟩,
    ⟨19, true, ((mkRat (37613) 125000))⟩,
    ⟨13, false, ((mkRat (428019) 500000))⟩,
    ⟨18, true, ((mkRat (60863) 125000))⟩,
    ⟨38, true, ((mkRat (625749) 1000000))⟩,
    ⟨49, true, ((mkRat (143581) 500000))⟩,
    ⟨134, true, ((mkRat (4111) 12500))⟩,
    ⟨368, false, ((mkRat (408569) 1000000))⟩,
    ⟨469, true, ((mkRat (14229) 125000))⟩,
    ⟨39, false, ((mkRat (25251) 31250))⟩,
    ⟨349, false, ((mkRat (294023) 1000000))⟩,
    ⟨379, true, ((mkRat (31611) 250000))⟩,
    ⟨389, true, ((mkRat (174249) 1000000))⟩,
    ⟨368, true, ((mkRat (160161) 1000000))⟩,
    ⟨169, true, ((mkRat (73817) 500000))⟩,
    ⟨369, true, ((mkRat (2641) 25000))⟩,
    ⟨168, true, ((mkRat (166817) 500000))⟩,
    ⟨348, true, ((mkRat (82669) 200000))⟩,
    ⟨468, true, ((mkRat (37479) 125000))⟩,
    ⟨16, true, ((mkRat (27619) 125000))⟩,
    ⟨37, true, ((mkRat (40101) 250000))⟩,
    ⟨347, true, ((mkRat (22209) 125000))⟩,
    ⟨146, true, ((mkRat (144191) 1000000))⟩,
    ⟨789, true, ((mkRat (95109) 1000000))⟩,
    ⟨19, true, ((mkRat (302201) 1000000))⟩,
    ⟨13, false, ((mkRat (106601) 125000))⟩,
    ⟨18, true, ((mkRat (488201) 1000000))⟩,
    ⟨38, true, ((mkRat (625921) 1000000))⟩,
    ⟨49, true, ((mkRat (288131) 1000000))⟩,
    ⟨134, true, ((mkRat (330191) 1000000))⟩,
    ⟨368, false, ((mkRat (407313) 1000000))⟩,
    ⟨469, true, ((mkRat (7121) 62500))⟩,
    ⟨39, false, ((mkRat (161521) 200000))⟩,
    ⟨349, false, ((mkRat (5877) 20000))⟩,
    ⟨379, true, ((mkRat (126457) 1000000))⟩,
    ⟨389, true, ((mkRat (174271) 1000000))⟩,
    ⟨368, true, ((mkRat (80111) 500000))⟩,
    ⟨169, true, ((mkRat (9259) 62500))⟩,
    ⟨369, true, ((mkRat (26413) 250000))⟩,
    ⟨168, true, ((mkRat (5221) 15625))⟩,
    ⟨348, true, ((mkRat (413367) 1000000))⟩,
    ⟨468, true, ((mkRat (9373) 31250))⟩,
    ⟨16, true, ((mkRat (221351) 1000000))⟩,
    ⟨37, true, ((mkRat (160443) 1000000))⟩,
    ⟨347, true, ((mkRat (44447) 250000))⟩,
    ⟨368, true, ((mkRat (160237) 1000000))⟩,
    ⟨146, true, ((mkRat (18097) 125000))⟩,
    ⟨789, true, ((mkRat (11897) 125000))⟩,
    ⟨19, true, ((mkRat (37837) 125000))⟩,
    ⟨13, false, ((mkRat (851497) 1000000))⟩,
    ⟨18, true, ((mkRat (61087) 125000))⟩,
    ⟨38, true, ((mkRat (625943) 1000000))⟩,
    ⟨49, true, ((mkRat (144279) 500000))⟩,
    ⟨134, true, ((mkRat (41347) 125000))⟩,
    ⟨368, false, ((mkRat (406803) 1000000))⟩,
    ⟨469, true, ((mkRat (113981) 1000000))⟩,
    ⟨39, false, ((mkRat (100929) 125000))⟩,
    ⟨349, false, ((mkRat (73443) 250000))⟩,
    ⟨379, true, ((mkRat (63231) 500000))⟩,
    ⟨389, true, ((mkRat (87137) 500000))⟩,
    ⟨169, true, ((mkRat (148359) 1000000))⟩,
    ⟨369, true, ((mkRat (52827) 500000))⟩,
    ⟨168, true, ((mkRat (334359) 1000000))⟩,
    ⟨348, true, ((mkRat (41337) 100000))⟩,
    ⟨468, true, ((mkRat (299981) 1000000))⟩,
    ⟨16, true, ((mkRat (110757) 500000))⟩,
    ⟨37, true, ((mkRat (8023) 50000))⟩,
    ⟨347, true, ((mkRat (35567) 200000))⟩,
    ⟨368, true, ((mkRat (2003) 12500))⟩,
    ⟨146, true, ((mkRat (145017) 1000000))⟩,
    ⟨789, true, ((mkRat (23801) 250000))⟩,
    ⟨19, true, ((mkRat (151449) 500000))⟩,
    ⟨13, false, ((mkRat (26591) 31250))⟩,
    ⟨18, true, ((mkRat (244449) 500000))⟩,
    ⟨38, true, ((mkRat (312973) 500000))⟩,
    ⟨49, true, ((mkRat (288731) 1000000))⟩,
    ⟨134, true, ((mkRat (331017) 1000000))⟩,
    ⟨368, false, ((mkRat (101647) 250000))⟩,
    ⟨469, true, ((mkRat (57) 500))⟩,
    ⟨39, false, ((mkRat (161471) 200000))⟩,
    ⟨349, false, ((mkRat (293741) 1000000))⟩,
    ⟨379, true, ((mkRat (1976) 15625))⟩,
    ⟨389, true, ((mkRat (6971) 40000))⟩,
    ⟨169, true, ((mkRat (148449) 1000000))⟩,
    ⟨369, true, ((mkRat (21131) 200000))⟩,
    ⟨168, true, ((mkRat (334449) 1000000))⟩,
    ⟨348, true, ((mkRat (413371) 1000000))⟩,
    ⟨468, true, ((mkRat (3) 10))⟩,
    ⟨16, true, ((mkRat (221581) 1000000))⟩,
    ⟨37, true, ((mkRat (80233) 500000))⟩,
    ⟨347, true, ((mkRat (35571) 200000))⟩,
    ⟨368, true, ((mkRat (160241) 1000000))⟩,
    ⟨146, true, ((mkRat (145119) 1000000))⟩,
    ⟨789, true, ((mkRat (19043) 200000))⟩,
    ⟨19, true, ((mkRat (15149) 50000))⟩,
    ⟨13, false, ((mkRat (850671) 1000000))⟩,
    ⟨18, true, ((mkRat (24449) 50000))⟩,
    ⟨49, true, ((mkRat (36101) 125000))⟩,
    ⟨134, true, ((mkRat (331119) 1000000))⟩,
    ⟨368, false, ((mkRat (203249) 500000))⟩,
    ⟨469, true, ((mkRat (14251) 125000))⟩,
    ⟨39, false, ((mkRat (807323) 1000000))⟩,
    ⟨349, false, ((mkRat (293727) 1000000))⟩,
    ⟨379, true, ((mkRat (25293) 200000))⟩,
    ⟨169, true, ((mkRat (148487) 1000000))⟩,
    ⟨168, true, ((mkRat (334487) 1000000))⟩,
    ⟨468, true, ((mkRat (37501) 125000))⟩,
    ⟨16, true, ((mkRat (221609) 1000000))⟩,
    ⟨37, true, ((mkRat (160469) 1000000))⟩,
    ⟨347, true, ((mkRat (22233) 125000))⟩,
    ⟨146, true, ((mkRat (145161) 1000000))⟩,
    ⟨789, true, ((mkRat (4761) 50000))⟩,
    ⟨19, true, ((mkRat (151507) 500000))⟩,
    ⟨13, false, ((mkRat (850569) 1000000))⟩,
    ⟨18, true, ((mkRat (244507) 500000))⟩,
    ⟨49, true, ((mkRat (7221) 25000))⟩,
    ⟨134, true, ((mkRat (331161) 1000000))⟩,
    ⟨368, false, ((mkRat (20323) 50000))⟩,
    ⟨469, true, ((mkRat (28503) 250000))⟩,
    ⟨39, false, ((mkRat (80731) 100000))⟩,
    ⟨349, false, ((mkRat (146861) 500000))⟩,
    ⟨379, true, ((mkRat (63233) 500000))⟩,
    ⟨169, true, ((mkRat (148503) 1000000))⟩,
    ⟨168, true, ((mkRat (334503) 1000000))⟩,
    ⟨468, true, ((mkRat (75003) 250000))⟩,
    ⟨37, true, ((mkRat (16047) 100000))⟩,
    ⟨146, true, ((mkRat (7259) 50000))⟩,
    ⟨789, true, ((mkRat (47611) 500000))⟩,
    ⟨19, true, ((mkRat (75757) 250000))⟩,
    ⟨13, false, ((mkRat (850527) 1000000))⟩,
    ⟨18, true, ((mkRat (122257) 250000))⟩,
    ⟨49, true, ((mkRat (288853) 1000000))⟩,
    ⟨48, true, ((mkRat (474853) 1000000))⟩,
    ⟨134, true, ((mkRat (16559) 50000))⟩,
    ⟨478, true, ((mkRat (140611) 500000))⟩,
    ⟨16, true, ((mkRat (221623) 1000000))⟩,
    ⟨46, true, ((mkRat (21239) 62500))⟩,
    ⟨139, true, ((mkRat (91791) 250000))⟩]
theorem ppmp_node_rmpppppmmStage0Records_eq : ppmp_node_rmpppppmmStage0Records = ppmp_node_rmpppppmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmpppppmmStage0Area0_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area1_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area2_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area3_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area4_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area5_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area6_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area7_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area8_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area9_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area10_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area11_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area12_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area13_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area14_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area15_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area16_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area17_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area18_checked :
    ppmp_node_rmpppppmmStage0.area.checkSlice .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records (216,7) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Area_checked :
    ppmp_node_rmpppppmmStage0.area.check .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmpppppmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 7)] ppmp_node_rmpppppmmStage0Records_eq (by decide +kernel) ppmp_node_rmpppppmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppppmmStage0Area0_checked, ppmp_node_rmpppppmmStage0Area1_checked, ppmp_node_rmpppppmmStage0Area2_checked, ppmp_node_rmpppppmmStage0Area3_checked, ppmp_node_rmpppppmmStage0Area4_checked, ppmp_node_rmpppppmmStage0Area5_checked, ppmp_node_rmpppppmmStage0Area6_checked, ppmp_node_rmpppppmmStage0Area7_checked, ppmp_node_rmpppppmmStage0Area8_checked, ppmp_node_rmpppppmmStage0Area9_checked, ppmp_node_rmpppppmmStage0Area10_checked, ppmp_node_rmpppppmmStage0Area11_checked, ppmp_node_rmpppppmmStage0Area12_checked, ppmp_node_rmpppppmmStage0Area13_checked, ppmp_node_rmpppppmmStage0Area14_checked, ppmp_node_rmpppppmmStage0Area15_checked, ppmp_node_rmpppppmmStage0Area16_checked, ppmp_node_rmpppppmmStage0Area17_checked, ppmp_node_rmpppppmmStage0Area18_checked]

theorem ppmp_node_rmpppppmmStage0Factors0_checked :
    (listSlice ppmp_node_rmpppppmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Factors1_checked :
    (listSlice ppmp_node_rmpppppmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Factors2_checked :
    (listSlice ppmp_node_rmpppppmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Factors3_checked :
    (listSlice ppmp_node_rmpppppmmStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Factors_checked : ppmp_node_rmpppppmmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppppmmStage0Factors0_checked, ppmp_node_rmpppppmmStage0Factors1_checked, ppmp_node_rmpppppmmStage0Factors2_checked, ppmp_node_rmpppppmmStage0Factors3_checked]

def ppmp_node_rmpppppmmStage0CutData1 : List Cut := (ppmp_node_rmpppppmmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmpppppmmStage0CutBox1 : Box := [((mkRat (601789) 1000000), (mkRat (850527) 1000000)), ((mkRat (207681) 500000), (mkRat (429221) 500000)), ((mkRat (21667) 200000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (109997) 200000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]
theorem ppmp_node_rmpppppmmStage0Cut1_checked : fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0CutData1 = some ppmp_node_rmpppppmmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmpppppmmStage0CutData2 : List Cut := (ppmp_node_rmpppppmmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmpppppmmStage0CutBox2 : Box := [((mkRat (601789) 1000000), (mkRat (850527) 1000000)), ((mkRat (207681) 500000), (mkRat (429143) 500000)), ((mkRat (21667) 200000), (mkRat (223901) 1000000)), ((mkRat (109343) 1000000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (327143) 1000000), (mkRat (75557) 125000)), ((mkRat (57497) 100000), (mkRat (406273) 500000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]
theorem ppmp_node_rmpppppmmStage0Cut2_checked : fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0CutBox1 ppmp_node_rmpppppmmStage0CutData2 = some ppmp_node_rmpppppmmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmpppppmmStage0CutData3 : List Cut := (ppmp_node_rmpppppmmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmpppppmmStage0CutBox3 : Box := [((mkRat (601789) 1000000), (mkRat (82969) 100000)), ((mkRat (207681) 500000), (mkRat (429143) 500000)), ((mkRat (21667) 200000), (mkRat (223901) 1000000)), ((mkRat (109343) 1000000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (77467) 200000), (mkRat (75557) 125000)), ((mkRat (23977) 40000), (mkRat (406273) 500000)), ((mkRat (447417) 500000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]
theorem ppmp_node_rmpppppmmStage0Cut3_checked : fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0CutBox2 ppmp_node_rmpppppmmStage0CutData3 = some ppmp_node_rmpppppmmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmpppppmmStage0CutData4 : List Cut := (ppmp_node_rmpppppmmStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rmpppppmmStage0CutBox4 : Box := [((mkRat (601789) 1000000), (mkRat (82969) 100000)), ((mkRat (207681) 500000), (mkRat (429143) 500000)), ((mkRat (21667) 200000), (mkRat (223901) 1000000)), ((mkRat (109343) 1000000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (53423) 200000), (mkRat (2534) 3125)), ((mkRat (4048) 15625), (mkRat (143341) 250000)), ((mkRat (25797) 31250), 1), ((mkRat (77467) 200000), (mkRat (120017) 200000)), ((mkRat (23977) 40000), (mkRat (406273) 500000)), ((mkRat (447417) 500000), 1), ((mkRat (385439) 1000000), (mkRat (29713) 40000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]
theorem ppmp_node_rmpppppmmStage0Cut4_checked : fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0CutBox3 ppmp_node_rmpppppmmStage0CutData4 = some ppmp_node_rmpppppmmStage0CutBox4 := by
  decide +kernel

def ppmp_node_rmpppppmmStage0CutData5 : List Cut := (ppmp_node_rmpppppmmStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rmpppppmmStage0CutBox5 : Box := [((mkRat (601789) 1000000), (mkRat (82969) 100000)), ((mkRat (207681) 500000), (mkRat (429143) 500000)), ((mkRat (21667) 200000), (mkRat (223901) 1000000)), ((mkRat (109343) 1000000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (53423) 200000), (mkRat (2534) 3125)), ((mkRat (4048) 15625), (mkRat (143341) 250000)), ((mkRat (25797) 31250), 1), ((mkRat (77467) 200000), (mkRat (120017) 200000)), ((mkRat (23977) 40000), (mkRat (406273) 500000)), ((mkRat (447417) 500000), 1), ((mkRat (41573) 100000), (mkRat (43983) 62500)), ((mkRat (146981) 250000), (mkRat (867749) 1000000))]
theorem ppmp_node_rmpppppmmStage0Cut5_checked : fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0CutBox4 ppmp_node_rmpppppmmStage0CutData5 = some ppmp_node_rmpppppmmStage0CutBox5 := by
  decide +kernel

def ppmp_node_rmpppppmmStage0CutData6 : List Cut := (ppmp_node_rmpppppmmStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rmpppppmmStage0CutBox6 : Box := [((mkRat (601789) 1000000), (mkRat (82969) 100000)), ((mkRat (207681) 500000), (mkRat (429143) 500000)), ((mkRat (21667) 200000), (mkRat (223901) 1000000)), ((mkRat (109343) 1000000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (186021) 500000), (mkRat (2534) 3125)), ((mkRat (294657) 1000000), (mkRat (143341) 250000)), ((mkRat (25797) 31250), 1), ((mkRat (77467) 200000), (mkRat (120017) 200000)), ((mkRat (23977) 40000), (mkRat (406273) 500000)), ((mkRat (447417) 500000), 1), ((mkRat (41573) 100000), (mkRat (342011) 500000)), ((mkRat (610733) 1000000), (mkRat (867749) 1000000))]
theorem ppmp_node_rmpppppmmStage0Cut6_checked : fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0CutBox5 ppmp_node_rmpppppmmStage0CutData6 = some ppmp_node_rmpppppmmStage0CutBox6 := by
  decide +kernel

def ppmp_node_rmpppppmmStage0CutData7 : List Cut := (ppmp_node_rmpppppmmStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rmpppppmmStage0CutBox7 : Box := [((mkRat (601789) 1000000), (mkRat (82969) 100000)), ((mkRat (207681) 500000), (mkRat (429143) 500000)), ((mkRat (21667) 200000), (mkRat (55523) 250000)), ((mkRat (109343) 1000000), (mkRat (222971) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (186021) 500000), (mkRat (2441) 3125)), ((mkRat (294657) 1000000), (mkRat (143341) 250000)), ((mkRat (25797) 31250), 1), ((mkRat (77467) 200000), (mkRat (120017) 200000)), ((mkRat (23977) 40000), (mkRat (406273) 500000)), ((mkRat (447417) 500000), 1), ((mkRat (41573) 100000), (mkRat (680383) 1000000)), ((mkRat (631419) 1000000), (mkRat (867749) 1000000))]
theorem ppmp_node_rmpppppmmStage0Cut7_checked : fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0CutBox6 ppmp_node_rmpppppmmStage0CutData7 = some ppmp_node_rmpppppmmStage0CutBox7 := by
  decide +kernel

def ppmp_node_rmpppppmmStage0CutData8 : List Cut := (ppmp_node_rmpppppmmStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rmpppppmmStage0CutBox8 : Box := [((mkRat (300923) 500000), (mkRat (82969) 100000)), ((mkRat (83749) 200000), (mkRat (429143) 500000)), ((mkRat (21671) 200000), (mkRat (55523) 250000)), ((mkRat (109343) 1000000), (mkRat (222971) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (186021) 500000), (mkRat (2441) 3125)), ((mkRat (294657) 1000000), (mkRat (143341) 250000)), ((mkRat (837047) 1000000), 1), ((mkRat (77467) 200000), (mkRat (120017) 200000)), ((mkRat (23977) 40000), (mkRat (406273) 500000)), ((mkRat (447417) 500000), 1), ((mkRat (41573) 100000), (mkRat (680383) 1000000)), ((mkRat (631419) 1000000), (mkRat (867749) 1000000))]
theorem ppmp_node_rmpppppmmStage0Cut8_checked : fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0CutBox7 ppmp_node_rmpppppmmStage0CutData8 = some ppmp_node_rmpppppmmStage0CutBox8 := by
  decide +kernel

def ppmp_node_rmpppppmmStage0CutData9 : List Cut := (ppmp_node_rmpppppmmStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rmpppppmmStage0CutBox9 : Box := [((mkRat (300923) 500000), (mkRat (82969) 100000)), ((mkRat (83749) 200000), (mkRat (212427) 250000)), ((mkRat (21671) 200000), (mkRat (55523) 250000)), ((mkRat (11209) 100000), (mkRat (222971) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (186021) 500000), (mkRat (2441) 3125)), ((mkRat (294657) 1000000), (mkRat (143341) 250000)), ((mkRat (867797) 1000000), 1), ((mkRat (77471) 200000), (mkRat (120017) 200000)), ((mkRat (23977) 40000), (mkRat (101359) 125000)), ((mkRat (447417) 500000), 1), ((mkRat (41573) 100000), (mkRat (680383) 1000000)), ((mkRat (631419) 1000000), (mkRat (867749) 1000000))]
theorem ppmp_node_rmpppppmmStage0Cut9_checked : fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0CutBox8 ppmp_node_rmpppppmmStage0CutData9 = some ppmp_node_rmpppppmmStage0CutBox9 := by
  decide +kernel

def ppmp_node_rmpppppmmStage0CutData10 : List Cut := (ppmp_node_rmpppppmmStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rmpppppmmStage0CutBox10 : Box := [((mkRat (300923) 500000), (mkRat (51853) 62500)), ((mkRat (83749) 200000), (mkRat (212427) 250000)), ((mkRat (21671) 200000), (mkRat (55523) 250000)), ((mkRat (11209) 100000), (mkRat (222971) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (186021) 500000), (mkRat (2441) 3125)), ((mkRat (294657) 1000000), (mkRat (114133) 200000)), ((mkRat (867797) 1000000), 1), ((mkRat (77471) 200000), (mkRat (119511) 200000)), ((mkRat (74937) 125000), (mkRat (101359) 125000)), ((mkRat (895687) 1000000), 1), ((mkRat (41573) 100000), (mkRat (680383) 1000000)), ((mkRat (631419) 1000000), (mkRat (867749) 1000000))]
theorem ppmp_node_rmpppppmmStage0Cut10_checked : fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0CutBox9 ppmp_node_rmpppppmmStage0CutData10 = some ppmp_node_rmpppppmmStage0CutBox10 := by
  decide +kernel

def ppmp_node_rmpppppmmStage0CutData11 : List Cut := (ppmp_node_rmpppppmmStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rmpppppmmStage0CutBox11 : Box := [((mkRat (300923) 500000), (mkRat (51853) 62500)), ((mkRat (83749) 200000), (mkRat (212427) 250000)), ((mkRat (21671) 200000), (mkRat (55523) 250000)), ((mkRat (11209) 100000), (mkRat (222971) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (374501) 1000000), (mkRat (2441) 3125)), ((mkRat (30937) 100000), (mkRat (114133) 200000)), ((mkRat (867797) 1000000), 1), ((mkRat (77471) 200000), (mkRat (119511) 200000)), ((mkRat (74937) 125000), (mkRat (101359) 125000)), ((mkRat (895687) 1000000), 1), ((mkRat (53507) 125000), (mkRat (680383) 1000000)), ((mkRat (662353) 1000000), (mkRat (27091) 31250))]
theorem ppmp_node_rmpppppmmStage0Cut11_checked : fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0CutBox10 ppmp_node_rmpppppmmStage0CutData11 = some ppmp_node_rmpppppmmStage0CutBox11 := by
  decide +kernel

def ppmp_node_rmpppppmmStage0CutData12 : List Cut := (ppmp_node_rmpppppmmStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rmpppppmmStage0CutBox12 : Box := [((mkRat (300923) 500000), (mkRat (51853) 62500)), ((mkRat (423333) 1000000), (mkRat (212427) 250000)), ((mkRat (21671) 200000), (mkRat (43937) 200000)), ((mkRat (11209) 100000), (mkRat (111477) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (374501) 1000000), (mkRat (777649) 1000000)), ((mkRat (30937) 100000), (mkRat (114133) 200000)), ((mkRat (867797) 1000000), 1), ((mkRat (77471) 200000), (mkRat (119511) 200000)), ((mkRat (74937) 125000), (mkRat (101359) 125000)), ((mkRat (895687) 1000000), 1), ((mkRat (53507) 125000), (mkRat (670479) 1000000)), ((mkRat (662353) 1000000), (mkRat (27091) 31250))]
theorem ppmp_node_rmpppppmmStage0Cut12_checked : fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0CutBox11 ppmp_node_rmpppppmmStage0CutData12 = some ppmp_node_rmpppppmmStage0CutBox12 := by
  decide +kernel

def ppmp_node_rmpppppmmStage0CutData13 : List Cut := (ppmp_node_rmpppppmmStage0.coordinate.updates.drop 60).take 5
def ppmp_node_rmpppppmmStage0CutBox13 : Box := [((mkRat (603089) 1000000), (mkRat (51853) 62500)), ((mkRat (423333) 1000000), (mkRat (104889) 125000)), ((mkRat (109449) 1000000), (mkRat (43937) 200000)), ((mkRat (11209) 100000), (mkRat (111477) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (374501) 1000000), (mkRat (777649) 1000000)), ((mkRat (30937) 100000), (mkRat (114133) 200000)), ((mkRat (869647) 1000000), 1), ((mkRat (77471) 200000), (mkRat (119511) 200000)), ((mkRat (74937) 125000), (mkRat (202367) 250000)), ((mkRat (895687) 1000000), 1), ((mkRat (53507) 125000), (mkRat (670479) 1000000)), ((mkRat (662353) 1000000), (mkRat (27091) 31250))]
theorem ppmp_node_rmpppppmmStage0Cut13_checked : fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0CutBox12 ppmp_node_rmpppppmmStage0CutData13 = some ppmp_node_rmpppppmmStage0CutBox13 := by
  decide +kernel

def ppmp_node_rmpppppmmStage0CutData14 : List Cut := (ppmp_node_rmpppppmmStage0.coordinate.updates.drop 65).take 5
def ppmp_node_rmpppppmmStage0CutBox14 : Box := [((mkRat (603089) 1000000), (mkRat (414659) 500000)), ((mkRat (423333) 1000000), (mkRat (104889) 125000)), ((mkRat (109449) 1000000), (mkRat (43937) 200000)), ((mkRat (11209) 100000), (mkRat (111477) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (374501) 1000000), (mkRat (777649) 1000000)), ((mkRat (30937) 100000), (mkRat (114133) 200000)), ((mkRat (869647) 1000000), 1), ((mkRat (388449) 1000000), (mkRat (74593) 125000)), ((mkRat (601833) 1000000), (mkRat (202367) 250000)), ((mkRat (897503) 1000000), 1), ((mkRat (53507) 125000), (mkRat (670479) 1000000)), ((mkRat (662353) 1000000), (mkRat (27091) 31250))]
theorem ppmp_node_rmpppppmmStage0Cut14_checked : fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0CutBox13 ppmp_node_rmpppppmmStage0CutData14 = some ppmp_node_rmpppppmmStage0CutBox14 := by
  decide +kernel

def ppmp_node_rmpppppmmStage0CutData15 : List Cut := (ppmp_node_rmpppppmmStage0.coordinate.updates.drop 70).take 5
def ppmp_node_rmpppppmmStage0CutBox15 : Box := [((mkRat (603089) 1000000), (mkRat (414659) 500000)), ((mkRat (423333) 1000000), (mkRat (104889) 125000)), ((mkRat (109449) 1000000), (mkRat (43937) 200000)), ((mkRat (11209) 100000), (mkRat (111477) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (374501) 1000000), (mkRat (777649) 1000000)), ((mkRat (31221) 100000), (mkRat (569801) 1000000)), ((mkRat (869647) 1000000), 1), ((mkRat (388449) 1000000), (mkRat (74593) 125000)), ((mkRat (601833) 1000000), (mkRat (202367) 250000)), ((mkRat (897503) 1000000), 1), ((mkRat (107339) 250000), (mkRat (670479) 1000000)), ((mkRat (671993) 1000000), (mkRat (216661) 250000))]
theorem ppmp_node_rmpppppmmStage0Cut15_checked : fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0CutBox14 ppmp_node_rmpppppmmStage0CutData15 = some ppmp_node_rmpppppmmStage0CutBox15 := by
  decide +kernel

def ppmp_node_rmpppppmmStage0CutData16 : List Cut := (ppmp_node_rmpppppmmStage0.coordinate.updates.drop 75).take 4
def ppmp_node_rmpppppmmStage0CutBox16 : Box := [((mkRat (603089) 1000000), (mkRat (414659) 500000)), ((mkRat (423333) 1000000), (mkRat (104889) 125000)), ((mkRat (109449) 1000000), (mkRat (43937) 200000)), ((mkRat (11209) 100000), (mkRat (221999) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (374819) 1000000), (mkRat (155337) 200000)), ((mkRat (31221) 100000), (mkRat (569801) 1000000)), ((mkRat (869647) 1000000), 1), ((mkRat (388449) 1000000), (mkRat (74593) 125000)), ((mkRat (601833) 1000000), (mkRat (202367) 250000)), ((mkRat (897503) 1000000), 1), ((mkRat (107339) 250000), (mkRat (668083) 1000000)), ((mkRat (671993) 1000000), (mkRat (216661) 250000))]
theorem ppmp_node_rmpppppmmStage0Cut16_checked : fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0CutBox15 ppmp_node_rmpppppmmStage0CutData16 = some ppmp_node_rmpppppmmStage0CutBox16 := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0.coordinate.updates = some ppmp_node_rmpppppmmStage0.coordinate.final := by
  let chunks := ppmp_node_rmpppppmmStage0CutData1 ++ (ppmp_node_rmpppppmmStage0CutData2 ++ (ppmp_node_rmpppppmmStage0CutData3 ++ (ppmp_node_rmpppppmmStage0CutData4 ++ (ppmp_node_rmpppppmmStage0CutData5 ++ (ppmp_node_rmpppppmmStage0CutData6 ++ (ppmp_node_rmpppppmmStage0CutData7 ++ (ppmp_node_rmpppppmmStage0CutData8 ++ (ppmp_node_rmpppppmmStage0CutData9 ++ (ppmp_node_rmpppppmmStage0CutData10 ++ (ppmp_node_rmpppppmmStage0CutData11 ++ (ppmp_node_rmpppppmmStage0CutData12 ++ (ppmp_node_rmpppppmmStage0CutData13 ++ (ppmp_node_rmpppppmmStage0CutData14 ++ (ppmp_node_rmpppppmmStage0CutData15 ++ (ppmp_node_rmpppppmmStage0CutData16)))))))))))))))
  have hUpdates : chunks = ppmp_node_rmpppppmmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmpppppmmStage0CutBox16 = ppmp_node_rmpppppmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0Input updates = some ppmp_node_rmpppppmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmpppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmpppppmmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage0Cut3_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage0Cut4_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage0Cut5_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage0Cut6_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage0Cut7_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage0Cut8_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage0Cut9_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage0Cut10_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage0Cut11_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage0Cut12_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage0Cut13_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage0Cut14_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage0Cut15_checked (ppmp_node_rmpppppmmStage0Cut16_checked)))))))))))))))))

theorem ppmp_node_rmpppppmmStage0Coordinate_checked :
    ppmp_node_rmpppppmmStage0.coordinate.check .ppmp ppmp_node_rmpppppmmStage0Input ppmp_node_rmpppppmmStage0Facts3 ppmp_node_rmpppppmmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmpppppmmStage0Factors_checked ppmp_node_rmpppppmmStage0Cuts_checked

theorem ppmp_node_rmpppppmmStage0_checked : ppmp_node_rmpppppmmStage0.check .ppmp ppmp_node_rmpppppmmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmpppppmmStage0Signs_checked ppmp_node_rmpppppmmStage0Area_checked (ppmp_node_rmpppppmmStage0Records_eq ▸ ppmp_node_rmpppppmmStage0Coordinate_checked)

def ppmp_node_rmpppppmmStage1Input : Box := [((mkRat (603089) 1000000), (mkRat (414659) 500000)), ((mkRat (423333) 1000000), (mkRat (104889) 125000)), ((mkRat (109449) 1000000), (mkRat (43937) 200000)), ((mkRat (11209) 100000), (mkRat (221999) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (374819) 1000000), (mkRat (155337) 200000)), ((mkRat (31221) 100000), (mkRat (569801) 1000000)), ((mkRat (869647) 1000000), 1), ((mkRat (388449) 1000000), (mkRat (74593) 125000)), ((mkRat (601833) 1000000), (mkRat (202367) 250000)), ((mkRat (897503) 1000000), 1), ((mkRat (107339) 250000), (mkRat (668083) 1000000)), ((mkRat (671993) 1000000), (mkRat (216661) 250000))]

def ppmp_node_rmpppppmmStage1Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmpppppmmStage1SignData1 : List SignStep := (ppmp_node_rmpppppmmStage1.signs.drop 0).take 8
def ppmp_node_rmpppppmmStage1Facts1 : List SFact := ppmp_node_rmpppppmmStage1SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppppmmStage1Facts0
theorem ppmp_node_rmpppppmmStage1Signs1_checked :
    replaySigns .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts0 ppmp_node_rmpppppmmStage1SignData1 = some ppmp_node_rmpppppmmStage1Facts1 := by
  decide +kernel

def ppmp_node_rmpppppmmStage1SignData2 : List SignStep := (ppmp_node_rmpppppmmStage1.signs.drop 8).take 8
def ppmp_node_rmpppppmmStage1Facts2 : List SFact := ppmp_node_rmpppppmmStage1SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppppmmStage1Facts1
theorem ppmp_node_rmpppppmmStage1Signs2_checked :
    replaySigns .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts1 ppmp_node_rmpppppmmStage1SignData2 = some ppmp_node_rmpppppmmStage1Facts2 := by
  decide +kernel

def ppmp_node_rmpppppmmStage1SignData3 : List SignStep := (ppmp_node_rmpppppmmStage1.signs.drop 16).take 4
def ppmp_node_rmpppppmmStage1Facts3 : List SFact := ppmp_node_rmpppppmmStage1SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppppmmStage1Facts2
theorem ppmp_node_rmpppppmmStage1Signs3_checked :
    replaySigns .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts2 ppmp_node_rmpppppmmStage1SignData3 = some ppmp_node_rmpppppmmStage1Facts3 := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Signs_checked :
    replaySigns .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts0 ppmp_node_rmpppppmmStage1.signs = some ppmp_node_rmpppppmmStage1Facts3 := by
  let chunks := ppmp_node_rmpppppmmStage1SignData1 ++ (ppmp_node_rmpppppmmStage1SignData2 ++ (ppmp_node_rmpppppmmStage1SignData3))
  have hSteps : chunks = ppmp_node_rmpppppmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts0 steps = some ppmp_node_rmpppppmmStage1Facts3)
    hSteps (replaySigns_compose ppmp_node_rmpppppmmStage1Signs1_checked (replaySigns_compose ppmp_node_rmpppppmmStage1Signs2_checked (ppmp_node_rmpppppmmStage1Signs3_checked)))

theorem ppmp_node_rmpppppmmStage1Seeds0_checked :
    (listSlice ppmp_node_rmpppppmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Seeds1_checked :
    (listSlice ppmp_node_rmpppppmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Seeds2_checked :
    (listSlice ppmp_node_rmpppppmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Seeds3_checked :
    (listSlice ppmp_node_rmpppppmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Seeds4_checked :
    (listSlice ppmp_node_rmpppppmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Seeds5_checked :
    (listSlice ppmp_node_rmpppppmmStage1.area.seeds (40,5)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Seeds_checked : ppmp_node_rmpppppmmStage1.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppppmmStage1Seeds0_checked, ppmp_node_rmpppppmmStage1Seeds1_checked, ppmp_node_rmpppppmmStage1Seeds2_checked, ppmp_node_rmpppppmmStage1Seeds3_checked, ppmp_node_rmpppppmmStage1Seeds4_checked, ppmp_node_rmpppppmmStage1Seeds5_checked]

def ppmp_node_rmpppppmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (603089) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨19, true, ((mkRat (64734970171) 250000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (190246029937) 200000000000))⟩,
    ⟨37, true, ((mkRat (42191) 250000))⟩,
    ⟨38, true, ((mkRat (35983751121) 50000000000))⟩,
    ⟨47, true, ((mkRat (92146303593) 125000000000))⟩,
    ⟨49, true, ((mkRat (59240474661) 250000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (2908253659) 31250000000))⟩,
    ⟨147, true, ((mkRat (87251154457) 500000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (414659) 500000))⟩,
    ⟨14, false, ((mkRat (92053883341) 500000000000))⟩,
    ⟨17, false, ((mkRat (414659) 500000))⟩,
    ⟨18, false, ((mkRat (83913297853) 125000000000))⟩,
    ⟨34, false, ((mkRat (98773186159) 100000000000))⟩,
    ⟨38, false, ((mkRat (934129979983) 1000000000000))⟩,
    ⟨39, false, ((mkRat (204912853789) 250000000000))⟩,
    ⟨47, false, ((mkRat (95645875159) 100000000000))⟩,
    ⟨48, false, ((mkRat (70886688873) 100000000000))⟩,
    ⟨134, false, ((mkRat (12662464659) 25000000000))⟩,
    ⟨138, false, ((mkRat (4978104897) 6250000000))⟩,
    ⟨178, false, ((mkRat (27864024) 48828125))⟩,
    ⟨348, false, ((mkRat (310525337639) 500000000000))⟩,
    ⟨478, false, ((mkRat (213241106639) 500000000000))⟩,
    ⟨18, true, ((mkRat (444939) 1000000))⟩,
    ⟨48, true, ((mkRat (422961) 1000000))⟩,
    ⟨49, false, ((mkRat (522867) 1000000))⟩,
    ⟨134, true, ((mkRat (34883) 125000))⟩,
    ⟨368, false, ((mkRat (424497) 1000000))⟩,
    ⟨16, true, ((mkRat (65801) 250000))⟩,
    ⟨36, true, ((mkRat (142697) 500000))⟩,
    ⟨146, true, ((mkRat (15281) 125000))⟩,
    ⟨389, true, ((mkRat (48961) 250000))⟩,
    ⟨178, true, ((mkRat (162849) 500000))⟩,
    ⟨789, true, ((mkRat (101907) 1000000))⟩,
    ⟨46, true, ((mkRat (293221) 1000000))⟩,
    ⟨69, true, ((mkRat (28463) 250000))⟩,
    ⟨467, true, ((mkRat (150031) 1000000))⟩,
    ⟨19, true, ((mkRat (147913) 500000))⟩,
    ⟨169, true, ((mkRat (16451) 125000))⟩,
    ⟨349, true, ((mkRat (86863) 500000))⟩,
    ⟨18, true, ((mkRat (240913) 500000))⟩,
    ⟨49, true, ((mkRat (38163) 125000))⟩,
    ⟨39, true, ((mkRat (602089) 1000000))⟩,
    ⟨134, true, ((mkRat (38531) 125000))⟩,
    ⟨168, true, ((mkRat (39701) 125000))⟩,
    ⟨348, true, ((mkRat (46257) 100000))⟩,
    ⟨478, true, ((mkRat (287907) 1000000))⟩,
    ⟨469, true, ((mkRat (116807) 1000000))⟩,
    ⟨39, false, ((mkRat (3951) 5000))⟩,
    ⟨349, false, ((mkRat (274493) 1000000))⟩,
    ⟨379, true, ((mkRat (129263) 1000000))⟩,
    ⟨369, true, ((mkRat (21377) 200000))⟩,
    ⟨146, true, ((mkRat (31003) 250000))⟩,
    ⟨46, false, ((mkRat (303967) 500000))⟩,
    ⟨368, true, ((mkRat (212361) 1000000))⟩,
    ⟨146, true, ((mkRat (66887) 500000))⟩,
    ⟨368, false, ((mkRat (385889) 1000000))⟩,
    ⟨789, true, ((mkRat (20943) 200000))⟩,
    ⟨169, true, ((mkRat (15199) 100000))⟩,
    ⟨134, true, ((mkRat (159887) 500000))⟩,
    ⟨168, true, ((mkRat (33799) 100000))⟩,
    ⟨468, true, ((mkRat (302807) 1000000))⟩,
    ⟨16, true, ((mkRat (19511) 62500))⟩,
    ⟨347, true, ((mkRat (24921) 125000))⟩,
    ⟨146, true, ((mkRat (154433) 1000000))⟩,
    ⟨789, true, ((mkRat (27537) 250000))⟩,
    ⟨19, true, ((mkRat (81277) 250000))⟩,
    ⟨169, true, ((mkRat (156357) 1000000))⟩,
    ⟨18, true, ((mkRat (127777) 250000))⟩,
    ⟨37, true, ((mkRat (194139) 1000000))⟩,
    ⟨49, true, ((mkRat (83689) 250000))⟩,
    ⟨134, true, ((mkRat (340433) 1000000))⟩,
    ⟨168, true, ((mkRat (342357) 1000000))⟩,
    ⟨469, true, ((mkRat (12011) 100000))⟩,
    ⟨349, false, ((mkRat (135017) 500000))⟩,
    ⟨379, true, ((mkRat (132779) 1000000))⟩,
    ⟨146, true, ((mkRat (78593) 500000))⟩,
    ⟨368, false, ((mkRat (18057) 50000))⟩,
    ⟨169, true, ((mkRat (10247) 62500))⟩,
    ⟨134, true, ((mkRat (171593) 500000))⟩,
    ⟨168, true, ((mkRat (5468) 15625))⟩,
    ⟨468, true, ((mkRat (30611) 100000))⟩,
    ⟨347, true, ((mkRat (101259) 500000))⟩,
    ⟨146, true, ((mkRat (168947) 1000000))⟩,
    ⟨789, true, ((mkRat (56589) 500000))⟩,
    ⟨19, true, ((mkRat (67361) 200000))⟩,
    ⟨78, true, ((mkRat (53751) 125000))⟩,
    ⟨179, true, ((mkRat (46587) 250000))⟩,
    ⟨13, false, ((mkRat (414327) 500000))⟩,
    ⟨18, true, ((mkRat (104561) 200000))⟩,
    ⟨37, true, ((mkRat (197289) 1000000))⟩,
    ⟨134, true, ((mkRat (354947) 1000000))⟩,
    ⟨368, false, ((mkRat (70709) 200000))⟩,
    ⟨178, true, ((mkRat (196263) 500000))⟩,
    ⟨39, false, ((mkRat (197527) 250000))⟩,
    ⟨349, false, ((mkRat (268023) 1000000))⟩,
    ⟨379, true, ((mkRat (26643) 200000))⟩,
    ⟨789, true, ((mkRat (2279) 20000))⟩,
    ⟨169, true, ((mkRat (169323) 1000000))⟩,
    ⟨168, true, ((mkRat (355323) 1000000))⟩,
    ⟨16, true, ((mkRat (66017) 200000))⟩,
    ⟨347, true, ((mkRat (203759) 1000000))⟩,
    ⟨146, true, ((mkRat (173989) 1000000))⟩,
    ⟨789, true, ((mkRat (57089) 500000))⟩,
    ⟨19, true, ((mkRat (170919) 500000))⟩,
    ⟨78, true, ((mkRat (54291) 125000))⟩,
    ⟨179, true, ((mkRat (23641) 125000))⟩,
    ⟨13, false, ((mkRat (816893) 1000000))⟩,
    ⟨18, true, ((mkRat (263919) 500000))⟩,
    ⟨37, true, ((mkRat (19853) 100000))⟩,
    ⟨49, true, ((mkRat (5232) 15625))⟩,
    ⟨134, true, ((mkRat (359989) 1000000))⟩,
    ⟨368, false, ((mkRat (174087) 500000))⟩,
    ⟨178, true, ((mkRat (198153) 500000))⟩,
    ⟨469, true, ((mkRat (3003) 25000))⟩,
    ⟨39, false, ((mkRat (394239) 500000))⟩,
    ⟨349, false, ((mkRat (10693) 40000))⟩,
    ⟨379, true, ((mkRat (133387) 1000000))⟩,
    ⟨789, true, ((mkRat (1798) 15625))⟩,
    ⟨169, true, ((mkRat (34411) 200000))⟩,
    ⟨168, true, ((mkRat (71611) 200000))⟩,
    ⟨178, true, ((mkRat (993) 2500))⟩,
    ⟨468, true, ((mkRat (7653) 25000))⟩,
    ⟨16, true, ((mkRat (166371) 500000))⟩,
    ⟨347, true, ((mkRat (102331) 500000))⟩,
    ⟨146, true, ((mkRat (88703) 500000))⟩,
    ⟨789, true, ((mkRat (28799) 250000))⟩,
    ⟨19, true, ((mkRat (344001) 1000000))⟩,
    ⟨78, true, ((mkRat (217963) 500000))⟩,
    ⟨179, true, ((mkRat (19067) 100000))⟩,
    ⟨13, false, ((mkRat (811851) 1000000))⟩,
    ⟨18, true, ((mkRat (530001) 1000000))⟩,
    ⟨37, true, ((mkRat (199433) 1000000))⟩,
    ⟨49, true, ((mkRat (168239) 500000))⟩,
    ⟨134, true, ((mkRat (181703) 500000))⟩,
    ⟨368, false, ((mkRat (172721) 500000))⟩,
    ⟨178, true, ((mkRat (199433) 500000))⟩,
    ⟨469, true, ((mkRat (120303) 1000000))⟩,
    ⟨39, false, ((mkRat (39389) 50000))⟩,
    ⟨349, false, ((mkRat (266851) 1000000))⟩,
    ⟨379, true, ((mkRat (16689) 125000))⟩,
    ⟨789, true, ((mkRat (1807) 15625))⟩,
    ⟨169, true, ((mkRat (86843) 500000))⟩,
    ⟨168, true, ((mkRat (179843) 500000))⟩,
    ⟨178, true, ((mkRat (199659) 500000))⟩,
    ⟨468, true, ((mkRat (306303) 1000000))⟩,
    ⟨16, true, ((mkRat (334229) 1000000))⟩,
    ⟨347, true, ((mkRat (205193) 1000000))⟩,
    ⟨146, true, ((mkRat (179297) 1000000))⟩,
    ⟨789, true, ((mkRat (115711) 1000000))⟩,
    ⟨19, true, ((mkRat (172559) 500000))⟩,
    ⟨78, true, ((mkRat (437583) 1000000))⟩,
    ⟨179, true, ((mkRat (23953) 125000))⟩,
    ⟨13, false, ((mkRat (404217) 500000))⟩,
    ⟨18, true, ((mkRat (265559) 500000))⟩,
    ⟨37, true, ((mkRat (49991) 250000))⟩,
    ⟨49, true, ((mkRat (42147) 125000))⟩,
    ⟨134, true, ((mkRat (365297) 1000000))⟩,
    ⟨368, false, ((mkRat (343811) 1000000))⟩,
    ⟨178, true, ((mkRat (80067) 200000))⟩,
    ⟨469, true, ((mkRat (120381) 1000000))⟩,
    ⟨39, false, ((mkRat (787307) 1000000))⟩,
    ⟨349, false, ((mkRat (266589) 1000000))⟩,
    ⟨379, true, ((mkRat (66793) 500000))⟩,
    ⟨789, true, ((mkRat (116081) 1000000))⟩,
    ⟨169, true, ((mkRat (87321) 500000))⟩,
    ⟨168, true, ((mkRat (180321) 500000))⟩,
    ⟨178, true, ((mkRat (80141) 200000))⟩,
    ⟨468, true, ((mkRat (306381) 1000000))⟩,
    ⟨16, true, ((mkRat (335083) 1000000))⟩,
    ⟨347, true, ((mkRat (205523) 1000000))⟩,
    ⟨146, true, ((mkRat (45107) 250000))⟩,
    ⟨789, true, ((mkRat (29033) 250000))⟩,
    ⟨19, true, ((mkRat (172857) 500000))⟩,
    ⟨78, true, ((mkRat (438441) 1000000))⟩,
    ⟨179, true, ((mkRat (38447) 200000))⟩,
    ⟨13, false, ((mkRat (806543) 1000000))⟩,
    ⟨18, true, ((mkRat (265857) 500000))⟩,
    ⟨37, true, ((mkRat (100147) 500000))⟩,
    ⟨49, true, ((mkRat (337649) 1000000))⟩,
    ⟨134, true, ((mkRat (91607) 250000))⟩,
    ⟨368, false, ((mkRat (68571) 200000))⟩,
    ⟨178, true, ((mkRat (401367) 1000000))⟩,
    ⟨469, true, ((mkRat (24087) 200000))⟩,
    ⟨39, false, ((mkRat (157409) 200000))⟩,
    ⟨349, false, ((mkRat (266433) 1000000))⟩,
    ⟨379, true, ((mkRat (133631) 1000000))⟩,
    ⟨789, true, ((mkRat (116343) 1000000))⟩,
    ⟨169, true, ((mkRat (43803) 250000))⟩,
    ⟨168, true, ((mkRat (90303) 250000))⟩,
    ⟨178, true, ((mkRat (200789) 500000))⟩,
    ⟨468, true, ((mkRat (61287) 200000))⟩,
    ⟨16, true, ((mkRat (67117) 200000))⟩,
    ⟨347, true, ((mkRat (205719) 1000000))⟩,
    ⟨146, true, ((mkRat (1811) 10000))⟩,
    ⟨789, true, ((mkRat (29093) 250000))⟩,
    ⟨19, true, ((mkRat (6921) 20000))⟩,
    ⟨78, true, ((mkRat (219489) 500000))⟩,
    ⟨179, true, ((mkRat (38519) 200000))⟩,
    ⟨13, false, ((mkRat (201353) 250000))⟩,
    ⟨18, true, ((mkRat (10641) 20000))⟩,
    ⟨37, true, ((mkRat (20049) 100000))⟩,
    ⟨49, true, ((mkRat (337911) 1000000))⟩,
    ⟨134, true, ((mkRat (3671) 10000))⟩,
    ⟨368, false, ((mkRat (68457) 200000))⟩,
    ⟨178, true, ((mkRat (401967) 1000000))⟩,
    ⟨469, true, ((mkRat (7529) 62500))⟩,
    ⟨39, false, ((mkRat (98361) 125000))⟩,
    ⟨349, false, ((mkRat (13317) 50000))⟩,
    ⟨379, true, ((mkRat (66829) 500000))⟩,
    ⟨789, true, ((mkRat (116501) 1000000))⟩,
    ⟨169, true, ((mkRat (175553) 1000000))⟩,
    ⟨168, true, ((mkRat (361553) 1000000))⟩,
    ⟨178, true, ((mkRat (25131) 62500))⟩,
    ⟨468, true, ((mkRat (9577) 31250))⟩,
    ⟨16, true, ((mkRat (167941) 500000))⟩,
    ⟨347, true, ((mkRat (41167) 200000))⟩,
    ⟨146, true, ((mkRat (90751) 500000))⟩,
    ⟨789, true, ((mkRat (58259) 500000))⟩,
    ⟨19, true, ((mkRat (86561) 250000))⟩,
    ⟨78, true, ((mkRat (109823) 250000))⟩,
    ⟨179, true, ((mkRat (192811) 1000000))⟩,
    ⟨13, false, ((mkRat (40237) 50000))⟩,
    ⟨18, true, ((mkRat (133061) 250000))⟩,
    ⟨37, true, ((mkRat (100303) 500000))⟩,
    ⟨49, true, ((mkRat (84517) 250000))⟩,
    ⟨134, true, ((mkRat (183751) 500000))⟩,
    ⟨368, false, ((mkRat (42743) 125000))⟩,
    ⟨178, true, ((mkRat (402329) 1000000))⟩,
    ⟨469, true, ((mkRat (60241) 500000))⟩,
    ⟨39, false, ((mkRat (157359) 200000))⟩,
    ⟨349, false, ((mkRat (66571) 250000))⟩,
    ⟨379, true, ((mkRat (66837) 500000))⟩,
    ⟨789, true, ((mkRat (58297) 500000))⟩,
    ⟨169, true, ((mkRat (43939) 250000))⟩,
    ⟨168, true, ((mkRat (90439) 250000))⟩,
    ⟨178, true, ((mkRat (80481) 200000))⟩,
    ⟨468, true, ((mkRat (153241) 500000))⟩,
    ⟨146, true, ((mkRat (181743) 1000000))⟩,
    ⟨789, true, ((mkRat (23321) 200000))⟩,
    ⟨19, true, ((mkRat (346359) 1000000))⟩,
    ⟨78, true, ((mkRat (439479) 1000000))⟩,
    ⟨179, true, ((mkRat (192941) 1000000))⟩,
    ⟨13, false, ((mkRat (402169) 500000))⟩,
    ⟨18, true, ((mkRat (532359) 1000000))⟩,
    ⟨49, true, ((mkRat (338161) 1000000))⟩,
    ⟨48, true, ((mkRat (524161) 1000000))⟩,
    ⟨134, true, ((mkRat (367743) 1000000))⟩,
    ⟨178, true, ((mkRat (201273) 500000))⟩,
    ⟨478, true, ((mkRat (60521) 200000))⟩,
    ⟨789, true, ((mkRat (2333) 20000))⟩,
    ⟨678, true, ((mkRat (188323) 1000000))⟩,
    ⟨16, true, ((mkRat (42009) 125000))⟩,
    ⟨46, true, ((mkRat (207121) 500000))⟩,
    ⟨139, true, ((mkRat (49221) 125000))⟩]
theorem ppmp_node_rmpppppmmStage1Records_eq : ppmp_node_rmpppppmmStage1Records = ppmp_node_rmpppppmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmpppppmmStage1Area0_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area1_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area2_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area3_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area4_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area5_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area6_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area7_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area8_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area9_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area10_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area11_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area12_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area13_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area14_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area15_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area16_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area17_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area18_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area19_checked :
    ppmp_node_rmpppppmmStage1.area.checkSlice .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records (228,4) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Area_checked :
    ppmp_node_rmpppppmmStage1.area.check .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmpppppmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 4)] ppmp_node_rmpppppmmStage1Records_eq (by decide +kernel) ppmp_node_rmpppppmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppppmmStage1Area0_checked, ppmp_node_rmpppppmmStage1Area1_checked, ppmp_node_rmpppppmmStage1Area2_checked, ppmp_node_rmpppppmmStage1Area3_checked, ppmp_node_rmpppppmmStage1Area4_checked, ppmp_node_rmpppppmmStage1Area5_checked, ppmp_node_rmpppppmmStage1Area6_checked, ppmp_node_rmpppppmmStage1Area7_checked, ppmp_node_rmpppppmmStage1Area8_checked, ppmp_node_rmpppppmmStage1Area9_checked, ppmp_node_rmpppppmmStage1Area10_checked, ppmp_node_rmpppppmmStage1Area11_checked, ppmp_node_rmpppppmmStage1Area12_checked, ppmp_node_rmpppppmmStage1Area13_checked, ppmp_node_rmpppppmmStage1Area14_checked, ppmp_node_rmpppppmmStage1Area15_checked, ppmp_node_rmpppppmmStage1Area16_checked, ppmp_node_rmpppppmmStage1Area17_checked, ppmp_node_rmpppppmmStage1Area18_checked, ppmp_node_rmpppppmmStage1Area19_checked]

theorem ppmp_node_rmpppppmmStage1Factors0_checked :
    (listSlice ppmp_node_rmpppppmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Factors1_checked :
    (listSlice ppmp_node_rmpppppmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Factors2_checked :
    (listSlice ppmp_node_rmpppppmmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Factors3_checked :
    (listSlice ppmp_node_rmpppppmmStage1.coordinate.factors (24,4)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Factors_checked : ppmp_node_rmpppppmmStage1.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppppmmStage1Factors0_checked, ppmp_node_rmpppppmmStage1Factors1_checked, ppmp_node_rmpppppmmStage1Factors2_checked, ppmp_node_rmpppppmmStage1Factors3_checked]

def ppmp_node_rmpppppmmStage1CutData1 : List Cut := (ppmp_node_rmpppppmmStage1.coordinate.updates.drop 0).take 5
def ppmp_node_rmpppppmmStage1CutBox1 : Box := [((mkRat (131533) 200000), (mkRat (402169) 500000)), ((mkRat (423333) 1000000), (mkRat (104889) 125000)), ((mkRat (110831) 1000000), (mkRat (43937) 200000)), ((mkRat (11209) 100000), (mkRat (221999) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (374819) 1000000), (mkRat (155337) 200000)), ((mkRat (31221) 100000), (mkRat (569801) 1000000)), ((mkRat (869647) 1000000), 1), ((mkRat (388449) 1000000), (mkRat (74593) 125000)), ((mkRat (661859) 1000000), (mkRat (202367) 250000)), ((mkRat (897503) 1000000), 1), ((mkRat (107339) 250000), (mkRat (668083) 1000000)), ((mkRat (671993) 1000000), (mkRat (216661) 250000))]
theorem ppmp_node_rmpppppmmStage1Cut1_checked : fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1CutData1 = some ppmp_node_rmpppppmmStage1CutBox1 := by
  decide +kernel

def ppmp_node_rmpppppmmStage1CutData2 : List Cut := (ppmp_node_rmpppppmmStage1.coordinate.updates.drop 5).take 5
def ppmp_node_rmpppppmmStage1CutBox2 : Box := [((mkRat (131533) 200000), (mkRat (402169) 500000)), ((mkRat (423333) 1000000), (mkRat (41917) 50000)), ((mkRat (110831) 1000000), (mkRat (43937) 200000)), ((mkRat (115623) 1000000), (mkRat (221999) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (374819) 1000000), (mkRat (155337) 200000)), ((mkRat (31221) 100000), (mkRat (569801) 1000000)), ((mkRat (181871) 200000), 1), ((mkRat (389831) 1000000), (mkRat (74593) 125000)), ((mkRat (661859) 1000000), (mkRat (25269) 31250)), ((mkRat (897503) 1000000), 1), ((mkRat (107339) 250000), (mkRat (668083) 1000000)), ((mkRat (671993) 1000000), (mkRat (216661) 250000))]
theorem ppmp_node_rmpppppmmStage1Cut2_checked : fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1CutBox1 ppmp_node_rmpppppmmStage1CutData2 = some ppmp_node_rmpppppmmStage1CutBox2 := by
  decide +kernel

def ppmp_node_rmpppppmmStage1CutData3 : List Cut := (ppmp_node_rmpppppmmStage1.coordinate.updates.drop 10).take 5
def ppmp_node_rmpppppmmStage1CutBox3 : Box := [((mkRat (131533) 200000), (mkRat (195261) 250000)), ((mkRat (423333) 1000000), (mkRat (41917) 50000)), ((mkRat (110831) 1000000), (mkRat (43937) 200000)), ((mkRat (115623) 1000000), (mkRat (221999) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (374819) 1000000), (mkRat (190797) 250000)), ((mkRat (31221) 100000), (mkRat (557737) 1000000)), ((mkRat (181871) 200000), 1), ((mkRat (389831) 1000000), (mkRat (140833) 250000)), ((mkRat (661859) 1000000), (mkRat (25269) 31250)), ((mkRat (90949) 100000), 1), ((mkRat (107339) 250000), (mkRat (668083) 1000000)), ((mkRat (671993) 1000000), (mkRat (216661) 250000))]
theorem ppmp_node_rmpppppmmStage1Cut3_checked : fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1CutBox2 ppmp_node_rmpppppmmStage1CutData3 = some ppmp_node_rmpppppmmStage1CutBox3 := by
  decide +kernel

def ppmp_node_rmpppppmmStage1CutData4 : List Cut := (ppmp_node_rmpppppmmStage1.coordinate.updates.drop 15).take 5
def ppmp_node_rmpppppmmStage1CutBox4 : Box := [((mkRat (131533) 200000), (mkRat (195261) 250000)), ((mkRat (423333) 1000000), (mkRat (41917) 50000)), ((mkRat (110831) 1000000), (mkRat (43937) 200000)), ((mkRat (115623) 1000000), (mkRat (221999) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (86057) 200000), (mkRat (190797) 250000)), ((mkRat (31221) 100000), (mkRat (557737) 1000000)), ((mkRat (181871) 200000), 1), ((mkRat (389831) 1000000), (mkRat (140833) 250000)), ((mkRat (661859) 1000000), (mkRat (25269) 31250)), ((mkRat (90949) 100000), 1), ((mkRat (444481) 1000000), (mkRat (163637) 250000)), ((mkRat (692473) 1000000), (mkRat (432899) 500000))]
theorem ppmp_node_rmpppppmmStage1Cut4_checked : fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1CutBox3 ppmp_node_rmpppppmmStage1CutData4 = some ppmp_node_rmpppppmmStage1CutBox4 := by
  decide +kernel

def ppmp_node_rmpppppmmStage1CutData5 : List Cut := (ppmp_node_rmpppppmmStage1.coordinate.updates.drop 20).take 5
def ppmp_node_rmpppppmmStage1CutBox5 : Box := [((mkRat (131533) 200000), (mkRat (195261) 250000)), ((mkRat (423333) 1000000), (mkRat (41917) 50000)), ((mkRat (110831) 1000000), (mkRat (43937) 200000)), ((mkRat (115623) 1000000), (mkRat (221999) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (226391) 500000), (mkRat (91469) 125000)), ((mkRat (333327) 1000000), (mkRat (557737) 1000000)), ((mkRat (181871) 200000), 1), ((mkRat (389831) 1000000), (mkRat (140833) 250000)), ((mkRat (661859) 1000000), (mkRat (25269) 31250)), ((mkRat (90949) 100000), 1), ((mkRat (444481) 1000000), (mkRat (163637) 250000)), ((mkRat (693503) 1000000), (mkRat (857069) 1000000))]
theorem ppmp_node_rmpppppmmStage1Cut5_checked : fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1CutBox4 ppmp_node_rmpppppmmStage1CutData5 = some ppmp_node_rmpppppmmStage1CutBox5 := by
  decide +kernel

def ppmp_node_rmpppppmmStage1CutData6 : List Cut := (ppmp_node_rmpppppmmStage1.coordinate.updates.drop 25).take 5
def ppmp_node_rmpppppmmStage1CutBox6 : Box := [((mkRat (131533) 200000), (mkRat (195261) 250000)), ((mkRat (423333) 1000000), (mkRat (41917) 50000)), ((mkRat (110831) 1000000), (mkRat (27071) 125000)), ((mkRat (115623) 1000000), (mkRat (22079) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (226391) 500000), (mkRat (356639) 500000)), ((mkRat (333327) 1000000), (mkRat (16619) 31250)), ((mkRat (181871) 200000), 1), ((mkRat (389831) 1000000), (mkRat (140833) 250000)), ((mkRat (661859) 1000000), (mkRat (25269) 31250)), ((mkRat (90949) 100000), 1), ((mkRat (444481) 1000000), (mkRat (20271) 31250)), ((mkRat (693503) 1000000), (mkRat (857069) 1000000))]
theorem ppmp_node_rmpppppmmStage1Cut6_checked : fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1CutBox5 ppmp_node_rmpppppmmStage1CutData6 = some ppmp_node_rmpppppmmStage1CutBox6 := by
  decide +kernel

def ppmp_node_rmpppppmmStage1CutData7 : List Cut := (ppmp_node_rmpppppmmStage1.coordinate.updates.drop 30).take 5
def ppmp_node_rmpppppmmStage1CutBox7 : Box := [((mkRat (164591) 250000), (mkRat (195261) 250000)), ((mkRat (214713) 500000), (mkRat (41917) 50000)), ((mkRat (110933) 1000000), (mkRat (27071) 125000)), ((mkRat (119071) 1000000), (mkRat (22079) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (226391) 500000), (mkRat (356639) 500000)), ((mkRat (333327) 1000000), (mkRat (16619) 31250)), ((mkRat (181871) 200000), 1), ((mkRat (389831) 1000000), (mkRat (140833) 250000)), ((mkRat (681599) 1000000), (mkRat (25269) 31250)), ((mkRat (90949) 100000), 1), ((mkRat (444481) 1000000), (mkRat (20271) 31250)), ((mkRat (693503) 1000000), (mkRat (857069) 1000000))]
theorem ppmp_node_rmpppppmmStage1Cut7_checked : fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1CutBox6 ppmp_node_rmpppppmmStage1CutData7 = some ppmp_node_rmpppppmmStage1CutBox7 := by
  decide +kernel

def ppmp_node_rmpppppmmStage1CutData8 : List Cut := (ppmp_node_rmpppppmmStage1.coordinate.updates.drop 35).take 5
def ppmp_node_rmpppppmmStage1CutBox8 : Box := [((mkRat (164591) 250000), (mkRat (195261) 250000)), ((mkRat (214713) 500000), (mkRat (816657) 1000000)), ((mkRat (110933) 1000000), (mkRat (214821) 1000000)), ((mkRat (119071) 1000000), (mkRat (22079) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (226391) 500000), (mkRat (356639) 500000)), ((mkRat (333327) 1000000), (mkRat (16619) 31250)), ((mkRat (936079) 1000000), 1), ((mkRat (403017) 1000000), (mkRat (140833) 250000)), ((mkRat (681599) 1000000), (mkRat (79443) 100000)), ((mkRat (90949) 100000), 1), ((mkRat (444481) 1000000), (mkRat (20271) 31250)), ((mkRat (693503) 1000000), (mkRat (857069) 1000000))]
theorem ppmp_node_rmpppppmmStage1Cut8_checked : fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1CutBox7 ppmp_node_rmpppppmmStage1CutData8 = some ppmp_node_rmpppppmmStage1CutBox8 := by
  decide +kernel

def ppmp_node_rmpppppmmStage1CutData9 : List Cut := (ppmp_node_rmpppppmmStage1.coordinate.updates.drop 40).take 5
def ppmp_node_rmpppppmmStage1CutBox9 : Box := [((mkRat (164591) 250000), (mkRat (31199) 40000)), ((mkRat (214713) 500000), (mkRat (816657) 1000000)), ((mkRat (110933) 1000000), (mkRat (214821) 1000000)), ((mkRat (119071) 1000000), (mkRat (22079) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (226391) 500000), (mkRat (356639) 500000)), ((mkRat (333327) 1000000), (mkRat (16619) 31250)), ((mkRat (936079) 1000000), 1), ((mkRat (403017) 1000000), (mkRat (110387) 200000)), ((mkRat (681599) 1000000), (mkRat (79443) 100000)), ((mkRat (229367) 250000), 1), ((mkRat (7351) 15625), (mkRat (20271) 31250)), ((mkRat (693503) 1000000), (mkRat (857069) 1000000))]
theorem ppmp_node_rmpppppmmStage1Cut9_checked : fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1CutBox8 ppmp_node_rmpppppmmStage1CutData9 = some ppmp_node_rmpppppmmStage1CutBox9 := by
  decide +kernel

def ppmp_node_rmpppppmmStage1CutData10 : List Cut := (ppmp_node_rmpppppmmStage1.coordinate.updates.drop 45).take 5
def ppmp_node_rmpppppmmStage1CutBox10 : Box := [((mkRat (164591) 250000), (mkRat (31199) 40000)), ((mkRat (214713) 500000), (mkRat (816657) 1000000)), ((mkRat (110933) 1000000), (mkRat (214821) 1000000)), ((mkRat (119071) 1000000), (mkRat (22079) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (457213) 1000000), (mkRat (356639) 500000)), ((mkRat (360893) 1000000), (mkRat (16619) 31250)), ((mkRat (936079) 1000000), 1), ((mkRat (403017) 1000000), (mkRat (110387) 200000)), ((mkRat (681599) 1000000), (mkRat (79443) 100000)), ((mkRat (229367) 250000), 1), ((mkRat (7351) 15625), (mkRat (637307) 1000000)), ((mkRat (726853) 1000000), (mkRat (849259) 1000000))]
theorem ppmp_node_rmpppppmmStage1Cut10_checked : fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1CutBox9 ppmp_node_rmpppppmmStage1CutData10 = some ppmp_node_rmpppppmmStage1CutBox10 := by
  decide +kernel

def ppmp_node_rmpppppmmStage1CutData11 : List Cut := (ppmp_node_rmpppppmmStage1.coordinate.updates.drop 50).take 5
def ppmp_node_rmpppppmmStage1CutBox11 : Box := [((mkRat (164591) 250000), (mkRat (31199) 40000)), ((mkRat (214713) 500000), (mkRat (816657) 1000000)), ((mkRat (110933) 1000000), (mkRat (213501) 1000000)), ((mkRat (119071) 1000000), (mkRat (2207) 10000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (457213) 1000000), (mkRat (703347) 1000000)), ((mkRat (360893) 1000000), (mkRat (522159) 1000000)), ((mkRat (936079) 1000000), 1), ((mkRat (403017) 1000000), (mkRat (110387) 200000)), ((mkRat (681599) 1000000), (mkRat (79443) 100000)), ((mkRat (229367) 250000), 1), ((mkRat (7351) 15625), (mkRat (78429) 125000)), ((mkRat (726853) 1000000), (mkRat (849259) 1000000))]
theorem ppmp_node_rmpppppmmStage1Cut11_checked : fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1CutBox10 ppmp_node_rmpppppmmStage1CutData11 = some ppmp_node_rmpppppmmStage1CutBox11 := by
  decide +kernel

def ppmp_node_rmpppppmmStage1CutData12 : List Cut := (ppmp_node_rmpppppmmStage1.coordinate.updates.drop 55).take 5
def ppmp_node_rmpppppmmStage1CutBox12 : Box := [((mkRat (335057) 500000), (mkRat (31199) 40000)), ((mkRat (87119) 200000), (mkRat (816657) 1000000)), ((mkRat (56939) 500000), (mkRat (213501) 1000000)), ((mkRat (59617) 500000), (mkRat (2207) 10000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (457213) 1000000), (mkRat (703347) 1000000)), ((mkRat (360893) 1000000), (mkRat (522159) 1000000)), ((mkRat (936079) 1000000), 1), ((mkRat (403017) 1000000), (mkRat (110387) 200000)), ((mkRat (682533) 1000000), (mkRat (79443) 100000)), ((mkRat (229367) 250000), 1), ((mkRat (7351) 15625), (mkRat (78429) 125000)), ((mkRat (726853) 1000000), (mkRat (849259) 1000000))]
theorem ppmp_node_rmpppppmmStage1Cut12_checked : fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1CutBox11 ppmp_node_rmpppppmmStage1CutData12 = some ppmp_node_rmpppppmmStage1CutBox12 := by
  decide +kernel

def ppmp_node_rmpppppmmStage1CutData13 : List Cut := (ppmp_node_rmpppppmmStage1.coordinate.updates.drop 60).take 5
def ppmp_node_rmpppppmmStage1CutBox13 : Box := [((mkRat (335057) 500000), (mkRat (31199) 40000)), ((mkRat (87119) 200000), (mkRat (201079) 250000)), ((mkRat (56939) 500000), (mkRat (25983) 125000)), ((mkRat (59617) 500000), (mkRat (2207) 10000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (457213) 1000000), (mkRat (703347) 1000000)), ((mkRat (360893) 1000000), (mkRat (522159) 1000000)), ((mkRat (942671) 1000000), 1), ((mkRat (406821) 1000000), (mkRat (110387) 200000)), ((mkRat (682533) 1000000), (mkRat (787699) 1000000)), ((mkRat (229367) 250000), 1), ((mkRat (7351) 15625), (mkRat (78429) 125000)), ((mkRat (726853) 1000000), (mkRat (849259) 1000000))]
theorem ppmp_node_rmpppppmmStage1Cut13_checked : fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1CutBox12 ppmp_node_rmpppppmmStage1CutData13 = some ppmp_node_rmpppppmmStage1CutBox13 := by
  decide +kernel

def ppmp_node_rmpppppmmStage1CutData14 : List Cut := (ppmp_node_rmpppppmmStage1.coordinate.updates.drop 65).take 5
def ppmp_node_rmpppppmmStage1CutBox14 : Box := [((mkRat (335057) 500000), (mkRat (97383) 125000)), ((mkRat (87119) 200000), (mkRat (201079) 250000)), ((mkRat (56939) 500000), (mkRat (25983) 125000)), ((mkRat (59617) 500000), (mkRat (2207) 10000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (457213) 1000000), (mkRat (703347) 1000000)), ((mkRat (360893) 1000000), (mkRat (522159) 1000000)), ((mkRat (942671) 1000000), 1), ((mkRat (406821) 1000000), (mkRat (273657) 500000)), ((mkRat (682533) 1000000), (mkRat (787699) 1000000)), ((mkRat (925967) 1000000), 1), ((mkRat (485271) 1000000), (mkRat (78429) 125000)), ((mkRat (14937) 20000), (mkRat (849259) 1000000))]
theorem ppmp_node_rmpppppmmStage1Cut14_checked : fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1CutBox13 ppmp_node_rmpppppmmStage1CutData14 = some ppmp_node_rmpppppmmStage1CutBox14 := by
  decide +kernel

def ppmp_node_rmpppppmmStage1CutData15 : List Cut := (ppmp_node_rmpppppmmStage1.coordinate.updates.drop 70).take 5
def ppmp_node_rmpppppmmStage1CutBox15 : Box := [((mkRat (335057) 500000), (mkRat (97383) 125000)), ((mkRat (87119) 200000), (mkRat (201079) 250000)), ((mkRat (56939) 500000), (mkRat (25983) 125000)), ((mkRat (59617) 500000), (mkRat (2207) 10000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (458583) 1000000), (mkRat (703347) 1000000)), ((mkRat (371887) 1000000), (mkRat (522159) 1000000)), ((mkRat (942671) 1000000), 1), ((mkRat (406821) 1000000), (mkRat (273657) 500000)), ((mkRat (682533) 1000000), (mkRat (787699) 1000000)), ((mkRat (925967) 1000000), 1), ((mkRat (485271) 1000000), (mkRat (62201) 100000)), ((mkRat (14937) 20000), (mkRat (105519) 125000))]
theorem ppmp_node_rmpppppmmStage1Cut15_checked : fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1CutBox14 ppmp_node_rmpppppmmStage1CutData15 = some ppmp_node_rmpppppmmStage1CutBox15 := by
  decide +kernel

def ppmp_node_rmpppppmmStage1CutData16 : List Cut := (ppmp_node_rmpppppmmStage1.coordinate.updates.drop 75).take 4
def ppmp_node_rmpppppmmStage1CutBox16 : Box := [((mkRat (335057) 500000), (mkRat (97383) 125000)), ((mkRat (87119) 200000), (mkRat (201079) 250000)), ((mkRat (56939) 500000), (mkRat (25983) 125000)), ((mkRat (59617) 500000), (mkRat (21811) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (458583) 1000000), (mkRat (698533) 1000000)), ((mkRat (371887) 1000000), (mkRat (103417) 200000)), ((mkRat (942671) 1000000), 1), ((mkRat (406821) 1000000), (mkRat (273657) 500000)), ((mkRat (682533) 1000000), (mkRat (787699) 1000000)), ((mkRat (925967) 1000000), 1), ((mkRat (485271) 1000000), (mkRat (617513) 1000000)), ((mkRat (14937) 20000), (mkRat (105519) 125000))]
theorem ppmp_node_rmpppppmmStage1Cut16_checked : fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1CutBox15 ppmp_node_rmpppppmmStage1CutData16 = some ppmp_node_rmpppppmmStage1CutBox16 := by
  decide +kernel

theorem ppmp_node_rmpppppmmStage1Cuts_checked :
    fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1.coordinate.updates = some ppmp_node_rmpppppmmStage1.coordinate.final := by
  let chunks := ppmp_node_rmpppppmmStage1CutData1 ++ (ppmp_node_rmpppppmmStage1CutData2 ++ (ppmp_node_rmpppppmmStage1CutData3 ++ (ppmp_node_rmpppppmmStage1CutData4 ++ (ppmp_node_rmpppppmmStage1CutData5 ++ (ppmp_node_rmpppppmmStage1CutData6 ++ (ppmp_node_rmpppppmmStage1CutData7 ++ (ppmp_node_rmpppppmmStage1CutData8 ++ (ppmp_node_rmpppppmmStage1CutData9 ++ (ppmp_node_rmpppppmmStage1CutData10 ++ (ppmp_node_rmpppppmmStage1CutData11 ++ (ppmp_node_rmpppppmmStage1CutData12 ++ (ppmp_node_rmpppppmmStage1CutData13 ++ (ppmp_node_rmpppppmmStage1CutData14 ++ (ppmp_node_rmpppppmmStage1CutData15 ++ (ppmp_node_rmpppppmmStage1CutData16)))))))))))))))
  have hUpdates : chunks = ppmp_node_rmpppppmmStage1.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmpppppmmStage1CutBox16 = ppmp_node_rmpppppmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1Input updates = some ppmp_node_rmpppppmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmpppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppppmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmpppppmmStage1Cut1_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage1Cut2_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage1Cut3_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage1Cut4_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage1Cut5_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage1Cut6_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage1Cut7_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage1Cut8_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage1Cut9_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage1Cut10_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage1Cut11_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage1Cut12_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage1Cut13_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage1Cut14_checked (fastRefineBox_compose ppmp_node_rmpppppmmStage1Cut15_checked (ppmp_node_rmpppppmmStage1Cut16_checked)))))))))))))))))

theorem ppmp_node_rmpppppmmStage1Coordinate_checked :
    ppmp_node_rmpppppmmStage1.coordinate.check .ppmp ppmp_node_rmpppppmmStage1Input ppmp_node_rmpppppmmStage1Facts3 ppmp_node_rmpppppmmStage1Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmpppppmmStage1Factors_checked ppmp_node_rmpppppmmStage1Cuts_checked

theorem ppmp_node_rmpppppmmStage1_checked : ppmp_node_rmpppppmmStage1.check .ppmp ppmp_node_rmpppppmmStage1Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmpppppmmStage1Signs_checked ppmp_node_rmpppppmmStage1Area_checked (ppmp_node_rmpppppmmStage1Records_eq ▸ ppmp_node_rmpppppmmStage1Coordinate_checked)

def ppmp_node_rmpppppmmEndInput : Box := [((mkRat (335057) 500000), (mkRat (97383) 125000)), ((mkRat (87119) 200000), (mkRat (201079) 250000)), ((mkRat (56939) 500000), (mkRat (25983) 125000)), ((mkRat (59617) 500000), (mkRat (21811) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (458583) 1000000), (mkRat (698533) 1000000)), ((mkRat (371887) 1000000), (mkRat (103417) 200000)), ((mkRat (942671) 1000000), 1), ((mkRat (406821) 1000000), (mkRat (273657) 500000)), ((mkRat (682533) 1000000), (mkRat (787699) 1000000)), ((mkRat (925967) 1000000), 1), ((mkRat (485271) 1000000), (mkRat (617513) 1000000)), ((mkRat (14937) 20000), (mkRat (105519) 125000))]

def ppmp_node_rmpppppmmEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmpppppmmEndSignData1 : List SignStep := (ppmp_node_rmpppppmmEnd.signs.drop 0).take 8
def ppmp_node_rmpppppmmEndFacts1 : List SFact := ppmp_node_rmpppppmmEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppppmmEndFacts0
theorem ppmp_node_rmpppppmmEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmpppppmmEndInput ppmp_node_rmpppppmmEndFacts0 ppmp_node_rmpppppmmEndSignData1 = some ppmp_node_rmpppppmmEndFacts1 := by
  decide +kernel

def ppmp_node_rmpppppmmEndSignData2 : List SignStep := (ppmp_node_rmpppppmmEnd.signs.drop 8).take 8
def ppmp_node_rmpppppmmEndFacts2 : List SFact := ppmp_node_rmpppppmmEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppppmmEndFacts1
theorem ppmp_node_rmpppppmmEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmpppppmmEndInput ppmp_node_rmpppppmmEndFacts1 ppmp_node_rmpppppmmEndSignData2 = some ppmp_node_rmpppppmmEndFacts2 := by
  decide +kernel

def ppmp_node_rmpppppmmEndSignData3 : List SignStep := (ppmp_node_rmpppppmmEnd.signs.drop 16).take 6
def ppmp_node_rmpppppmmEndFacts3 : List SFact := ppmp_node_rmpppppmmEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppppmmEndFacts2
theorem ppmp_node_rmpppppmmEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmpppppmmEndInput ppmp_node_rmpppppmmEndFacts2 ppmp_node_rmpppppmmEndSignData3 = some ppmp_node_rmpppppmmEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmpppppmmEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmpppppmmEndInput ppmp_node_rmpppppmmEndFacts0 ppmp_node_rmpppppmmEnd.signs = some ppmp_node_rmpppppmmEndFacts3 := by
  let chunks := ppmp_node_rmpppppmmEndSignData1 ++ (ppmp_node_rmpppppmmEndSignData2 ++ (ppmp_node_rmpppppmmEndSignData3))
  have hSteps : chunks = ppmp_node_rmpppppmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmpppppmmEndInput ppmp_node_rmpppppmmEndFacts0 steps = some ppmp_node_rmpppppmmEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmpppppmmEndSigns1_checked (replaySigns_compose ppmp_node_rmpppppmmEndSigns2_checked (ppmp_node_rmpppppmmEndSigns3_checked)))

theorem ppmp_node_rmpppppmmEndSeeds0_checked :
    (listSlice ppmp_node_rmpppppmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmEndInput ppmp_node_rmpppppmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmEndSeeds1_checked :
    (listSlice ppmp_node_rmpppppmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmEndInput ppmp_node_rmpppppmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmEndSeeds2_checked :
    (listSlice ppmp_node_rmpppppmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmEndInput ppmp_node_rmpppppmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmEndSeeds3_checked :
    (listSlice ppmp_node_rmpppppmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmEndInput ppmp_node_rmpppppmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmEndSeeds4_checked :
    (listSlice ppmp_node_rmpppppmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmEndInput ppmp_node_rmpppppmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmEndSeeds_checked : ppmp_node_rmpppppmmEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppppmmEndInput ppmp_node_rmpppppmmEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppppmmEndSeeds0_checked, ppmp_node_rmpppppmmEndSeeds1_checked, ppmp_node_rmpppppmmEndSeeds2_checked, ppmp_node_rmpppppmmEndSeeds3_checked, ppmp_node_rmpppppmmEndSeeds4_checked]

def ppmp_node_rmpppppmmEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (29189830783) 100000000000))⟩,
    ⟨13, true, ((mkRat (335057) 500000))⟩,
    ⟨19, true, ((mkRat (162593445447) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (87119) 200000))⟩,
    ⟨28, true, ((mkRat (80669319073) 200000000000))⟩,
    ⟨34, true, ((mkRat (11933284787) 12500000000))⟩,
    ⟨38, true, ((mkRat (95279091883) 125000000000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (58975609889) 250000000000))⟩,
    ⟨148, true, ((mkRat (12825969991) 125000000000))⟩,
    ⟨149, true, ((mkRat (11627186247) 125000000000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (104628269247) 1000000000000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (210512205601) 500000000000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (97383) 125000))⟩,
    ⟨18, false, ((mkRat (76708491717) 125000000000))⟩,
    ⟨34, false, ((mkRat (246605467637) 250000000000))⟩,
    ⟨36, false, ((mkRat (232431242563) 500000000000))⟩,
    ⟨38, false, ((mkRat (461137253513) 500000000000))⟩,
    ⟨134, false, ((mkRat (11280165849) 25000000000))⟩,
    ⟨168, false, ((mkRat (475064002611) 1000000000000))⟩,
    ⟨178, false, ((mkRat (537281632807) 1000000000000))⟩,
    ⟨234, false, ((mkRat (78770632863) 125000000000))⟩,
    ⟨238, false, ((mkRat (134071048609) 250000000000))⟩,
    ⟨348, false, ((mkRat (59234154273) 100000000000))⟩,
    ⟨18, true, ((mkRat (255593) 500000))⟩,
    ⟨19, false, ((mkRat (106917) 250000))⟩,
    ⟨139, true, ((mkRat (72657) 250000))⟩,
    ⟨168, true, ((mkRat (72657) 250000))⟩,
    ⟨368, false, ((mkRat (70057) 200000))⟩,
    ⟨134, true, ((mkRat (325051) 1000000))⟩,
    ⟨36, true, ((mkRat (334889) 1000000))⟩,
    ⟨348, true, ((mkRat (79069) 250000))⟩,
    ⟨368, true, ((mkRat (26029) 125000))⟩,
    ⟨146, true, ((mkRat (30247) 200000))⟩,
    ⟨347, true, ((mkRat (11607) 62500))⟩,
    ⟨389, true, ((mkRat (13793) 62500))⟩,
    ⟨68, true, ((mkRat (288797) 1000000))⟩,
    ⟨789, true, ((mkRat (29637) 250000))⟩,
    ⟨26, true, ((mkRat (90559) 500000))⟩,
    ⟨169, true, ((mkRat (15193) 100000))⟩,
    ⟨379, true, ((mkRat (12019) 125000))⟩,
    ⟨349, true, ((mkRat (34127) 200000))⟩,
    ⟨46, true, ((mkRat (498413) 1000000))⟩,
    ⟨348, true, ((mkRat (241121) 500000))⟩,
    ⟨68, true, ((mkRat (169509) 500000))⟩,
    ⟨349, true, ((mkRat (4613) 25000))⟩,
    ⟨38, true, ((mkRat (882139) 1000000))⟩,
    ⟨368, false, ((mkRat (15523) 62500))⟩,
    ⟨348, true, ((mkRat (15569) 31250))⟩,
    ⟨368, true, ((mkRat (252309) 1000000))⟩]
theorem ppmp_node_rmpppppmmEndRecords_eq : ppmp_node_rmpppppmmEndRecords = ppmp_node_rmpppppmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmpppppmmEndArea0_checked :
    ppmp_node_rmpppppmmEnd.area.checkSlice .ppmp ppmp_node_rmpppppmmEndInput ppmp_node_rmpppppmmEndFacts3 ppmp_node_rmpppppmmEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmEndArea1_checked :
    ppmp_node_rmpppppmmEnd.area.checkSlice .ppmp ppmp_node_rmpppppmmEndInput ppmp_node_rmpppppmmEndFacts3 ppmp_node_rmpppppmmEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmEndArea2_checked :
    ppmp_node_rmpppppmmEnd.area.checkSlice .ppmp ppmp_node_rmpppppmmEndInput ppmp_node_rmpppppmmEndFacts3 ppmp_node_rmpppppmmEndRecords (24,2) = true := by
  decide +kernel

theorem ppmp_node_rmpppppmmEndArea_checked :
    ppmp_node_rmpppppmmEnd.area.check .ppmp ppmp_node_rmpppppmmEndInput ppmp_node_rmpppppmmEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmpppppmmEndRecords [(0, 12), (12, 12), (24, 2)] ppmp_node_rmpppppmmEndRecords_eq (by decide +kernel) ppmp_node_rmpppppmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppppmmEndArea0_checked, ppmp_node_rmpppppmmEndArea1_checked, ppmp_node_rmpppppmmEndArea2_checked]

theorem ppmp_node_rmpppppmmEnd_checked : ppmp_node_rmpppppmmEnd.check .ppmp ppmp_node_rmpppppmmEndInput (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmpppppmmEndSigns_checked ppmp_node_rmpppppmmEndArea_checked
  rw [← ppmp_node_rmpppppmmEndRecords_eq]
  decide +kernel

def ppmp_node_rmpppppmm : Branch :=
  .refine ppmp_node_rmpppppmmStage0 (.refine ppmp_node_rmpppppmmStage1 (.area ppmp_node_rmpppppmmEnd))

theorem ppmp_node_rmpppppmm_checked : ppmp_node_rmpppppmm.check .ppmp [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmpppppmmStage0.check .ppmp ppmp_node_rmpppppmmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) && (ppmp_node_rmpppppmmStage1.check .ppmp ppmp_node_rmpppppmmStage1Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) && (ppmp_node_rmpppppmmEnd.check .ppmp ppmp_node_rmpppppmmEndInput (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))))) = true
  rw [ppmp_node_rmpppppmmStage0_checked, ppmp_node_rmpppppmmStage1_checked, ppmp_node_rmpppppmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
