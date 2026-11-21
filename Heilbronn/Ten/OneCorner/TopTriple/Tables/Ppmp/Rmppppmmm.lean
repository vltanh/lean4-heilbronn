module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppppmmm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppppmmmStage0 : Stage :=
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
    .support ⟨(2, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .capacity ⟨(1, 7, 8), [6], 9, ((1, 8, 9), true)⟩ true ((mkRat (135716192791) 200000000000)),
    .plucker ⟨1, 0, 6, 8, 9⟩ ((1, 6, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (17299028007) 100000000000))),
    (.floor (0, 1, 3) false, ((mkRat (83313) 200000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (2149225461) 6250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (207639) 500000))),
    (.floor (0, 2, 7) true, ((mkRat (1554593193) 12500000000))),
    (.floor (0, 3, 4) true, ((mkRat (95006783799) 100000000000))),
    (.floor (0, 3, 8) true, ((mkRat (518479897677) 1000000000000))),
    (.floor (0, 4, 9) false, ((mkRat (2397905281) 12500000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (3038575849) 20000000000))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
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
    (.cap (0, 2, 8) true .box, ((mkRat (429221) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (49419208243) 50000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47219253577) 50000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (82641281069) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (12098449729) 12500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (368745498709) 500000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (18818018207) 25000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (2608733631) 4000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (33357854213) 40000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (12190922517) 20000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (443663958713) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (163421548703) 250000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (705357) 1000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (62897389047) 100000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (12352917141) 25000000000)))], #[⟨.relation (.fan (1, 4, 8) 9), [47, 34, 18], ⟨areaIndex (1, 4, 9), false, ((mkRat (4026) 15625))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [51, 33, 34], ⟨areaIndex (7, 8, 9), false, ((mkRat (308117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [12, 2, 14, 1, 44], ⟨areaIndex (0, 1, 8), true, ((mkRat (54497) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 7, 25, 4, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (148397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [26, 55, 28, 7, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (687) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [22, 2, 14, 5, 42], ⟨areaIndex (1, 2, 4), true, ((mkRat (244619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [26, 2, 14, 7, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (197301) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [26, 2, 14, 7, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (446217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [21, 59, 30, 5, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (223093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [56, 59, 32, 7, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (337211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [56, 9, 33, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (118521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 6, 8⟩), [21, 14, 30, 57, 49], ⟨areaIndex (1, 4, 6), true, ((mkRat (133543) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 6, 7, 8⟩), [56, 30, 24, 32, 50], ⟨areaIndex (4, 6, 7), true, ((mkRat (511) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 9⟩), [29, 3, 17, 55, 43], ⟨areaIndex (1, 3, 7), true, ((mkRat (9749) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [28, 59, 32, 8, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (73991) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [62, 18, 34, 13, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (143479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [33, 18, 34, 17, 53], ⟨areaIndex (1, 4, 9), true, ((mkRat (56141) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [33, 18, 34, 17, 52], ⟨areaIndex (7, 8, 9), true, ((mkRat (134267) 1000000))⟩⟩,
    ⟨.relation (.six 0 1 2 4 6 8), [21, 54, 30, 0, 23, 2, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (27357) 250000))⟩⟩,
    ⟨.relation (.six 0 2 1 4 6 7), [63, 6, 64, 0, 15, 5, 46], ⟨areaIndex (0, 2, 6), true, ((mkRat (119611) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 6 7), [63, 55, 64, 1, 15, 7, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (247309) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [27, 2, 15, 7, 65, 60, 41], ⟨areaIndex (1, 3, 6), true, ((mkRat (15337) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [30, 1, 10, 58, 59, 73, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (249019) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 15, 56, 70, 55, 63, 41], ⟨areaIndex (1, 3, 6), true, ((mkRat (63649) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 4 7 8), [32, 75, 16, 24, 14, 27, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (71701) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [1, 64, 7, 15, 2, 27, 44], ⟨areaIndex (0, 6, 7), true, ((mkRat (3344) 15625))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 30, 58, 10, 2, 76, 38], ⟨areaIndex (1, 6, 8), true, ((mkRat (168209) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 6), [24, 66, 74, 28, 72, 32, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (121089) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 34, 7, 18, 2, 67, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (107669) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 69, 56, 80, 55, 34, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (1413) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [61, 7, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (549787) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [62, 7, 40], ⟨areaIndex (0, 4, 9), true, ((mkRat (3784) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 83, 80], ⟨areaIndex (0, 4, 8), true, ((mkRat (275257) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [77, 10, 79], ⟨areaIndex (0, 7, 8), true, ((mkRat (85621) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [64, 63, 15], ⟨areaIndex (1, 4, 7), true, ((mkRat (328743) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [34, 68, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (149141) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [62, 81, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (194073) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [33, 34, 69], ⟨areaIndex (4, 7, 8), true, ((mkRat (320267) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 6, 3, 7, 8) true)) ⟨areaIndex (4, 6, 8), areaIndex (4, 7, 8), areaIndex (4, 6, 7), (mkRat (1023) 1000)⟩, [30, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (1803) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [37, 23, 10, 71, 55, 20, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (99001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [38, 24, 74, 72, 82, 88], ⟨areaIndex (3, 6, 8), true, ((mkRat (148851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 74, 72, 85, 28, 89], ⟨areaIndex (6, 7, 8), true, ((mkRat (45349) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [39, 92, 10, 72, 2, 58, 87], ⟨areaIndex (1, 4, 6), true, ((mkRat (88229) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [42, 34, 80, 83, 82, 88], ⟨areaIndex (3, 8, 9), true, ((mkRat (182663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 34, 80, 83, 85, 89], ⟨areaIndex (7, 8, 9), true, ((mkRat (147499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [44, 24, 94, 75, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (6543) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [46, 90, 15, 94, 1, 7, 55], ⟨areaIndex (0, 3, 6), true, ((mkRat (334167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 3, false⟩, [46, 90, 15, 94, 11, 19, 20], ⟨areaIndex (2, 3, 6), true, ((mkRat (135323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [47, 34, 18, 68, 2, 42], ⟨areaIndex (0, 4, 9), false, ((mkRat (204407) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 6, false⟩, [47, 34, 18, 68, 97, 74, 10], ⟨areaIndex (0, 6, 9), true, ((mkRat (3341) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 6, 8, false⟩, [47, 34, 18, 68, 78, 30], ⟨areaIndex (6, 8, 9), true, ((mkRat (93743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 34, 95, 62, 7, 84], ⟨areaIndex (0, 4, 9), true, ((mkRat (244213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 4, true⟩, [51, 96, 34, 33, 86, 87], ⟨areaIndex (1, 4, 9), true, ((mkRat (23603) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [51, 96, 34, 33, 24, 91, 92], ⟨areaIndex (3, 6, 9), true, ((mkRat (104641) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [105, 98, 101], ⟨areaIndex (0, 3, 9), true, ((mkRat (17889) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [34, 103, 80], ⟨areaIndex (0, 4, 8), true, ((mkRat (552551) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [77, 10, 93], ⟨areaIndex (0, 7, 8), true, ((mkRat (122103) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [90, 94, 15], ⟨areaIndex (1, 4, 7), true, ((mkRat (206849) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [34, 104, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (60803) 200000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 6), [15, 78, 93], ⟨areaIndex (1, 7, 8), true, ((mkRat (88521) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [99, 21, 24], ⟨areaIndex (2, 3, 4), true, ((mkRat (321323) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [62, 95, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (49273) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [34, 31, 102], ⟨areaIndex (4, 6, 8), true, ((mkRat (279743) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [33, 34, 96], ⟨areaIndex (4, 7, 8), true, ((mkRat (333499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [7, 10, 98, 107, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (289077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 7, 56, 4, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (77357) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [113, 117, 28, 7, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (19767) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [113, 2, 110, 7, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (441353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [118, 103, 33, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (131189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [120, 107, 34, 7, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (10229) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 7, 8, 9⟩), [33, 110, 34, 109, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (33771) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 6, 9⟩), [34, 78, 114, 18, 47], ⟨areaIndex (6, 8, 9), true, ((mkRat (46949) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [115, 18, 34, 111, 47], ⟨areaIndex (7, 8, 9), true, ((mkRat (32537) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [120, 80, 34, 106, 100], ⟨areaIndex (3, 8, 9), true, ((mkRat (99663) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [115, 98, 108, 24, 107, 91, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (218591) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [1, 90, 7, 15, 2, 91, 44], ⟨areaIndex (0, 6, 7), true, ((mkRat (60431) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 114, 119, 10, 2, 126, 38], ⟨areaIndex (1, 6, 8), true, ((mkRat (44999) 250000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 6), [24, 108, 116, 28, 98, 115, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (18591) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 34, 7, 18, 2, 125, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (111651) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 124, 118, 130, 117, 34, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (211041) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [120, 7, 100], ⟨areaIndex (0, 3, 9), true, ((mkRat (336221) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [126, 98, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (322879) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 121, 130], ⟨areaIndex (0, 4, 8), true, ((mkRat (572027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [127, 10, 129], ⟨areaIndex (0, 7, 8), true, ((mkRat (260317) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [34, 122, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (80271) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [120, 131, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (43523) 100000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [34, 31, 123], ⟨areaIndex (4, 6, 8), true, ((mkRat (139949) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [33, 34, 124], ⟨areaIndex (4, 7, 8), true, ((mkRat (69737) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 6, 3, 7, 8) true)) ⟨areaIndex (4, 6, 8), areaIndex (4, 7, 8), areaIndex (4, 6, 7), (mkRat (1023) 1000)⟩, [138, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (28941) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 116, 98, 135, 28, 139], ⟨areaIndex (6, 7, 8), true, ((mkRat (109841) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [39, 126, 10, 98, 7, 134], ⟨areaIndex (0, 4, 6), true, ((mkRat (295969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [39, 126, 10, 98, 2, 119, 136], ⟨areaIndex (1, 4, 6), true, ((mkRat (208011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [41, 140, 127, 142, 4, 112, 20], ⟨areaIndex (2, 3, 6), true, ((mkRat (75011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [42, 34, 130, 121, 133, 137], ⟨areaIndex (3, 8, 9), true, ((mkRat (213213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 8, false⟩, [42, 34, 130, 121, 10, 138], ⟨areaIndex (6, 8, 9), true, ((mkRat (24119) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 34, 130, 121, 135, 139], ⟨areaIndex (7, 8, 9), true, ((mkRat (17123) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [46, 140, 15, 143, 1, 7, 117], ⟨areaIndex (0, 3, 6), true, ((mkRat (169113) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 3, 7, false⟩, [49, 138, 23, 21, 20, 118, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (25397) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 34, 145, 120, 7, 134], ⟨areaIndex (0, 4, 9), true, ((mkRat (64947) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 4, true⟩, [51, 147, 34, 33, 109, 136], ⟨areaIndex (1, 4, 9), true, ((mkRat (17287) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [34, 150, 130], ⟨areaIndex (0, 4, 8), true, ((mkRat (57609) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [127, 10, 141], ⟨areaIndex (0, 7, 8), true, ((mkRat (277203) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [140, 143, 15], ⟨areaIndex (1, 4, 7), true, ((mkRat (111429) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [34, 151, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (40537) 125000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 6), [15, 128, 141], ⟨areaIndex (1, 7, 8), true, ((mkRat (246339) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [144, 21, 24], ⟨areaIndex (2, 3, 4), true, ((mkRat (168011) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [120, 145, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (218701) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [34, 31, 146], ⟨areaIndex (4, 6, 8), true, ((mkRat (70619) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [33, 34, 147], ⟨areaIndex (4, 7, 8), true, ((mkRat (35723) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [7, 10, 148, 152, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (149941) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 7, 118, 4, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (4927) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [158, 162, 28, 7, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (166583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [158, 2, 155, 7, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (472929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [163, 150, 33, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (136001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [165, 152, 34, 7, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (132521) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 7, 8, 9⟩), [33, 155, 34, 154, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (144927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 9⟩), [34, 10, 159, 130, 42], ⟨areaIndex (6, 8, 9), true, ((mkRat (97257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [160, 18, 34, 156, 47], ⟨areaIndex (7, 8, 9), true, ((mkRat (44539) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [165, 130, 34, 132, 100], ⟨areaIndex (3, 8, 9), true, ((mkRat (113629) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [160, 148, 153, 24, 152, 149, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (238571) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [1, 140, 7, 15, 2, 149, 44], ⟨areaIndex (0, 6, 7), true, ((mkRat (24239) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 34, 7, 18, 2, 170, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (45457) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 169, 163, 173, 162, 34, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (45829) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [165, 7, 100], ⟨areaIndex (0, 3, 9), true, ((mkRat (338627) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 166, 173], ⟨areaIndex (0, 4, 8), true, ((mkRat (585327) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [172, 10, 141], ⟨areaIndex (0, 7, 8), true, ((mkRat (8673) 15625))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [34, 167, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (330927) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [165, 174, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (229073) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [34, 31, 168], ⟨areaIndex (4, 6, 8), true, ((mkRat (283257) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [33, 34, 169], ⟨areaIndex (4, 7, 8), true, ((mkRat (91039) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 6, 3, 7, 8) true)) ⟨areaIndex (4, 6, 8), areaIndex (4, 7, 8), areaIndex (4, 6, 7), (mkRat (1023) 1000)⟩, [180, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (146441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 161, 148, 177, 28, 181], ⟨areaIndex (6, 7, 8), true, ((mkRat (229267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [39, 171, 10, 148, 7, 176], ⟨areaIndex (0, 4, 6), true, ((mkRat (303191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [39, 171, 10, 148, 2, 164, 178], ⟨areaIndex (1, 4, 6), true, ((mkRat (107813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [41, 182, 172, 184, 4, 157, 20], ⟨areaIndex (2, 3, 6), true, ((mkRat (153861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 8, false⟩, [42, 34, 173, 166, 10, 180], ⟨areaIndex (6, 8, 9), true, ((mkRat (99023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 34, 173, 166, 177, 181], ⟨areaIndex (7, 8, 9), true, ((mkRat (11389) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [46, 182, 15, 185, 1, 7, 162], ⟨areaIndex (0, 3, 6), true, ((mkRat (170381) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 3, 7, false⟩, [49, 180, 23, 21, 20, 163, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (102701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 34, 174, 165, 7, 176], ⟨areaIndex (0, 4, 9), true, ((mkRat (1669) 6250))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 4, true⟩, [51, 188, 34, 33, 154, 178], ⟨areaIndex (1, 4, 9), true, ((mkRat (5847) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [34, 191, 173], ⟨areaIndex (0, 4, 8), true, ((mkRat (23493) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [172, 10, 183], ⟨areaIndex (0, 7, 8), true, ((mkRat (564657) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [182, 185, 15], ⟨areaIndex (1, 4, 7), true, ((mkRat (455067) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [34, 192, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (13287) 40000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [186, 21, 24], ⟨areaIndex (2, 3, 4), true, ((mkRat (339861) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [34, 31, 187], ⟨areaIndex (4, 6, 8), true, ((mkRat (285023) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [33, 34, 188], ⟨areaIndex (4, 7, 8), true, ((mkRat (11507) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [189, 2, 184, 1, 38], ⟨areaIndex (0, 1, 6), true, ((mkRat (79923) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [7, 10, 189, 193, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (305483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 7, 163, 4, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (79433) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [179, 202, 28, 7, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (170629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [179, 2, 196, 7, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (97139) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [203, 191, 33, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (27673) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [205, 193, 34, 7, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (269679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 7, 8, 9⟩), [33, 196, 34, 195, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (14817) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 9⟩), [34, 10, 198, 173, 42], ⟨areaIndex (6, 8, 9), true, ((mkRat (99567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [199, 173, 34, 194, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (92343) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [205, 173, 34, 175, 100], ⟨areaIndex (3, 8, 9), true, ((mkRat (14437) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 15, 203, 200, 202, 185, 41], ⟨areaIndex (1, 3, 6), true, ((mkRat (154861) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [199, 189, 194, 24, 193, 190, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (123109) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [1, 182, 7, 15, 2, 190, 44], ⟨areaIndex (0, 6, 7), true, ((mkRat (243657) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 34, 7, 18, 2, 210, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (227817) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 209, 203, 214, 202, 34, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (47343) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 206, 214], ⟨areaIndex (0, 4, 8), true, ((mkRat (18453) 31250))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [213, 10, 183], ⟨areaIndex (0, 7, 8), true, ((mkRat (141481) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [34, 207, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (33417) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [205, 215, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (5851) 12500))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [34, 31, 208], ⟨areaIndex (4, 6, 8), true, ((mkRat (285567) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [33, 34, 209], ⟨areaIndex (4, 7, 8), true, ((mkRat (185343) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 6, 3, 7, 8) true)) ⟨areaIndex (4, 6, 8), areaIndex (4, 7, 8), areaIndex (4, 6, 7), (mkRat (1023) 1000)⟩, [220, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (29527) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 201, 189, 217, 28, 221], ⟨areaIndex (6, 7, 8), true, ((mkRat (46647) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [39, 212, 10, 189, 7, 216], ⟨areaIndex (0, 4, 6), true, ((mkRat (76657) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [39, 212, 10, 189, 2, 204, 218], ⟨areaIndex (1, 4, 6), true, ((mkRat (54673) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [41, 222, 213, 224, 4, 197, 20], ⟨areaIndex (2, 3, 6), true, ((mkRat (31029) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 8, false⟩, [42, 34, 214, 206, 10, 220], ⟨areaIndex (6, 8, 9), true, ((mkRat (99941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 34, 214, 206, 217, 221], ⟨areaIndex (7, 8, 9), true, ((mkRat (11617) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [44, 24, 225, 211, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (80883) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [46, 222, 15, 225, 1, 7, 202], ⟨areaIndex (0, 3, 6), true, ((mkRat (341997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 3, 7, false⟩, [49, 220, 23, 21, 20, 203, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (20647) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 34, 215, 205, 7, 216], ⟨areaIndex (0, 4, 9), true, ((mkRat (270377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 4, true⟩, [51, 228, 34, 33, 195, 218], ⟨areaIndex (1, 4, 9), true, ((mkRat (29709) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [34, 232, 214], ⟨areaIndex (0, 4, 8), true, ((mkRat (295597) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [213, 10, 223], ⟨areaIndex (0, 7, 8), true, ((mkRat (142473) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [222, 225, 15], ⟨areaIndex (1, 4, 7), true, ((mkRat (459327) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [34, 233, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (66909) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [226, 21, 24], ⟨areaIndex (2, 3, 4), true, ((mkRat (68229) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [34, 31, 227], ⟨areaIndex (4, 6, 8), true, ((mkRat (285941) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [33, 34, 228], ⟨areaIndex (4, 7, 8), true, ((mkRat (11621) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [7, 10, 230, 234, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (76913) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 7, 203, 4, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (159441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [219, 242, 28, 7, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (34517) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [219, 2, 237, 7, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (490001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [243, 232, 33, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (279) 2000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [245, 234, 34, 7, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (271597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 7, 8, 9⟩), [33, 237, 34, 236, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (74709) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 9⟩), [34, 10, 239, 214, 42], ⟨areaIndex (6, 8, 9), true, ((mkRat (100057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [240, 214, 34, 235, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (186739) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 15, 243, 229, 242, 225, 41], ⟨areaIndex (1, 3, 6), true, ((mkRat (156159) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [240, 230, 235, 24, 234, 231, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (3894) 15625))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [1, 222, 7, 15, 2, 231, 44], ⟨areaIndex (0, 6, 7), true, ((mkRat (15281) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 34, 7, 18, 2, 215, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (114317) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 249, 243, 253, 242, 34, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (239391) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 246, 253], ⟨areaIndex (0, 4, 8), true, ((mkRat (593231) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [252, 10, 223], ⟨areaIndex (0, 7, 8), true, ((mkRat (570731) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [34, 247, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (167709) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [245, 254, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (471891) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [34, 31, 248], ⟨areaIndex (4, 6, 8), true, ((mkRat (286057) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [33, 34, 249], ⟨areaIndex (4, 7, 8), true, ((mkRat (372739) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 6, 3, 7, 8) true)) ⟨areaIndex (4, 6, 8), areaIndex (4, 7, 8), areaIndex (4, 6, 7), (mkRat (1023) 1000)⟩, [259, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (147889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 241, 230, 256, 28, 260], ⟨areaIndex (6, 7, 8), true, ((mkRat (46949) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [39, 251, 10, 230, 7, 255], ⟨areaIndex (0, 4, 6), true, ((mkRat (30839) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [39, 251, 10, 230, 2, 244, 257], ⟨areaIndex (1, 4, 6), true, ((mkRat (219883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [41, 261, 252, 263, 4, 238, 20], ⟨areaIndex (2, 3, 6), true, ((mkRat (38921) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 8, false⟩, [42, 34, 253, 246, 10, 259], ⟨areaIndex (6, 8, 9), true, ((mkRat (100409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 34, 253, 246, 256, 260], ⟨areaIndex (7, 8, 9), true, ((mkRat (93763) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [44, 24, 264, 250, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (20339) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [46, 261, 15, 264, 1, 7, 242], ⟨areaIndex (0, 3, 6), true, ((mkRat (85613) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 3, 7, false⟩, [49, 259, 23, 21, 20, 243, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (103493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 34, 254, 245, 7, 255], ⟨areaIndex (0, 4, 9), true, ((mkRat (272049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 4, true⟩, [51, 267, 34, 33, 236, 257], ⟨areaIndex (1, 4, 9), true, ((mkRat (74791) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [34, 271, 253], ⟨areaIndex (0, 4, 8), true, ((mkRat (593683) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [252, 10, 262], ⟨areaIndex (0, 7, 8), true, ((mkRat (572241) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [261, 264, 15], ⟨areaIndex (1, 4, 7), true, ((mkRat (115193) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [34, 272, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (167791) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [265, 21, 24], ⟨areaIndex (2, 3, 4), true, ((mkRat (85421) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [34, 31, 266], ⟨areaIndex (4, 6, 8), true, ((mkRat (286409) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [33, 34, 267], ⟨areaIndex (4, 7, 8), true, ((mkRat (186763) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 7, 243, 4, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (159719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [258, 280, 28, 7, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (21671) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [258, 2, 276, 7, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (245909) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [281, 271, 33, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (70009) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [283, 273, 34, 7, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (136319) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 7, 8, 9⟩), [33, 276, 34, 275, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (29977) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 9⟩), [34, 10, 278, 253, 42], ⟨areaIndex (6, 8, 9), true, ((mkRat (50259) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [279, 253, 34, 274, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (4699) 25000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [278, 1, 10, 282, 273, 250, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (309079) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 15, 281, 268, 280, 264, 41], ⟨areaIndex (1, 3, 6), true, ((mkRat (156719) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [279, 269, 274, 24, 273, 270, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (125313) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [1, 261, 7, 15, 2, 270, 44], ⟨areaIndex (0, 6, 7), true, ((mkRat (48939) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 34, 7, 18, 2, 254, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (45803) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 287, 281, 292, 280, 34, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (24087) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 284, 292], ⟨areaIndex (0, 4, 8), true, ((mkRat (594653) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [291, 10, 262], ⟨areaIndex (0, 7, 8), true, ((mkRat (14311) 25000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [34, 285, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (67177) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [283, 293, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (14809) 31250))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [34, 31, 286], ⟨areaIndex (4, 6, 8), true, ((mkRat (143259) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [33, 34, 287], ⟨areaIndex (4, 7, 8), true, ((mkRat (9349) 25000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 6, 3, 7, 8) true)) ⟨areaIndex (4, 6, 8), areaIndex (4, 7, 8), areaIndex (4, 6, 7), (mkRat (1023) 1000)⟩, [298, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (148127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 288, 269, 295, 28, 299], ⟨areaIndex (6, 7, 8), true, ((mkRat (117729) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [39, 290, 10, 269, 7, 294], ⟨areaIndex (0, 4, 6), true, ((mkRat (38649) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [39, 290, 10, 269, 2, 282, 296], ⟨areaIndex (1, 4, 6), true, ((mkRat (220349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [41, 300, 291, 302, 4, 277, 20], ⟨areaIndex (2, 3, 6), true, ((mkRat (155871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 8, false⟩, [42, 34, 292, 284, 10, 298], ⟨areaIndex (6, 8, 9), true, ((mkRat (1007) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 34, 292, 284, 295, 299], ⟨areaIndex (7, 8, 9), true, ((mkRat (188313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [44, 24, 303, 289, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (163089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [46, 300, 15, 303, 1, 7, 280], ⟨areaIndex (0, 3, 6), true, ((mkRat (342721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 3, 7, false⟩, [49, 298, 23, 21, 20, 281, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (25899) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 34, 293, 283, 7, 294], ⟨areaIndex (0, 4, 9), true, ((mkRat (136427) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 4, true⟩, [51, 306, 34, 33, 275, 296], ⟨areaIndex (1, 4, 9), true, ((mkRat (74971) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [34, 310, 292], ⟨areaIndex (0, 4, 8), true, ((mkRat (594869) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [291, 10, 301], ⟨areaIndex (0, 7, 8), true, ((mkRat (573153) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [300, 303, 15], ⟨areaIndex (1, 4, 7), true, ((mkRat (115369) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [34, 311, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (167971) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [304, 21, 24], ⟨areaIndex (2, 3, 4), true, ((mkRat (341871) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [34, 31, 305], ⟨areaIndex (4, 6, 8), true, ((mkRat (2867) 10000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [33, 34, 306], ⟨areaIndex (4, 7, 8), true, ((mkRat (374313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 7, 281, 4, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (159831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [297, 319, 28, 7, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (86881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [297, 2, 315, 7, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (492533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [320, 310, 33, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (70137) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [322, 312, 34, 7, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (34143) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 7, 8, 9⟩), [33, 315, 34, 314, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (30017) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 9⟩), [34, 10, 317, 292, 42], ⟨areaIndex (6, 8, 9), true, ((mkRat (100757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [318, 292, 34, 313, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (5891) 31250))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [317, 1, 10, 321, 312, 289, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (154963) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 15, 320, 307, 319, 303, 41], ⟨areaIndex (1, 3, 6), true, ((mkRat (31391) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [318, 308, 313, 24, 312, 309, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (125643) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [1, 300, 7, 15, 2, 309, 44], ⟨areaIndex (0, 6, 7), true, ((mkRat (122431) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 34, 7, 18, 2, 293, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (114613) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 326, 320, 331, 319, 34, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (241553) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 323, 331], ⟨areaIndex (0, 4, 8), true, ((mkRat (59537) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [330, 10, 301], ⟨areaIndex (0, 7, 8), true, ((mkRat (14333) 25000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [34, 324, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (67217) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [322, 332, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (474827) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [34, 31, 325], ⟨areaIndex (4, 6, 8), true, ((mkRat (286757) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [33, 34, 326], ⟨areaIndex (4, 7, 8), true, ((mkRat (23407) 62500))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 6, 3, 7, 8) true)) ⟨areaIndex (4, 6, 8), areaIndex (4, 7, 8), areaIndex (4, 6, 7), (mkRat (1023) 1000)⟩, [337, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (148251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 327, 308, 334, 28, 338], ⟨areaIndex (6, 7, 8), true, ((mkRat (7369) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [39, 329, 10, 308, 2, 321, 335], ⟨areaIndex (1, 4, 6), true, ((mkRat (220561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [41, 339, 330, 327, 4, 316, 20], ⟨areaIndex (2, 3, 6), true, ((mkRat (155961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 8, false⟩, [42, 34, 331, 323, 10, 337], ⟨areaIndex (6, 8, 9), true, ((mkRat (100857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 34, 331, 323, 334, 338], ⟨areaIndex (7, 8, 9), true, ((mkRat (94351) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [44, 24, 341, 328, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (81629) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [46, 339, 15, 341, 1, 7, 319], ⟨areaIndex (0, 3, 6), true, ((mkRat (342841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 3, 7, false⟩, [49, 337, 23, 21, 20, 320, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (3239) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 34, 332, 322, 7, 333], ⟨areaIndex (0, 4, 9), true, ((mkRat (34157) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 4, true⟩, [51, 344, 34, 33, 314, 335], ⟨areaIndex (1, 4, 9), true, ((mkRat (4691) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [34, 348, 331], ⟨areaIndex (0, 4, 8), true, ((mkRat (297741) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [330, 10, 340], ⟨areaIndex (0, 7, 8), true, ((mkRat (57367) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [339, 341, 15], ⟨areaIndex (1, 4, 7), true, ((mkRat (115453) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [34, 349, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (21007) 62500))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [342, 21, 24], ⟨areaIndex (2, 3, 4), true, ((mkRat (341961) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [34, 31, 343], ⟨areaIndex (4, 6, 8), true, ((mkRat (286857) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [33, 34, 344], ⟨areaIndex (4, 7, 8), true, ((mkRat (187351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 7, 320, 4, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (159887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [336, 357, 28, 7, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (173949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [336, 2, 353, 7, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (492871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [358, 348, 33, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (140399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [360, 350, 34, 7, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (273399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 7, 8, 9⟩), [33, 353, 34, 352, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (7509) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 9⟩), [34, 10, 355, 331, 42], ⟨areaIndex (6, 8, 9), true, ((mkRat (12611) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [356, 331, 34, 351, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (94403) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [355, 1, 10, 359, 350, 328, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (155163) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [7, 15, 358, 345, 357, 341, 41], ⟨areaIndex (1, 3, 6), true, ((mkRat (31413) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [356, 346, 351, 24, 350, 347, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (125809) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [1, 339, 7, 15, 2, 347, 44], ⟨areaIndex (0, 6, 7), true, ((mkRat (244949) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 34, 7, 18, 2, 332, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (229323) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 364, 358, 369, 357, 34, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (241909) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 361, 369], ⟨areaIndex (0, 4, 8), true, ((mkRat (297861) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [368, 10, 340], ⟨areaIndex (0, 7, 8), true, ((mkRat (573757) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [34, 362, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (16809) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [360, 370, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (118827) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [34, 31, 363], ⟨areaIndex (4, 6, 8), true, ((mkRat (35861) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [33, 34, 364], ⟨areaIndex (4, 7, 8), true, ((mkRat (187403) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 6, 3, 7, 8) true)) ⟨areaIndex (4, 6, 8), areaIndex (4, 7, 8), areaIndex (4, 6, 7), (mkRat (1023) 1000)⟩, [375, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (74159) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 365, 346, 372, 28, 376], ⟨areaIndex (6, 7, 8), true, ((mkRat (47197) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [39, 367, 10, 346, 2, 359, 373], ⟨areaIndex (1, 4, 6), true, ((mkRat (220659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [41, 377, 368, 365, 4, 354, 20], ⟨areaIndex (2, 3, 6), true, ((mkRat (78003) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 8, false⟩, [42, 34, 369, 361, 10, 375], ⟨areaIndex (6, 8, 9), true, ((mkRat (20187) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 34, 369, 361, 372, 376], ⟨areaIndex (7, 8, 9), true, ((mkRat (94449) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 3, 7, false⟩, [49, 375, 23, 21, 20, 358, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (12959) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 34, 370, 360, 7, 371], ⟨areaIndex (0, 4, 9), true, ((mkRat (273453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 4, true⟩, [51, 382, 34, 33, 352, 373], ⟨areaIndex (1, 4, 9), true, ((mkRat (150193) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [34, 384, 369], ⟨areaIndex (0, 4, 8), true, ((mkRat (9309) 15625))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [368, 10, 378], ⟨areaIndex (0, 7, 8), true, ((mkRat (286967) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [377, 379, 15], ⟨areaIndex (1, 4, 7), true, ((mkRat (461977) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [34, 385, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (336193) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [380, 21, 24], ⟨areaIndex (2, 3, 4), true, ((mkRat (171003) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [34, 31, 381], ⟨areaIndex (4, 6, 8), true, ((mkRat (57387) 200000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [33, 34, 382], ⟨areaIndex (4, 7, 8), true, ((mkRat (187449) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 7, 358, 4, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (159913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [374, 393, 28, 7, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (174043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [374, 2, 389, 7, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (123259) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [394, 384, 33, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (140461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [396, 386, 34, 7, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (68381) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 7, 8, 9⟩), [33, 389, 34, 388, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (150227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 9⟩), [34, 10, 391, 369, 42], ⟨areaIndex (6, 8, 9), true, ((mkRat (2019) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [392, 369, 34, 387, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (188949) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [391, 1, 10, 395, 386, 366, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (310517) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [1, 377, 7, 15, 2, 383, 44], ⟨areaIndex (0, 6, 7), true, ((mkRat (48999) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 34, 7, 18, 2, 370, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (114687) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 400, 394, 403, 393, 34, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (242083) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 397, 403], ⟨areaIndex (0, 4, 8), true, ((mkRat (297949) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [402, 10, 378], ⟨areaIndex (0, 7, 8), true, ((mkRat (28699) 50000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [34, 398, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (336227) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [396, 404, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (59443) 125000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [34, 31, 399], ⟨areaIndex (4, 6, 8), true, ((mkRat (5739) 20000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [33, 34, 400], ⟨areaIndex (4, 7, 8), true, ((mkRat (374949) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 6, 3, 7, 8) true)) ⟨areaIndex (4, 6, 8), areaIndex (4, 7, 8), areaIndex (4, 6, 7), (mkRat (1023) 1000)⟩, [409, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (2967) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [41, 411, 402, 401, 4, 390, 20], ⟨areaIndex (2, 3, 6), true, ((mkRat (15603) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 34, 403, 397, 406, 410], ⟨areaIndex (7, 8, 9), true, ((mkRat (188997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 34, 404, 396, 7, 405], ⟨areaIndex (0, 4, 9), true, ((mkRat (273551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 4, true⟩, [51, 413, 34, 33, 388, 407], ⟨areaIndex (1, 4, 9), true, ((mkRat (150233) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [34, 414, 403], ⟨areaIndex (0, 4, 8), true, ((mkRat (23837) 40000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [34, 415, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (336233) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [412, 21, 24], ⟨areaIndex (2, 3, 4), true, ((mkRat (34203) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 7, 394, 4, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (159927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [408, 419, 28, 7, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (17409) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [408, 2, 417, 7, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (493117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [420, 414, 33, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (140491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [422, 416, 34, 7, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (54717) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 34, 7, 18, 2, 404, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (229399) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [421, 38, 35], ⟨areaIndex (0, 1, 3), false, ((mkRat (688571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [418, 36, 38], ⟨areaIndex (0, 2, 4), false, ((mkRat (838561) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [408, 7, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (17203) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 423, 424], ⟨areaIndex (0, 4, 8), true, ((mkRat (37249) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 426 (0, 2, 4) true, [((mkRat (838561) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 427 (0, 3, 8) true, [((mkRat (-17203) 25000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 425 (0, 1, 3) false, [((mkRat (688571) 1000000), []), (-1, [0])]⟩,
    ⟨.endpoint 428 (0, 4, 8) false, [((mkRat (-37249) 62500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 418 (2, 3, 4) true, [((mkRat (65797) 100000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 22 (2, 4, 8) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (207681) 500000))⟩,
    ⟨0, 2, true, ((mkRat (21667) 200000))⟩,
    ⟨1, 1, false, ((mkRat (838561) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (371879) 500000))⟩,
    ⟨3, 0, false, ((mkRat (688571) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (675763) 1000000))⟩,
    ⟨5, 0, true, ((mkRat (417021) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (67531) 500000))⟩,
    ⟨6, 1, false, ((mkRat (808827) 1000000))⟩],
    [((mkRat (417021) 1000000), (mkRat (688571) 1000000)), ((mkRat (207681) 500000), (mkRat (808827) 1000000)), ((mkRat (21667) 200000), (mkRat (223901) 1000000)), ((mkRat (67531) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (675763) 1000000), (mkRat (812623) 1000000)), ((mkRat (371879) 500000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]⟩⟩

def ppmp_node_rmppppmmmEnd : CoordinateLeaf := ⟨ppmp_node_rmppppmmmStage0, 7⟩

def ppmp_node_rmppppmmmStage0Input : Box := [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]

def ppmp_node_rmppppmmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmppppmmmStage0SignData1 : List SignStep := (ppmp_node_rmppppmmmStage0.signs.drop 0).take 8
def ppmp_node_rmppppmmmStage0Facts1 : List SFact := ppmp_node_rmppppmmmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppmmmStage0Facts0
theorem ppmp_node_rmppppmmmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts0 ppmp_node_rmppppmmmStage0SignData1 = some ppmp_node_rmppppmmmStage0Facts1 := by
  decide +kernel

def ppmp_node_rmppppmmmStage0SignData2 : List SignStep := (ppmp_node_rmppppmmmStage0.signs.drop 8).take 8
def ppmp_node_rmppppmmmStage0Facts2 : List SFact := ppmp_node_rmppppmmmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppmmmStage0Facts1
theorem ppmp_node_rmppppmmmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts1 ppmp_node_rmppppmmmStage0SignData2 = some ppmp_node_rmppppmmmStage0Facts2 := by
  decide +kernel

def ppmp_node_rmppppmmmStage0SignData3 : List SignStep := (ppmp_node_rmppppmmmStage0.signs.drop 16).take 5
def ppmp_node_rmppppmmmStage0Facts3 : List SFact := ppmp_node_rmppppmmmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppmmmStage0Facts2
theorem ppmp_node_rmppppmmmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts2 ppmp_node_rmppppmmmStage0SignData3 = some ppmp_node_rmppppmmmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts0 ppmp_node_rmppppmmmStage0.signs = some ppmp_node_rmppppmmmStage0Facts3 := by
  let chunks := ppmp_node_rmppppmmmStage0SignData1 ++ (ppmp_node_rmppppmmmStage0SignData2 ++ (ppmp_node_rmppppmmmStage0SignData3))
  have hSteps : chunks = ppmp_node_rmppppmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts0 steps = some ppmp_node_rmppppmmmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmppppmmmStage0Signs1_checked (replaySigns_compose ppmp_node_rmppppmmmStage0Signs2_checked (ppmp_node_rmppppmmmStage0Signs3_checked)))

theorem ppmp_node_rmppppmmmStage0Seeds0_checked :
    (listSlice ppmp_node_rmppppmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Seeds1_checked :
    (listSlice ppmp_node_rmppppmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Seeds2_checked :
    (listSlice ppmp_node_rmppppmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Seeds3_checked :
    (listSlice ppmp_node_rmppppmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Seeds4_checked :
    (listSlice ppmp_node_rmppppmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Seeds5_checked :
    (listSlice ppmp_node_rmppppmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Seeds6_checked :
    (listSlice ppmp_node_rmppppmmmStage0.area.seeds (48,4)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Seeds_checked : ppmp_node_rmppppmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppppmmmStage0Seeds0_checked, ppmp_node_rmppppmmmStage0Seeds1_checked, ppmp_node_rmppppmmmStage0Seeds2_checked, ppmp_node_rmppppmmmStage0Seeds3_checked, ppmp_node_rmppppmmmStage0Seeds4_checked, ppmp_node_rmppppmmmStage0Seeds5_checked, ppmp_node_rmppppmmmStage0Seeds6_checked]

def ppmp_node_rmppppmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (17299028007) 100000000000))⟩,
    ⟨13, true, ((mkRat (83313) 200000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (2149225461) 6250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (207639) 500000))⟩,
    ⟨27, true, ((mkRat (1554593193) 12500000000))⟩,
    ⟨34, true, ((mkRat (95006783799) 100000000000))⟩,
    ⟨38, true, ((mkRat (518479897677) 1000000000000))⟩,
    ⟨49, true, ((mkRat (2397905281) 12500000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (3038575849) 20000000000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (347) 500))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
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
    ⟨28, false, ((mkRat (429221) 500000))⟩,
    ⟨34, false, ((mkRat (49419208243) 50000000000))⟩,
    ⟨38, false, ((mkRat (47219253577) 50000000000))⟩,
    ⟨39, false, ((mkRat (82641281069) 100000000000))⟩,
    ⟨47, false, ((mkRat (12098449729) 12500000000))⟩,
    ⟨48, false, ((mkRat (368745498709) 500000000000))⟩,
    ⟨79, false, ((mkRat (18818018207) 25000000000))⟩,
    ⟨134, false, ((mkRat (2608733631) 4000000000))⟩,
    ⟨138, false, ((mkRat (33357854213) 40000000000))⟩,
    ⟨147, false, ((mkRat (12190922517) 20000000000))⟩,
    ⟨148, false, ((mkRat (443663958713) 1000000000000))⟩,
    ⟨234, false, ((mkRat (163421548703) 250000000000))⟩,
    ⟨248, false, ((mkRat (705357) 1000000))⟩,
    ⟨348, false, ((mkRat (62897389047) 100000000000))⟩,
    ⟨478, false, ((mkRat (12352917141) 25000000000))⟩,
    ⟨149, false, ((mkRat (4026) 15625))⟩,
    ⟨789, false, ((mkRat (308117) 1000000))⟩,
    ⟨18, true, ((mkRat (54497) 250000))⟩,
    ⟨37, true, ((mkRat (148397) 1000000))⟩,
    ⟨347, true, ((mkRat (687) 5000))⟩,
    ⟨124, true, ((mkRat (244619) 1000000))⟩,
    ⟨134, true, ((mkRat (197301) 500000))⟩,
    ⟨48, true, ((mkRat (446217) 1000000))⟩,
    ⟨46, true, ((mkRat (223093) 1000000))⟩,
    ⟨348, true, ((mkRat (337211) 1000000))⟩,
    ⟨349, true, ((mkRat (118521) 1000000))⟩,
    ⟨146, true, ((mkRat (133543) 1000000))⟩,
    ⟨467, true, ((mkRat (511) 5000))⟩,
    ⟨137, true, ((mkRat (9749) 100000))⟩,
    ⟨78, true, ((mkRat (73991) 250000))⟩,
    ⟨389, true, ((mkRat (143479) 1000000))⟩,
    ⟨149, true, ((mkRat (56141) 500000))⟩,
    ⟨789, true, ((mkRat (134267) 1000000))⟩,
    ⟨16, true, ((mkRat (27357) 250000))⟩,
    ⟨26, true, ((mkRat (119611) 1000000))⟩,
    ⟨36, true, ((mkRat (247309) 1000000))⟩,
    ⟨136, true, ((mkRat (15337) 125000))⟩,
    ⟨46, true, ((mkRat (249019) 1000000))⟩,
    ⟨136, true, ((mkRat (63649) 500000))⟩,
    ⟨368, true, ((mkRat (71701) 500000))⟩,
    ⟨67, true, ((mkRat (3344) 15625))⟩,
    ⟨168, true, ((mkRat (168209) 1000000))⟩,
    ⟨678, true, ((mkRat (121089) 1000000))⟩,
    ⟨89, true, ((mkRat (107669) 500000))⟩,
    ⟨389, true, ((mkRat (1413) 8000))⟩,
    ⟨38, true, ((mkRat (549787) 1000000))⟩,
    ⟨49, true, ((mkRat (3784) 15625))⟩,
    ⟨48, true, ((mkRat (275257) 500000))⟩,
    ⟨78, true, ((mkRat (85621) 200000))⟩,
    ⟨147, true, ((mkRat (328743) 1000000))⟩,
    ⟨148, true, ((mkRat (149141) 500000))⟩,
    ⟨348, true, ((mkRat (194073) 500000))⟩,
    ⟨478, true, ((mkRat (320267) 1000000))⟩,
    ⟨467, true, ((mkRat (1803) 12500))⟩,
    ⟨367, true, ((mkRat (99001) 1000000))⟩,
    ⟨368, true, ((mkRat (148851) 1000000))⟩,
    ⟨678, true, ((mkRat (45349) 250000))⟩,
    ⟨146, true, ((mkRat (88229) 500000))⟩,
    ⟨389, true, ((mkRat (182663) 1000000))⟩,
    ⟨789, true, ((mkRat (147499) 1000000))⟩,
    ⟨16, true, ((mkRat (6543) 50000))⟩,
    ⟨36, true, ((mkRat (334167) 1000000))⟩,
    ⟨236, true, ((mkRat (135323) 1000000))⟩,
    ⟨49, false, ((mkRat (204407) 500000))⟩,
    ⟨69, true, ((mkRat (3341) 25000))⟩,
    ⟨689, true, ((mkRat (93743) 1000000))⟩,
    ⟨49, true, ((mkRat (244213) 1000000))⟩,
    ⟨149, true, ((mkRat (23603) 200000))⟩,
    ⟨369, true, ((mkRat (104641) 1000000))⟩,
    ⟨39, true, ((mkRat (17889) 31250))⟩,
    ⟨48, true, ((mkRat (552551) 1000000))⟩,
    ⟨78, true, ((mkRat (122103) 250000))⟩,
    ⟨147, true, ((mkRat (206849) 500000))⟩,
    ⟨148, true, ((mkRat (60803) 200000))⟩,
    ⟨178, true, ((mkRat (88521) 200000))⟩,
    ⟨234, true, ((mkRat (321323) 1000000))⟩,
    ⟨348, true, ((mkRat (49273) 125000))⟩,
    ⟨468, true, ((mkRat (279743) 1000000))⟩,
    ⟨478, true, ((mkRat (333499) 1000000))⟩,
    ⟨46, true, ((mkRat (289077) 1000000))⟩,
    ⟨37, true, ((mkRat (77357) 500000))⟩,
    ⟨347, true, ((mkRat (19767) 125000))⟩,
    ⟨134, true, ((mkRat (441353) 1000000))⟩,
    ⟨349, true, ((mkRat (131189) 1000000))⟩,
    ⟨49, true, ((mkRat (10229) 40000))⟩,
    ⟨149, true, ((mkRat (33771) 250000))⟩,
    ⟨689, true, ((mkRat (46949) 500000))⟩,
    ⟨789, true, ((mkRat (32537) 200000))⟩,
    ⟨389, true, ((mkRat (99663) 500000))⟩,
    ⟨368, true, ((mkRat (218591) 1000000))⟩,
    ⟨67, true, ((mkRat (60431) 250000))⟩,
    ⟨168, true, ((mkRat (44999) 250000))⟩,
    ⟨678, true, ((mkRat (18591) 100000))⟩,
    ⟨89, true, ((mkRat (111651) 500000))⟩,
    ⟨389, true, ((mkRat (211041) 1000000))⟩,
    ⟨39, true, ((mkRat (336221) 500000))⟩,
    ⟨38, true, ((mkRat (322879) 500000))⟩,
    ⟨48, true, ((mkRat (572027) 1000000))⟩,
    ⟨78, true, ((mkRat (260317) 500000))⟩,
    ⟨148, true, ((mkRat (80271) 250000))⟩,
    ⟨348, true, ((mkRat (43523) 100000))⟩,
    ⟨468, true, ((mkRat (139949) 500000))⟩,
    ⟨478, true, ((mkRat (69737) 200000))⟩,
    ⟨467, true, ((mkRat (28941) 200000))⟩,
    ⟨678, true, ((mkRat (109841) 500000))⟩,
    ⟨46, true, ((mkRat (295969) 1000000))⟩,
    ⟨146, true, ((mkRat (208011) 1000000))⟩,
    ⟨236, true, ((mkRat (75011) 500000))⟩,
    ⟨389, true, ((mkRat (213213) 1000000))⟩,
    ⟨689, true, ((mkRat (24119) 250000))⟩,
    ⟨789, true, ((mkRat (17123) 100000))⟩,
    ⟨36, true, ((mkRat (169113) 500000))⟩,
    ⟨367, true, ((mkRat (25397) 250000))⟩,
    ⟨49, true, ((mkRat (64947) 250000))⟩,
    ⟨149, true, ((mkRat (17287) 125000))⟩,
    ⟨48, true, ((mkRat (57609) 100000))⟩,
    ⟨78, true, ((mkRat (277203) 500000))⟩,
    ⟨147, true, ((mkRat (111429) 250000))⟩,
    ⟨148, true, ((mkRat (40537) 125000))⟩,
    ⟨178, true, ((mkRat (246339) 500000))⟩,
    ⟨234, true, ((mkRat (168011) 500000))⟩,
    ⟨348, true, ((mkRat (218701) 500000))⟩,
    ⟨468, true, ((mkRat (70619) 250000))⟩,
    ⟨478, true, ((mkRat (35723) 100000))⟩,
    ⟨46, true, ((mkRat (149941) 500000))⟩,
    ⟨37, true, ((mkRat (4927) 31250))⟩,
    ⟨347, true, ((mkRat (166583) 1000000))⟩,
    ⟨134, true, ((mkRat (472929) 1000000))⟩,
    ⟨349, true, ((mkRat (136001) 1000000))⟩,
    ⟨49, true, ((mkRat (132521) 500000))⟩,
    ⟨149, true, ((mkRat (144927) 1000000))⟩,
    ⟨689, true, ((mkRat (97257) 1000000))⟩,
    ⟨789, true, ((mkRat (44539) 250000))⟩,
    ⟨389, true, ((mkRat (113629) 500000))⟩,
    ⟨368, true, ((mkRat (238571) 1000000))⟩,
    ⟨67, true, ((mkRat (24239) 100000))⟩,
    ⟨89, true, ((mkRat (45457) 200000))⟩,
    ⟨389, true, ((mkRat (45829) 200000))⟩,
    ⟨39, true, ((mkRat (338627) 500000))⟩,
    ⟨48, true, ((mkRat (585327) 1000000))⟩,
    ⟨78, true, ((mkRat (8673) 15625))⟩,
    ⟨148, true, ((mkRat (330927) 1000000))⟩,
    ⟨348, true, ((mkRat (229073) 500000))⟩,
    ⟨468, true, ((mkRat (283257) 1000000))⟩,
    ⟨478, true, ((mkRat (91039) 250000))⟩,
    ⟨467, true, ((mkRat (146441) 1000000))⟩,
    ⟨678, true, ((mkRat (229267) 1000000))⟩,
    ⟨46, true, ((mkRat (303191) 1000000))⟩,
    ⟨146, true, ((mkRat (107813) 500000))⟩,
    ⟨236, true, ((mkRat (153861) 1000000))⟩,
    ⟨689, true, ((mkRat (99023) 1000000))⟩,
    ⟨789, true, ((mkRat (11389) 62500))⟩,
    ⟨36, true, ((mkRat (170381) 500000))⟩,
    ⟨367, true, ((mkRat (102701) 1000000))⟩,
    ⟨49, true, ((mkRat (1669) 6250))⟩,
    ⟨149, true, ((mkRat (5847) 40000))⟩,
    ⟨48, true, ((mkRat (23493) 40000))⟩,
    ⟨78, true, ((mkRat (564657) 1000000))⟩,
    ⟨147, true, ((mkRat (455067) 1000000))⟩,
    ⟨148, true, ((mkRat (13287) 40000))⟩,
    ⟨234, true, ((mkRat (339861) 1000000))⟩,
    ⟨468, true, ((mkRat (285023) 1000000))⟩,
    ⟨478, true, ((mkRat (11507) 31250))⟩,
    ⟨16, true, ((mkRat (79923) 500000))⟩,
    ⟨46, true, ((mkRat (305483) 1000000))⟩,
    ⟨37, true, ((mkRat (79433) 500000))⟩,
    ⟨347, true, ((mkRat (170629) 1000000))⟩,
    ⟨134, true, ((mkRat (97139) 200000))⟩,
    ⟨349, true, ((mkRat (27673) 200000))⟩,
    ⟨49, true, ((mkRat (269679) 1000000))⟩,
    ⟨149, true, ((mkRat (14817) 100000))⟩,
    ⟨689, true, ((mkRat (99567) 1000000))⟩,
    ⟨789, true, ((mkRat (92343) 500000))⟩,
    ⟨389, true, ((mkRat (14437) 62500))⟩,
    ⟨136, true, ((mkRat (154861) 1000000))⟩,
    ⟨368, true, ((mkRat (123109) 500000))⟩,
    ⟨67, true, ((mkRat (243657) 1000000))⟩,
    ⟨89, true, ((mkRat (227817) 1000000))⟩,
    ⟨389, true, ((mkRat (47343) 200000))⟩,
    ⟨48, true, ((mkRat (18453) 31250))⟩,
    ⟨78, true, ((mkRat (141481) 250000))⟩,
    ⟨148, true, ((mkRat (33417) 100000))⟩,
    ⟨348, true, ((mkRat (5851) 12500))⟩,
    ⟨468, true, ((mkRat (285567) 1000000))⟩,
    ⟨478, true, ((mkRat (185343) 500000))⟩,
    ⟨467, true, ((mkRat (29527) 200000))⟩,
    ⟨678, true, ((mkRat (46647) 200000))⟩,
    ⟨46, true, ((mkRat (76657) 250000))⟩,
    ⟨146, true, ((mkRat (54673) 250000))⟩,
    ⟨236, true, ((mkRat (31029) 200000))⟩,
    ⟨689, true, ((mkRat (99941) 1000000))⟩,
    ⟨789, true, ((mkRat (11617) 62500))⟩,
    ⟨16, true, ((mkRat (80883) 500000))⟩,
    ⟨36, true, ((mkRat (341997) 1000000))⟩,
    ⟨367, true, ((mkRat (20647) 200000))⟩,
    ⟨49, true, ((mkRat (270377) 1000000))⟩,
    ⟨149, true, ((mkRat (29709) 200000))⟩,
    ⟨48, true, ((mkRat (295597) 500000))⟩,
    ⟨78, true, ((mkRat (142473) 250000))⟩,
    ⟨147, true, ((mkRat (459327) 1000000))⟩,
    ⟨148, true, ((mkRat (66909) 200000))⟩,
    ⟨234, true, ((mkRat (68229) 200000))⟩,
    ⟨468, true, ((mkRat (285941) 1000000))⟩,
    ⟨478, true, ((mkRat (11621) 31250))⟩,
    ⟨46, true, ((mkRat (76913) 250000))⟩,
    ⟨37, true, ((mkRat (159441) 1000000))⟩,
    ⟨347, true, ((mkRat (34517) 200000))⟩,
    ⟨134, true, ((mkRat (490001) 1000000))⟩,
    ⟨349, true, ((mkRat (279) 2000))⟩,
    ⟨49, true, ((mkRat (271597) 1000000))⟩,
    ⟨149, true, ((mkRat (74709) 500000))⟩,
    ⟨689, true, ((mkRat (100057) 1000000))⟩,
    ⟨789, true, ((mkRat (186739) 1000000))⟩,
    ⟨136, true, ((mkRat (156159) 1000000))⟩,
    ⟨368, true, ((mkRat (3894) 15625))⟩,
    ⟨67, true, ((mkRat (15281) 62500))⟩,
    ⟨89, true, ((mkRat (114317) 500000))⟩,
    ⟨389, true, ((mkRat (239391) 1000000))⟩,
    ⟨48, true, ((mkRat (593231) 1000000))⟩,
    ⟨78, true, ((mkRat (570731) 1000000))⟩,
    ⟨148, true, ((mkRat (167709) 500000))⟩,
    ⟨348, true, ((mkRat (471891) 1000000))⟩,
    ⟨468, true, ((mkRat (286057) 1000000))⟩,
    ⟨478, true, ((mkRat (372739) 1000000))⟩,
    ⟨467, true, ((mkRat (147889) 1000000))⟩,
    ⟨678, true, ((mkRat (46949) 200000))⟩,
    ⟨46, true, ((mkRat (30839) 100000))⟩,
    ⟨146, true, ((mkRat (219883) 1000000))⟩,
    ⟨236, true, ((mkRat (38921) 250000))⟩,
    ⟨689, true, ((mkRat (100409) 1000000))⟩,
    ⟨789, true, ((mkRat (93763) 500000))⟩,
    ⟨16, true, ((mkRat (20339) 125000))⟩,
    ⟨36, true, ((mkRat (85613) 250000))⟩,
    ⟨367, true, ((mkRat (103493) 1000000))⟩,
    ⟨49, true, ((mkRat (272049) 1000000))⟩,
    ⟨149, true, ((mkRat (74791) 500000))⟩,
    ⟨48, true, ((mkRat (593683) 1000000))⟩,
    ⟨78, true, ((mkRat (572241) 1000000))⟩,
    ⟨147, true, ((mkRat (115193) 250000))⟩,
    ⟨148, true, ((mkRat (167791) 500000))⟩,
    ⟨234, true, ((mkRat (85421) 250000))⟩,
    ⟨468, true, ((mkRat (286409) 1000000))⟩,
    ⟨478, true, ((mkRat (186763) 500000))⟩,
    ⟨37, true, ((mkRat (159719) 1000000))⟩,
    ⟨347, true, ((mkRat (21671) 125000))⟩,
    ⟨134, true, ((mkRat (245909) 500000))⟩,
    ⟨349, true, ((mkRat (70009) 500000))⟩,
    ⟨49, true, ((mkRat (136319) 500000))⟩,
    ⟨149, true, ((mkRat (29977) 200000))⟩,
    ⟨689, true, ((mkRat (50259) 500000))⟩,
    ⟨789, true, ((mkRat (4699) 25000))⟩,
    ⟨46, true, ((mkRat (309079) 1000000))⟩,
    ⟨136, true, ((mkRat (156719) 1000000))⟩,
    ⟨368, true, ((mkRat (125313) 500000))⟩,
    ⟨67, true, ((mkRat (48939) 200000))⟩,
    ⟨89, true, ((mkRat (45803) 200000))⟩,
    ⟨389, true, ((mkRat (24087) 100000))⟩,
    ⟨48, true, ((mkRat (594653) 1000000))⟩,
    ⟨78, true, ((mkRat (14311) 25000))⟩,
    ⟨148, true, ((mkRat (67177) 200000))⟩,
    ⟨348, true, ((mkRat (14809) 31250))⟩,
    ⟨468, true, ((mkRat (143259) 500000))⟩,
    ⟨478, true, ((mkRat (9349) 25000))⟩,
    ⟨467, true, ((mkRat (148127) 1000000))⟩,
    ⟨678, true, ((mkRat (117729) 500000))⟩,
    ⟨46, true, ((mkRat (38649) 125000))⟩,
    ⟨146, true, ((mkRat (220349) 1000000))⟩,
    ⟨236, true, ((mkRat (155871) 1000000))⟩,
    ⟨689, true, ((mkRat (1007) 10000))⟩,
    ⟨789, true, ((mkRat (188313) 1000000))⟩,
    ⟨16, true, ((mkRat (163089) 1000000))⟩,
    ⟨36, true, ((mkRat (342721) 1000000))⟩,
    ⟨367, true, ((mkRat (25899) 250000))⟩,
    ⟨49, true, ((mkRat (136427) 500000))⟩,
    ⟨149, true, ((mkRat (74971) 500000))⟩,
    ⟨48, true, ((mkRat (594869) 1000000))⟩,
    ⟨78, true, ((mkRat (573153) 1000000))⟩,
    ⟨147, true, ((mkRat (115369) 250000))⟩,
    ⟨148, true, ((mkRat (167971) 500000))⟩,
    ⟨234, true, ((mkRat (341871) 1000000))⟩,
    ⟨468, true, ((mkRat (2867) 10000))⟩,
    ⟨478, true, ((mkRat (374313) 1000000))⟩,
    ⟨37, true, ((mkRat (159831) 1000000))⟩,
    ⟨347, true, ((mkRat (86881) 500000))⟩,
    ⟨134, true, ((mkRat (492533) 1000000))⟩,
    ⟨349, true, ((mkRat (70137) 500000))⟩,
    ⟨49, true, ((mkRat (34143) 125000))⟩,
    ⟨149, true, ((mkRat (30017) 200000))⟩,
    ⟨689, true, ((mkRat (100757) 1000000))⟩,
    ⟨789, true, ((mkRat (5891) 31250))⟩,
    ⟨46, true, ((mkRat (154963) 500000))⟩,
    ⟨136, true, ((mkRat (31391) 200000))⟩,
    ⟨368, true, ((mkRat (125643) 500000))⟩,
    ⟨67, true, ((mkRat (122431) 500000))⟩,
    ⟨89, true, ((mkRat (114613) 500000))⟩,
    ⟨389, true, ((mkRat (241553) 1000000))⟩,
    ⟨48, true, ((mkRat (59537) 100000))⟩,
    ⟨78, true, ((mkRat (14333) 25000))⟩,
    ⟨148, true, ((mkRat (67217) 200000))⟩,
    ⟨348, true, ((mkRat (474827) 1000000))⟩,
    ⟨468, true, ((mkRat (286757) 1000000))⟩,
    ⟨478, true, ((mkRat (23407) 62500))⟩,
    ⟨467, true, ((mkRat (148251) 1000000))⟩,
    ⟨678, true, ((mkRat (7369) 31250))⟩,
    ⟨146, true, ((mkRat (220561) 1000000))⟩,
    ⟨236, true, ((mkRat (155961) 1000000))⟩,
    ⟨689, true, ((mkRat (100857) 1000000))⟩,
    ⟨789, true, ((mkRat (94351) 500000))⟩,
    ⟨16, true, ((mkRat (81629) 500000))⟩,
    ⟨36, true, ((mkRat (342841) 1000000))⟩,
    ⟨367, true, ((mkRat (3239) 31250))⟩,
    ⟨49, true, ((mkRat (34157) 125000))⟩,
    ⟨149, true, ((mkRat (4691) 31250))⟩,
    ⟨48, true, ((mkRat (297741) 500000))⟩,
    ⟨78, true, ((mkRat (57367) 100000))⟩,
    ⟨147, true, ((mkRat (115453) 250000))⟩,
    ⟨148, true, ((mkRat (21007) 62500))⟩,
    ⟨234, true, ((mkRat (341961) 1000000))⟩,
    ⟨468, true, ((mkRat (286857) 1000000))⟩,
    ⟨478, true, ((mkRat (187351) 500000))⟩,
    ⟨37, true, ((mkRat (159887) 1000000))⟩,
    ⟨347, true, ((mkRat (173949) 1000000))⟩,
    ⟨134, true, ((mkRat (492871) 1000000))⟩,
    ⟨349, true, ((mkRat (140399) 1000000))⟩,
    ⟨49, true, ((mkRat (273399) 1000000))⟩,
    ⟨149, true, ((mkRat (7509) 50000))⟩,
    ⟨689, true, ((mkRat (12611) 125000))⟩,
    ⟨789, true, ((mkRat (94403) 500000))⟩,
    ⟨46, true, ((mkRat (155163) 500000))⟩,
    ⟨136, true, ((mkRat (31413) 200000))⟩,
    ⟨368, true, ((mkRat (125809) 500000))⟩,
    ⟨67, true, ((mkRat (244949) 1000000))⟩,
    ⟨89, true, ((mkRat (229323) 1000000))⟩,
    ⟨389, true, ((mkRat (241909) 1000000))⟩,
    ⟨48, true, ((mkRat (297861) 500000))⟩,
    ⟨78, true, ((mkRat (573757) 1000000))⟩,
    ⟨148, true, ((mkRat (16809) 50000))⟩,
    ⟨348, true, ((mkRat (118827) 250000))⟩,
    ⟨468, true, ((mkRat (35861) 125000))⟩,
    ⟨478, true, ((mkRat (187403) 500000))⟩,
    ⟨467, true, ((mkRat (74159) 500000))⟩,
    ⟨678, true, ((mkRat (47197) 200000))⟩,
    ⟨146, true, ((mkRat (220659) 1000000))⟩,
    ⟨236, true, ((mkRat (78003) 500000))⟩,
    ⟨689, true, ((mkRat (20187) 200000))⟩,
    ⟨789, true, ((mkRat (94449) 500000))⟩,
    ⟨367, true, ((mkRat (12959) 125000))⟩,
    ⟨49, true, ((mkRat (273453) 1000000))⟩,
    ⟨149, true, ((mkRat (150193) 1000000))⟩,
    ⟨48, true, ((mkRat (9309) 15625))⟩,
    ⟨78, true, ((mkRat (286967) 500000))⟩,
    ⟨147, true, ((mkRat (461977) 1000000))⟩,
    ⟨148, true, ((mkRat (336193) 1000000))⟩,
    ⟨234, true, ((mkRat (171003) 500000))⟩,
    ⟨468, true, ((mkRat (57387) 200000))⟩,
    ⟨478, true, ((mkRat (187449) 500000))⟩,
    ⟨37, true, ((mkRat (159913) 1000000))⟩,
    ⟨347, true, ((mkRat (174043) 1000000))⟩,
    ⟨134, true, ((mkRat (123259) 250000))⟩,
    ⟨349, true, ((mkRat (140461) 1000000))⟩,
    ⟨49, true, ((mkRat (68381) 250000))⟩,
    ⟨149, true, ((mkRat (150227) 1000000))⟩,
    ⟨689, true, ((mkRat (2019) 20000))⟩,
    ⟨789, true, ((mkRat (188949) 1000000))⟩,
    ⟨46, true, ((mkRat (310517) 1000000))⟩,
    ⟨67, true, ((mkRat (48999) 200000))⟩,
    ⟨89, true, ((mkRat (114687) 500000))⟩,
    ⟨389, true, ((mkRat (242083) 1000000))⟩,
    ⟨48, true, ((mkRat (297949) 500000))⟩,
    ⟨78, true, ((mkRat (28699) 50000))⟩,
    ⟨148, true, ((mkRat (336227) 1000000))⟩,
    ⟨348, true, ((mkRat (59443) 125000))⟩,
    ⟨468, true, ((mkRat (5739) 20000))⟩,
    ⟨478, true, ((mkRat (374949) 1000000))⟩,
    ⟨467, true, ((mkRat (2967) 20000))⟩,
    ⟨236, true, ((mkRat (15603) 100000))⟩,
    ⟨789, true, ((mkRat (188997) 1000000))⟩,
    ⟨49, true, ((mkRat (273551) 1000000))⟩,
    ⟨149, true, ((mkRat (150233) 1000000))⟩,
    ⟨48, true, ((mkRat (23837) 40000))⟩,
    ⟨148, true, ((mkRat (336233) 1000000))⟩,
    ⟨234, true, ((mkRat (34203) 100000))⟩,
    ⟨37, true, ((mkRat (159927) 1000000))⟩,
    ⟨347, true, ((mkRat (17409) 100000))⟩,
    ⟨134, true, ((mkRat (493117) 1000000))⟩,
    ⟨349, true, ((mkRat (140491) 1000000))⟩,
    ⟨49, true, ((mkRat (54717) 200000))⟩,
    ⟨89, true, ((mkRat (229399) 1000000))⟩,
    ⟨13, false, ((mkRat (688571) 1000000))⟩,
    ⟨24, false, ((mkRat (838561) 1000000))⟩,
    ⟨38, true, ((mkRat (17203) 25000))⟩,
    ⟨48, true, ((mkRat (37249) 62500))⟩]
theorem ppmp_node_rmppppmmmStage0Records_eq : ppmp_node_rmppppmmmStage0Records = ppmp_node_rmppppmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppppmmmStage0Area0_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area1_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area2_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area3_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area4_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area5_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area6_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area7_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area8_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area9_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area10_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area11_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area12_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area13_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area14_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area15_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area16_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area17_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area18_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area19_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area20_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area21_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area22_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area23_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area24_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (288,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area25_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (300,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area26_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (312,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area27_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (324,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area28_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (336,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area29_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (348,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area30_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (360,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area31_checked :
    ppmp_node_rmppppmmmStage0.area.checkSlice .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records (372,5) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Area_checked :
    ppmp_node_rmppppmmmStage0.area.check .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppppmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 5)] ppmp_node_rmppppmmmStage0Records_eq (by decide +kernel) ppmp_node_rmppppmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppppmmmStage0Area0_checked, ppmp_node_rmppppmmmStage0Area1_checked, ppmp_node_rmppppmmmStage0Area2_checked, ppmp_node_rmppppmmmStage0Area3_checked, ppmp_node_rmppppmmmStage0Area4_checked, ppmp_node_rmppppmmmStage0Area5_checked, ppmp_node_rmppppmmmStage0Area6_checked, ppmp_node_rmppppmmmStage0Area7_checked, ppmp_node_rmppppmmmStage0Area8_checked, ppmp_node_rmppppmmmStage0Area9_checked, ppmp_node_rmppppmmmStage0Area10_checked, ppmp_node_rmppppmmmStage0Area11_checked, ppmp_node_rmppppmmmStage0Area12_checked, ppmp_node_rmppppmmmStage0Area13_checked, ppmp_node_rmppppmmmStage0Area14_checked, ppmp_node_rmppppmmmStage0Area15_checked, ppmp_node_rmppppmmmStage0Area16_checked, ppmp_node_rmppppmmmStage0Area17_checked, ppmp_node_rmppppmmmStage0Area18_checked, ppmp_node_rmppppmmmStage0Area19_checked, ppmp_node_rmppppmmmStage0Area20_checked, ppmp_node_rmppppmmmStage0Area21_checked, ppmp_node_rmppppmmmStage0Area22_checked, ppmp_node_rmppppmmmStage0Area23_checked, ppmp_node_rmppppmmmStage0Area24_checked, ppmp_node_rmppppmmmStage0Area25_checked, ppmp_node_rmppppmmmStage0Area26_checked, ppmp_node_rmppppmmmStage0Area27_checked, ppmp_node_rmppppmmmStage0Area28_checked, ppmp_node_rmppppmmmStage0Area29_checked, ppmp_node_rmppppmmmStage0Area30_checked, ppmp_node_rmppppmmmStage0Area31_checked]

theorem ppmp_node_rmppppmmmStage0Factors0_checked :
    (listSlice ppmp_node_rmppppmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Factors_checked : ppmp_node_rmppppmmmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppppmmmStage0Factors0_checked]

def ppmp_node_rmppppmmmStage0CutData1 : List Cut := (ppmp_node_rmppppmmmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmppppmmmStage0CutBox1 : Box := [((mkRat (83313) 200000), (mkRat (688571) 1000000)), ((mkRat (207681) 500000), (mkRat (838561) 1000000)), ((mkRat (21667) 200000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (371879) 500000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]
theorem ppmp_node_rmppppmmmStage0Cut1_checked : fastRefineBox (ppmp_node_rmppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0CutData1 = some ppmp_node_rmppppmmmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmppppmmmStage0CutData2 : List Cut := (ppmp_node_rmppppmmmStage0.coordinate.updates.drop 5).take 4
def ppmp_node_rmppppmmmStage0CutBox2 : Box := [((mkRat (417021) 1000000), (mkRat (688571) 1000000)), ((mkRat (207681) 500000), (mkRat (808827) 1000000)), ((mkRat (21667) 200000), (mkRat (223901) 1000000)), ((mkRat (67531) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (675763) 1000000), (mkRat (812623) 1000000)), ((mkRat (371879) 500000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]
theorem ppmp_node_rmppppmmmStage0Cut2_checked : fastRefineBox (ppmp_node_rmppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppmmmStage0CutBox1 ppmp_node_rmppppmmmStage0CutData2 = some ppmp_node_rmppppmmmStage0CutBox2 := by
  decide +kernel

theorem ppmp_node_rmppppmmmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0.coordinate.updates = some ppmp_node_rmppppmmmStage0.coordinate.final := by
  let chunks := ppmp_node_rmppppmmmStage0CutData1 ++ (ppmp_node_rmppppmmmStage0CutData2)
  have hUpdates : chunks = ppmp_node_rmppppmmmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmppppmmmStage0CutBox2 = ppmp_node_rmppppmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppmmmStage0Input updates = some ppmp_node_rmppppmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmppppmmmStage0Cut1_checked (ppmp_node_rmppppmmmStage0Cut2_checked)))

theorem ppmp_node_rmppppmmmStage0Coordinate_checked :
    ppmp_node_rmppppmmmStage0.coordinate.check .ppmp ppmp_node_rmppppmmmStage0Input ppmp_node_rmppppmmmStage0Facts3 ppmp_node_rmppppmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmppppmmmStage0Factors_checked ppmp_node_rmppppmmmStage0Cuts_checked

theorem ppmp_node_rmppppmmmStage0_checked : ppmp_node_rmppppmmmStage0.check .ppmp ppmp_node_rmppppmmmStage0Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmppppmmmStage0Signs_checked ppmp_node_rmppppmmmStage0Area_checked (ppmp_node_rmppppmmmStage0Records_eq ▸ ppmp_node_rmppppmmmStage0Coordinate_checked)

theorem ppmp_node_rmppppmmmEnd_checked : ppmp_node_rmppppmmmEnd.check .ppmp [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))] (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply CoordinateLeaf.check_of_parts ppmp_node_rmppppmmmStage0_checked
  decide +kernel

def ppmp_node_rmppppmmm : Branch :=
  .coordinateEnd ppmp_node_rmppppmmmEnd

theorem ppmp_node_rmppppmmm_checked : ppmp_node_rmppppmmm.check .ppmp [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))] (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmppppmmmEnd.check .ppmp [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))] (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmppppmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
