module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmppmmmmm in the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (2390540007) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-16672397493) 62500000000)),
    .box (0, 4, 6) false ((mkRat (-7564721351) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-24998053957) 125000000000)),
    .box (1, 2, 9) true ((mkRat (715081273) 25000000000)),
    .box (2, 7, 9) true ((mkRat (1007794711) 20000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (10687996881) 62500000000))),
    (.floor (0, 1, 3) false, ((mkRat (52317) 125000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (204293) 500000))),
    (.floor (0, 3, 4) true, ((mkRat (118681406527) 125000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 8) false, ((mkRat (276491) 1000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (66406772471) 500000000000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (10439106843) 62500000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (902509) 1000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (236374402549) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (15150568041) 15625000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (11353263959) 15625000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (213261695547) 250000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (313369595459) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (82618919433) 125000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (142041) 200000))),
    (.cap (4, 7, 8) true .box, ((mkRat (25044527079) 50000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [34, 28, 12], ⟨areaIndex (0, 3, 9), false, ((mkRat (379749) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 9), [37, 12, 32], ⟨areaIndex (0, 7, 9), false, ((mkRat (667047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 9, 6, 7, 35], ⟨areaIndex (0, 3, 6), true, ((mkRat (99983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 11, 6, 8, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (706071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 11, 6, 8, 34], ⟨areaIndex (0, 4, 7), true, ((mkRat (724097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 6, 7, 8, 9⟩), [11, 10, 12, 9, 43], ⟨areaIndex (0, 6, 8), true, ((mkRat (109723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 44, 16, 5, 33], ⟨areaIndex (3, 4, 6), true, ((mkRat (5817) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 24, 3, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (146679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [25, 49, 26, 5, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (136671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [29, 2, 17, 46, 36], ⟨areaIndex (1, 4, 7), true, ((mkRat (32097) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [20, 5, 48, 4, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (25689) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [50, 8, 29, 5, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (312163) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [32, 5, 31, 49, 30, 45, 41], ⟨areaIndex (0, 3, 9), true, ((mkRat (334613) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [50, 12, 30, 45, 27, 8, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (122019) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [1, 20, 16, 4, 44, 13, 39], ⟨areaIndex (0, 1, 6), true, ((mkRat (17059) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [53, 5, 34], ⟨areaIndex (0, 4, 8), true, ((mkRat (79029) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [55, 5, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (77993) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [18, 20, 48], ⟨areaIndex (2, 3, 4), true, ((mkRat (15117) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [33, 16, 44, 56, 46, 51, 50], ⟨areaIndex (4, 6, 7), true, ((mkRat (7641) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [34, 28, 12, 54, 2, 15, 17], ⟨areaIndex (1, 4, 9), true, ((mkRat (100281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 2, 4, false⟩, [34, 28, 12, 54, 4, 39, 40], ⟨areaIndex (2, 4, 9), false, ((mkRat (148829) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 60, 9, 52, 5, 49], ⟨areaIndex (0, 3, 6), true, ((mkRat (15269) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [35, 60, 9, 52, 3, 59, 19], ⟨areaIndex (2, 3, 6), true, ((mkRat (56539) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [38, 64, 16, 14, 61, 21, 55], ⟨areaIndex (4, 6, 9), true, ((mkRat (65013) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [39, 48, 20, 64, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (30507) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [20, 23, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (158013) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 11, 49, 57, 34], ⟨areaIndex (0, 4, 7), true, ((mkRat (372971) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 63, 16, 5, 33], ⟨areaIndex (3, 4, 6), true, ((mkRat (120443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 50, 3, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (19103) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [53, 70, 26, 5, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (35961) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [29, 2, 17, 68, 36], ⟨areaIndex (1, 4, 7), true, ((mkRat (8199) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [20, 5, 69, 4, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (208049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [71, 57, 29, 5, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (320087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [71, 58, 30, 5, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (2146) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [74, 5, 34], ⟨areaIndex (0, 4, 8), true, ((mkRat (8101) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [75, 5, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (327297) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [64, 20, 69], ⟨areaIndex (2, 3, 4), true, ((mkRat (326521) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [75, 28, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (20209) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [33, 16, 63, 66, 68, 72, 71], ⟨areaIndex (4, 6, 7), true, ((mkRat (3073) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 80, 9, 73, 5, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (61927) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [35, 80, 9, 73, 3, 78, 19], ⟨areaIndex (2, 3, 6), true, ((mkRat (115397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [38, 82, 16, 14, 61, 67, 75], ⟨areaIndex (4, 6, 9), true, ((mkRat (68897) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [39, 69, 20, 82, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (7651) 50000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [20, 23, 83], ⟨areaIndex (2, 4, 9), true, ((mkRat (161897) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 11, 70, 76, 34], ⟨areaIndex (0, 4, 7), true, ((mkRat (749277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 81, 16, 5, 33], ⟨areaIndex (3, 4, 6), true, ((mkRat (60379) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 71, 3, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (153833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [79, 88, 26, 5, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (145997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [29, 2, 17, 86, 36], ⟨areaIndex (1, 4, 7), true, ((mkRat (131611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [20, 5, 87, 4, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (208243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [89, 77, 30, 5, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (17543) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [79, 5, 34], ⟨areaIndex (0, 4, 8), true, ((mkRat (327297) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [92, 5, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (330297) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [82, 20, 87], ⟨areaIndex (2, 3, 4), true, ((mkRat (65831) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [92, 28, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (40793) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [33, 16, 81, 84, 86, 90, 89], ⟨areaIndex (4, 6, 7), true, ((mkRat (98849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 97, 9, 91, 5, 88], ⟨areaIndex (0, 3, 6), true, ((mkRat (124101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [35, 97, 9, 91, 3, 95, 19], ⟨areaIndex (2, 3, 6), true, ((mkRat (2313) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [38, 99, 16, 14, 61, 85, 92], ⟨areaIndex (4, 6, 9), true, ((mkRat (2178) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [39, 87, 20, 99, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (153057) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [20, 23, 100], ⟨areaIndex (2, 4, 9), true, ((mkRat (20337) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 11, 88, 93, 34], ⟨areaIndex (0, 4, 7), true, ((mkRat (750153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 98, 16, 5, 33], ⟨areaIndex (3, 4, 6), true, ((mkRat (30201) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 89, 3, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (19267) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [96, 105, 26, 5, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (146589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [29, 2, 17, 103, 36], ⟨areaIndex (1, 4, 7), true, ((mkRat (131723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [20, 5, 104, 4, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (13017) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [106, 94, 30, 5, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (70499) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [96, 5, 34], ⟨areaIndex (0, 4, 8), true, ((mkRat (330297) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [109, 5, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (330951) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [99, 20, 104], ⟨areaIndex (2, 3, 4), true, ((mkRat (164727) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [109, 28, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (163499) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [33, 16, 98, 101, 103, 107, 106], ⟨areaIndex (4, 6, 7), true, ((mkRat (19797) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 114, 9, 108, 5, 105], ⟨areaIndex (0, 3, 6), true, ((mkRat (124171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [35, 114, 9, 108, 3, 112, 19], ⟨areaIndex (2, 3, 6), true, ((mkRat (57839) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [38, 116, 16, 14, 61, 102, 109], ⟨areaIndex (4, 6, 9), true, ((mkRat (69863) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [39, 104, 20, 116, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (76531) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [20, 23, 117], ⟨areaIndex (2, 4, 9), true, ((mkRat (162863) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 11, 105, 110, 34], ⟨areaIndex (0, 4, 7), true, ((mkRat (750747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 115, 16, 5, 33], ⟨areaIndex (3, 4, 6), true, ((mkRat (120817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 106, 3, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (154219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [113, 122, 26, 5, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (5869) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [29, 2, 17, 120, 36], ⟨areaIndex (1, 4, 7), true, ((mkRat (131799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [20, 5, 121, 4, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (5207) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [123, 111, 30, 5, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (141143) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [113, 5, 34], ⟨areaIndex (0, 4, 8), true, ((mkRat (330951) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [126, 5, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (41387) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [116, 20, 121], ⟨areaIndex (2, 3, 4), true, ((mkRat (65899) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [126, 28, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (327143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [33, 16, 115, 118, 120, 124, 123], ⟨areaIndex (4, 6, 7), true, ((mkRat (19811) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 131, 9, 125, 5, 122], ⟨areaIndex (0, 3, 6), true, ((mkRat (12419) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [35, 131, 9, 125, 3, 129, 19], ⟨areaIndex (2, 3, 6), true, ((mkRat (57841) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [38, 133, 16, 14, 61, 119, 126], ⟨areaIndex (4, 6, 9), true, ((mkRat (139797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [39, 121, 20, 133, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (19133) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [20, 23, 134], ⟨areaIndex (2, 4, 9), true, ((mkRat (325797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 11, 122, 127, 34], ⟨areaIndex (0, 4, 7), true, ((mkRat (750883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 132, 16, 5, 33], ⟨areaIndex (3, 4, 6), true, ((mkRat (6041) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 123, 3, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (77119) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [130, 139, 26, 5, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (29351) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [29, 2, 17, 137, 36], ⟨areaIndex (1, 4, 7), true, ((mkRat (16477) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [20, 5, 138, 4, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (104141) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [140, 128, 30, 5, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (5647) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [130, 5, 34], ⟨areaIndex (0, 4, 8), true, ((mkRat (41387) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [143, 5, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (41391) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [133, 20, 138], ⟨areaIndex (2, 3, 4), true, ((mkRat (164751) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [143, 28, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (13087) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [33, 16, 132, 135, 137, 141, 140], ⟨areaIndex (4, 6, 7), true, ((mkRat (99071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 148, 9, 142, 5, 139], ⟨areaIndex (0, 3, 6), true, ((mkRat (62097) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [35, 148, 9, 142, 3, 146, 19], ⟨areaIndex (2, 3, 6), true, ((mkRat (115683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [38, 150, 16, 14, 61, 136, 143], ⟨areaIndex (4, 6, 9), true, ((mkRat (34953) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [20, 23, 151], ⟨areaIndex (2, 4, 9), true, ((mkRat (81453) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 11, 139, 144, 34], ⟨areaIndex (0, 4, 7), true, ((mkRat (750913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 149, 16, 5, 33], ⟨areaIndex (3, 4, 6), true, ((mkRat (120821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 140, 3, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (154243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [147, 155, 26, 5, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (73381) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [29, 2, 17, 153, 36], ⟨areaIndex (1, 4, 7), true, ((mkRat (6591) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [156, 145, 30, 5, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (70591) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [147, 5, 34], ⟨areaIndex (0, 4, 8), true, ((mkRat (41391) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [158, 5, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (66227) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [150, 20, 154], ⟨areaIndex (2, 3, 4), true, ((mkRat (10297) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [158, 28, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (163591) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [33, 16, 149, 135, 153, 157, 156], ⟨areaIndex (4, 6, 7), true, ((mkRat (198149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 163, 9, 142, 5, 155], ⟨areaIndex (0, 3, 6), true, ((mkRat (31049) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [38, 150, 16, 14, 61, 152, 158], ⟨areaIndex (4, 6, 9), true, ((mkRat (17477) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [62, 165, 23, 20, 19, 156, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (50699) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [20, 23, 165], ⟨areaIndex (2, 4, 9), true, ((mkRat (40727) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 11, 155, 159, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (366113) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 156, 3, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (38561) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [162, 169, 26, 5, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (146763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [170, 160, 30, 5, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (2206) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [41, 32, 31, 30, 5, 169, 168], ⟨areaIndex (0, 3, 9), true, ((mkRat (409203) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 11 (0, 7, 8) true, [((mkRat (-347) 500), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 19 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 161 (2, 3, 4) true, [((mkRat (20953) 31250), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 26 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 29 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 17 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 166 (3, 6, 7) false, [((mkRat (-50699) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 27 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 31 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 171 (3, 4, 9) false, [((mkRat (-17831) 15625), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 9 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 47 (0, 6, 8) true, [((mkRat (-109723) 1000000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 16 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 20 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 22 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 164 (0, 3, 6) true, [((mkRat (-31049) 250000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 167 (2, 4, 9) false, [((mkRat (-40727) 125000), []), (-1, [1]), (1, [1, 13]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.endpoint 172 (0, 3, 9) true, [((mkRat (-409203) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 23 (2, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 13]), (-1, [6, 13]), (1, [7, 12])]⟩],
    [⟨0, 1, true, ((mkRat (408661) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (27337) 250000))⟩,
    ⟨1, 8, true, ((mkRat (840953) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (840953) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (6542) 15625))⟩,
    ⟨2, 3, true, ((mkRat (51523) 500000))⟩,
    ⟨3, 1, false, ((mkRat (850349) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (418839) 500000))⟩,
    ⟨5, 9, true, ((mkRat (294833) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (813181) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (607117) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (62337) 125000))⟩,
    ⟨7, 0, false, ((mkRat (451213) 500000))⟩,
    ⟨8, 6, false, ((mkRat (99537) 125000))⟩,
    ⟨9, 12, false, ((mkRat (813167) 1000000))⟩,
    ⟨10, 13, false, ((mkRat (869039) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (393451) 1000000))⟩,
    ⟨11, 13, true, ((mkRat (28267) 62500))⟩,
    ⟨12, 7, true, ((mkRat (7343) 50000))⟩,
    ⟨13, 6, true, ((mkRat (182961) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (137191) 200000))⟩,
    ⟨15, 6, true, ((mkRat (146011) 500000))⟩,
    ⟨16, 6, false, ((mkRat (741081) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (4879) 31250))⟩,
    ⟨18, 12, true, ((mkRat (93777) 200000))⟩,
    ⟨19, 2, false, ((mkRat (227553) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (222087) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (81739) 200000))⟩,
    ⟨0, 2, true, ((mkRat (111021) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (105129) 125000))⟩,
    ⟨1, 11, true, ((mkRat (105129) 125000))⟩,
    ⟨2, 0, true, ((mkRat (209377) 500000))⟩,
    ⟨4, 1, false, ((mkRat (41883) 50000))⟩,
    ⟨5, 9, true, ((mkRat (296537) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (812537) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (606761) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (99931) 200000))⟩,
    ⟨7, 0, false, ((mkRat (451143) 500000))⟩,
    ⟨9, 12, false, ((mkRat (406201) 500000))⟩,
    ⟨10, 13, false, ((mkRat (868921) 1000000))⟩,
    ⟨11, 13, true, ((mkRat (227177) 500000))⟩,
    ⟨12, 7, true, ((mkRat (35919) 200000))⟩,
    ⟨14, 7, false, ((mkRat (2449) 4000))⟩,
    ⟨15, 6, true, ((mkRat (314561) 1000000))⟩,
    ⟨16, 6, false, ((mkRat (740149) 1000000))⟩,
    ⟨20, 13, true, ((mkRat (461259) 1000000))⟩,
    ⟨18, 12, true, ((mkRat (234463) 500000))⟩,
    ⟨19, 3, false, ((mkRat (220623) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (421083) 500000))⟩,
    ⟨1, 11, true, ((mkRat (421083) 500000))⟩,
    ⟨2, 0, true, ((mkRat (421533) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (103071) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (74223) 250000))⟩,
    ⟨5, 10, false, ((mkRat (406201) 500000))⟩,
    ⟨6, 9, false, ((mkRat (37917) 62500))⟩,
    ⟨6, 10, true, ((mkRat (12497) 25000))⟩,
    ⟨7, 0, false, ((mkRat (90169) 100000))⟩,
    ⟨9, 12, false, ((mkRat (50773) 62500))⟩,
    ⟨10, 13, false, ((mkRat (868891) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (18639) 100000))⟩,
    ⟨14, 7, false, ((mkRat (596633) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (319349) 1000000))⟩,
    ⟨16, 6, false, ((mkRat (739953) 1000000))⟩,
    ⟨21, 6, false, ((mkRat (36461) 50000))⟩,
    ⟨18, 12, true, ((mkRat (468957) 1000000))⟩,
    ⟨19, 2, false, ((mkRat (227531) 1000000))⟩],
    [((mkRat (421533) 1000000), (mkRat (90169) 100000)), ((mkRat (81739) 200000), (mkRat (41883) 50000)), ((mkRat (111021) 1000000), (mkRat (227531) 1000000)), ((mkRat (103071) 1000000), (mkRat (220623) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (319349) 1000000), (mkRat (36461) 50000)), ((mkRat (18639) 100000), (mkRat (596633) 1000000)), ((mkRat (421083) 500000), 1), ((mkRat (74223) 250000), (mkRat (37917) 62500)), ((mkRat (12497) 25000), (mkRat (406201) 500000)), ((mkRat (421083) 500000), 1), ((mkRat (468957) 1000000), (mkRat (50773) 62500)), ((mkRat (461259) 1000000), (mkRat (868891) 1000000))]⟩⟩

def ppmp_node_rmppmmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1023492209) 50000000000)),
    .box (0, 3, 9) true ((mkRat (-17276256037) 62500000000)),
    .box (0, 4, 6) false ((mkRat (-187718037641) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-277259660907) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-5392240587) 100000000000)),
    .box (1, 6, 8) true ((mkRat (7922862283) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (84089130417) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (44954706267) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (2244241517) 50000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (34455685887) 200000000000))),
    (.floor (0, 1, 3) false, ((mkRat (421533) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (81739) 200000))),
    (.floor (0, 3, 4) true, ((mkRat (949801428187) 1000000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 6) false, ((mkRat (187718037641) 1000000000000))),
    (.floor (0, 4, 8) false, ((mkRat (279257) 1000000))),
    (.floor (0, 4, 9) false, ((mkRat (277259660907) 1000000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (1663961193) 12500000000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (167796242289) 1000000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (90169) 100000))),
    (.cap (0, 3, 8) true .box, ((mkRat (23612570563) 25000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (242349761167) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (362799554107) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (125232917499) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (82605491793) 125000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (124684075187) 250000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [33, 27, 12], ⟨areaIndex (0, 3, 9), false, ((mkRat (758503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 10, 6, 7, 34], ⟨areaIndex (0, 3, 6), true, ((mkRat (13641) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 11, 6, 8, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (17669) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 11, 6, 8, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (72539) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 40, 16, 5, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (118269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 23, 3, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (2293) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [24, 44, 25, 5, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (136871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [28, 2, 17, 42, 35], ⟨areaIndex (1, 4, 7), true, ((mkRat (32183) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [20, 5, 43, 4, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (206807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [45, 8, 28, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (78197) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [45, 9, 29, 5, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (65133) 500000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [31, 5, 30, 44, 29, 41, 38], ⟨areaIndex (0, 3, 9), true, ((mkRat (168133) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [1, 20, 16, 4, 40, 13, 37], ⟨areaIndex (0, 1, 6), true, ((mkRat (138819) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [48, 5, 33], ⟨areaIndex (0, 4, 8), true, ((mkRat (159043) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [49, 5, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (80391) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [18, 20, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (304269) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [49, 27, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (158133) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [32, 16, 40, 51, 42, 46, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (47881) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [33, 27, 12, 50, 2, 15, 17], ⟨areaIndex (1, 4, 9), true, ((mkRat (25091) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 56, 10, 47, 5, 44], ⟨areaIndex (0, 3, 6), true, ((mkRat (122427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [34, 56, 10, 47, 3, 54, 19], ⟨areaIndex (2, 3, 6), true, ((mkRat (28317) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [36, 59, 16, 14, 57, 21, 49], ⟨areaIndex (4, 6, 9), true, ((mkRat (16417) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [37, 43, 20, 59, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (76711) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [20, 22, 60], ⟨areaIndex (2, 4, 9), true, ((mkRat (39667) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 11, 44, 52, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (149463) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 58, 16, 5, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (15093) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 45, 3, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (76463) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [55, 65, 25, 5, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (18091) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [28, 2, 17, 63, 35], ⟨areaIndex (1, 4, 7), true, ((mkRat (65771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [20, 5, 64, 4, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (104169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [66, 52, 28, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (20053) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [66, 53, 29, 5, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (17391) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [69, 5, 33], ⟨areaIndex (0, 4, 8), true, ((mkRat (163073) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [70, 5, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (165213) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [59, 20, 64], ⟨areaIndex (2, 3, 4), true, ((mkRat (81753) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [70, 27, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (40641) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [32, 16, 58, 61, 63, 67, 66], ⟨areaIndex (4, 6, 7), true, ((mkRat (12331) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 75, 10, 68, 5, 65], ⟨areaIndex (0, 3, 6), true, ((mkRat (24797) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [34, 75, 10, 68, 3, 73, 19], ⟨areaIndex (2, 3, 6), true, ((mkRat (2309) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [36, 77, 16, 14, 57, 62, 70], ⟨areaIndex (4, 6, 9), true, ((mkRat (69173) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [37, 64, 20, 77, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (153719) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [20, 22, 78], ⟨areaIndex (2, 4, 9), true, ((mkRat (162173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 11, 65, 71, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (7507) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 76, 16, 5, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (60517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 66, 3, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (9627) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [74, 83, 25, 5, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (9159) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [28, 2, 17, 81, 35], ⟨areaIndex (1, 4, 7), true, ((mkRat (16497) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [20, 5, 82, 4, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (208517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [84, 72, 29, 5, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (14107) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [74, 5, 33], ⟨areaIndex (0, 4, 8), true, ((mkRat (165213) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [87, 5, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (20773) 62500))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [77, 20, 82], ⟨areaIndex (2, 3, 4), true, ((mkRat (82371) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [87, 27, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (32707) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [32, 16, 76, 79, 81, 85, 84], ⟨areaIndex (4, 6, 7), true, ((mkRat (99137) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 92, 10, 86, 5, 83], ⟨areaIndex (0, 3, 6), true, ((mkRat (31063) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [34, 92, 10, 86, 3, 90, 19], ⟨areaIndex (2, 3, 6), true, ((mkRat (115687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [36, 94, 16, 14, 57, 80, 87], ⟨areaIndex (4, 6, 9), true, ((mkRat (34919) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [37, 82, 20, 94, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (76877) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [20, 22, 95], ⟨areaIndex (2, 4, 9), true, ((mkRat (81419) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 11, 83, 88, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (37589) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 93, 16, 5, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (30271) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 84, 3, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (154287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [91, 100, 25, 5, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (146949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [28, 2, 17, 98, 35], ⟨areaIndex (1, 4, 7), true, ((mkRat (26423) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [20, 5, 99, 4, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (52137) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [101, 89, 29, 5, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (70751) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [91, 5, 33], ⟨areaIndex (0, 4, 8), true, ((mkRat (20773) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [104, 5, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (208) 625))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [94, 20, 99], ⟨areaIndex (2, 3, 4), true, ((mkRat (329771) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [104, 27, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (163751) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [32, 16, 93, 96, 98, 102, 101], ⟨areaIndex (4, 6, 7), true, ((mkRat (49639) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 109, 10, 103, 5, 100], ⟨areaIndex (0, 3, 6), true, ((mkRat (124311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [34, 109, 10, 103, 3, 107, 19], ⟨areaIndex (2, 3, 6), true, ((mkRat (57857) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [36, 111, 16, 14, 57, 97, 104], ⟨areaIndex (4, 6, 9), true, ((mkRat (69969) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [37, 99, 20, 111, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (961) 6250))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [20, 22, 112], ⟨areaIndex (2, 4, 9), true, ((mkRat (162969) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 11, 100, 105, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (376093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 110, 16, 5, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (24219) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 101, 3, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (19293) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [108, 117, 25, 5, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (147039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [28, 2, 17, 115, 35], ⟨areaIndex (1, 4, 7), true, ((mkRat (132167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [20, 5, 116, 4, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (41711) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [118, 106, 29, 5, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (141599) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [108, 5, 33], ⟨areaIndex (0, 4, 8), true, ((mkRat (208) 625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [121, 5, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (332897) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [111, 20, 116], ⟨areaIndex (2, 3, 4), true, ((mkRat (329809) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [121, 27, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (327599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [32, 16, 110, 113, 115, 119, 118], ⟨areaIndex (4, 6, 7), true, ((mkRat (198651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 126, 10, 120, 5, 117], ⟨areaIndex (0, 3, 6), true, ((mkRat (4973) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [34, 126, 10, 120, 3, 124, 19], ⟨areaIndex (2, 3, 6), true, ((mkRat (57859) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [36, 128, 16, 14, 57, 114, 121], ⟨areaIndex (4, 6, 9), true, ((mkRat (139991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [37, 116, 20, 128, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (153761) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [20, 22, 129], ⟨areaIndex (2, 4, 9), true, ((mkRat (325991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 11, 117, 122, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (752277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 127, 16, 5, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (121097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 118, 3, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (154357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [125, 134, 25, 5, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (7353) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [28, 2, 17, 132, 35], ⟨areaIndex (1, 4, 7), true, ((mkRat (66089) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [20, 5, 133, 4, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (52139) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [135, 123, 29, 5, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (141621) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [138, 5, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (332919) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [128, 20, 133], ⟨areaIndex (2, 3, 4), true, ((mkRat (65963) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [138, 27, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (327621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [32, 16, 127, 130, 132, 136, 135], ⟨areaIndex (4, 6, 7), true, ((mkRat (12417) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 142, 10, 137, 5, 134], ⟨areaIndex (0, 3, 6), true, ((mkRat (15541) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [34, 142, 10, 137, 3, 140, 19], ⟨areaIndex (2, 3, 6), true, ((mkRat (115719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [36, 144, 16, 14, 57, 131, 138], ⟨areaIndex (4, 6, 9), true, ((mkRat (70001) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [20, 22, 145], ⟨areaIndex (2, 4, 9), true, ((mkRat (163001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 143, 16, 5, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (60549) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 135, 3, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (3859) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [141, 148, 25, 5, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (18383) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [149, 139, 29, 5, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (1133) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [150, 5, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (332923) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [144, 20, 147], ⟨areaIndex (2, 3, 4), true, ((mkRat (329817) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [150, 27, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (2621) 8000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [36, 144, 16, 14, 57, 146, 150], ⟨areaIndex (4, 6, 9), true, ((mkRat (35001) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [20, 22, 154], ⟨areaIndex (2, 4, 9), true, ((mkRat (81501) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [153, 148, 25, 5, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (29413) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [156, 151, 29, 5, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (70813) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [153, 5, 33], ⟨areaIndex (0, 4, 8), true, ((mkRat (332923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [36, 144, 16, 14, 57, 155, 157], ⟨areaIndex (4, 6, 9), true, ((mkRat (28001) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [20, 22, 159], ⟨areaIndex (2, 4, 9), true, ((mkRat (65201) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 11, 148, 158, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (366491) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 5, 156, 3, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (154361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [38, 31, 30, 29, 5, 162, 161], ⟨areaIndex (0, 3, 9), true, ((mkRat (51323) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 11 (0, 7, 8) true, [((mkRat (-347) 500), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 152 (2, 3, 4) true, [((mkRat (670183) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 25 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 28 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 17 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 26 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 30 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 10 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 16 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 20 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 22 (2, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 13]), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 163 (0, 3, 9) true, [((mkRat (-51323) 125000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 160 (2, 4, 9) false, [((mkRat (-65201) 200000), []), (-1, [1]), (1, [1, 13]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (81747) 200000))⟩,
    ⟨1, 8, true, ((mkRat (84241) 100000))⟩,
    ⟨1, 11, true, ((mkRat (84241) 100000))⟩,
    ⟨2, 3, true, ((mkRat (103139) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (418603) 500000))⟩,
    ⟨4, 9, true, ((mkRat (18561) 62500))⟩,
    ⟨4, 10, false, ((mkRat (50773) 62500))⟩,
    ⟨5, 9, false, ((mkRat (75827) 125000))⟩,
    ⟨5, 10, true, ((mkRat (124999) 250000))⟩,
    ⟨6, 0, false, ((mkRat (901593) 1000000))⟩,
    ⟨7, 12, false, ((mkRat (812347) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (108609) 125000))⟩,
    ⟨9, 7, true, ((mkRat (93919) 500000))⟩,
    ⟨10, 7, false, ((mkRat (148333) 250000))⟩,
    ⟨11, 6, true, ((mkRat (64083) 200000))⟩,
    ⟨12, 6, false, ((mkRat (181573) 250000))⟩,
    ⟨13, 13, true, ((mkRat (57831) 125000))⟩,
    ⟨14, 12, true, ((mkRat (14663) 31250))⟩,
    ⟨15, 2, false, ((mkRat (227473) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (408839) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (111083) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (421243) 500000))⟩,
    ⟨1, 11, true, ((mkRat (421243) 500000))⟩,
    ⟨2, 3, true, ((mkRat (2063) 20000))⟩,
    ⟨3, 1, false, ((mkRat (209287) 250000))⟩,
    ⟨4, 9, true, ((mkRat (297081) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (203081) 250000))⟩,
    ⟨5, 9, false, ((mkRat (121317) 200000))⟩,
    ⟨5, 10, true, ((mkRat (250033) 500000))⟩,
    ⟨6, 0, false, ((mkRat (450779) 500000))⟩,
    ⟨7, 12, false, ((mkRat (101539) 125000))⟩,
    ⟨8, 13, false, ((mkRat (434431) 500000))⟩,
    ⟨9, 7, true, ((mkRat (188189) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (148143) 250000))⟩,
    ⟨11, 6, true, ((mkRat (40087) 125000))⟩,
    ⟨12, 6, false, ((mkRat (724733) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (92541) 200000))⟩,
    ⟨14, 12, true, ((mkRat (234621) 500000))⟩,
    ⟨15, 2, false, ((mkRat (227463) 1000000))⟩,
    ⟨15, 3, false, ((mkRat (220569) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (408857) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (2633) 3125))⟩,
    ⟨1, 11, true, ((mkRat (2633) 3125))⟩,
    ⟨2, 0, true, ((mkRat (105409) 250000))⟩,
    ⟨4, 9, true, ((mkRat (297107) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (101539) 125000))⟩,
    ⟨5, 10, true, ((mkRat (6251) 12500))⟩,
    ⟨6, 0, false, ((mkRat (901523) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (188281) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (118471) 200000))⟩,
    ⟨11, 6, true, ((mkRat (320769) 1000000))⟩],
    [((mkRat (105409) 250000), (mkRat (901523) 1000000)), ((mkRat (408857) 1000000), (mkRat (209287) 250000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (320769) 1000000), (mkRat (724733) 1000000)), ((mkRat (188281) 1000000), (mkRat (118471) 200000)), ((mkRat (2633) 3125), 1), ((mkRat (297107) 1000000), (mkRat (121317) 200000)), ((mkRat (6251) 12500), (mkRat (101539) 125000)), ((mkRat (2633) 3125), 1), ((mkRat (234621) 500000), (mkRat (101539) 125000)), ((mkRat (92541) 200000), (mkRat (434431) 500000))]⟩⟩

def ppmp_node_rmppmmmmmStage0Input : Box := [((mkRat (52317) 125000), (mkRat (902509) 1000000)), ((mkRat (204293) 500000), (mkRat (85049) 100000)), ((mkRat (27327) 250000), (mkRat (56893) 250000)), ((mkRat (6439) 62500), (mkRat (111061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182683) 1000000), (mkRat (203299) 250000)), ((mkRat (36703) 250000), (mkRat (343109) 500000)), ((mkRat (105097) 125000), 1), ((mkRat (73681) 250000), (mkRat (151789) 250000)), ((mkRat (498613) 1000000), (mkRat (813229) 1000000)), ((mkRat (105097) 125000), 1), ((mkRat (19651) 50000), (mkRat (203299) 250000)), ((mkRat (451819) 1000000), (mkRat (217263) 250000))]

def ppmp_node_rmppmmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmppmmmmmStage0SignData1 : List SignStep := (ppmp_node_rmppmmmmmStage0.signs.drop 0).take 8
def ppmp_node_rmppmmmmmStage0Facts1 : List SFact := ppmp_node_rmppmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmmStage0Facts0
theorem ppmp_node_rmppmmmmmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts0 ppmp_node_rmppmmmmmStage0SignData1 = some ppmp_node_rmppmmmmmStage0Facts1 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage0SignData2 : List SignStep := (ppmp_node_rmppmmmmmStage0.signs.drop 8).take 8
def ppmp_node_rmppmmmmmStage0Facts2 : List SFact := ppmp_node_rmppmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmmStage0Facts1
theorem ppmp_node_rmppmmmmmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts1 ppmp_node_rmppmmmmmStage0SignData2 = some ppmp_node_rmppmmmmmStage0Facts2 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage0SignData3 : List SignStep := (ppmp_node_rmppmmmmmStage0.signs.drop 16).take 4
def ppmp_node_rmppmmmmmStage0Facts3 : List SFact := ppmp_node_rmppmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmmStage0Facts2
theorem ppmp_node_rmppmmmmmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts2 ppmp_node_rmppmmmmmStage0SignData3 = some ppmp_node_rmppmmmmmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts0 ppmp_node_rmppmmmmmStage0.signs = some ppmp_node_rmppmmmmmStage0Facts3 := by
  let chunks := ppmp_node_rmppmmmmmStage0SignData1 ++ (ppmp_node_rmppmmmmmStage0SignData2 ++ (ppmp_node_rmppmmmmmStage0SignData3))
  have hSteps : chunks = ppmp_node_rmppmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts0 steps = some ppmp_node_rmppmmmmmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmppmmmmmStage0Signs1_checked (replaySigns_compose ppmp_node_rmppmmmmmStage0Signs2_checked (ppmp_node_rmppmmmmmStage0Signs3_checked)))

theorem ppmp_node_rmppmmmmmStage0Seeds0_checked :
    (listSlice ppmp_node_rmppmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Seeds1_checked :
    (listSlice ppmp_node_rmppmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Seeds2_checked :
    (listSlice ppmp_node_rmppmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Seeds3_checked :
    (listSlice ppmp_node_rmppmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Seeds4_checked :
    (listSlice ppmp_node_rmppmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Seeds5_checked :
    (listSlice ppmp_node_rmppmmmmmStage0.area.seeds (40,2)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Seeds_checked : ppmp_node_rmppmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmmmmStage0Seeds0_checked, ppmp_node_rmppmmmmmStage0Seeds1_checked, ppmp_node_rmppmmmmmStage0Seeds2_checked, ppmp_node_rmppmmmmmStage0Seeds3_checked, ppmp_node_rmppmmmmmStage0Seeds4_checked, ppmp_node_rmppmmmmmStage0Seeds5_checked]

def ppmp_node_rmppmmmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (10687996881) 62500000000))⟩,
    ⟨13, true, ((mkRat (52317) 125000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (204293) 500000))⟩,
    ⟨34, true, ((mkRat (118681406527) 125000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (276491) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (66406772471) 500000000000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (10439106843) 62500000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (902509) 1000000))⟩,
    ⟨38, false, ((mkRat (236374402549) 250000000000))⟩,
    ⟨47, false, ((mkRat (15150568041) 15625000000))⟩,
    ⟨48, false, ((mkRat (11353263959) 15625000000))⟩,
    ⟨78, false, ((mkRat (213261695547) 250000000000))⟩,
    ⟨123, false, ((mkRat (313369595459) 500000000000))⟩,
    ⟨234, false, ((mkRat (82618919433) 125000000000))⟩,
    ⟨248, false, ((mkRat (142041) 200000))⟩,
    ⟨478, false, ((mkRat (25044527079) 50000000000))⟩,
    ⟨39, false, ((mkRat (379749) 500000))⟩,
    ⟨79, false, ((mkRat (667047) 1000000))⟩,
    ⟨36, true, ((mkRat (99983) 1000000))⟩,
    ⟨38, true, ((mkRat (706071) 1000000))⟩,
    ⟨47, true, ((mkRat (724097) 1000000))⟩,
    ⟨68, true, ((mkRat (109723) 1000000))⟩,
    ⟨346, true, ((mkRat (5817) 50000))⟩,
    ⟨37, true, ((mkRat (146679) 1000000))⟩,
    ⟨347, true, ((mkRat (136671) 1000000))⟩,
    ⟨147, true, ((mkRat (32097) 250000))⟩,
    ⟨46, true, ((mkRat (25689) 125000))⟩,
    ⟨348, true, ((mkRat (312163) 1000000))⟩,
    ⟨39, true, ((mkRat (334613) 1000000))⟩,
    ⟨349, true, ((mkRat (122019) 1000000))⟩,
    ⟨16, true, ((mkRat (17059) 125000))⟩,
    ⟨48, true, ((mkRat (79029) 250000))⟩,
    ⟨49, true, ((mkRat (77993) 250000))⟩,
    ⟨234, true, ((mkRat (15117) 50000))⟩,
    ⟨467, true, ((mkRat (7641) 40000))⟩,
    ⟨149, true, ((mkRat (100281) 1000000))⟩,
    ⟨249, false, ((mkRat (148829) 250000))⟩,
    ⟨36, true, ((mkRat (15269) 125000))⟩,
    ⟨236, true, ((mkRat (56539) 500000))⟩,
    ⟨469, true, ((mkRat (65013) 500000))⟩,
    ⟨16, true, ((mkRat (30507) 200000))⟩,
    ⟨249, true, ((mkRat (158013) 500000))⟩,
    ⟨47, true, ((mkRat (372971) 500000))⟩,
    ⟨346, true, ((mkRat (120443) 1000000))⟩,
    ⟨37, true, ((mkRat (19103) 125000))⟩,
    ⟨347, true, ((mkRat (35961) 250000))⟩,
    ⟨147, true, ((mkRat (8199) 62500))⟩,
    ⟨46, true, ((mkRat (208049) 1000000))⟩,
    ⟨348, true, ((mkRat (320087) 1000000))⟩,
    ⟨349, true, ((mkRat (2146) 15625))⟩,
    ⟨48, true, ((mkRat (8101) 25000))⟩,
    ⟨49, true, ((mkRat (327297) 1000000))⟩,
    ⟨234, true, ((mkRat (326521) 1000000))⟩,
    ⟨348, true, ((mkRat (20209) 62500))⟩,
    ⟨467, true, ((mkRat (3073) 15625))⟩,
    ⟨36, true, ((mkRat (61927) 500000))⟩,
    ⟨236, true, ((mkRat (115397) 1000000))⟩,
    ⟨469, true, ((mkRat (68897) 500000))⟩,
    ⟨16, true, ((mkRat (7651) 50000))⟩,
    ⟨249, true, ((mkRat (161897) 500000))⟩,
    ⟨47, true, ((mkRat (749277) 1000000))⟩,
    ⟨346, true, ((mkRat (60379) 500000))⟩,
    ⟨37, true, ((mkRat (153833) 1000000))⟩,
    ⟨347, true, ((mkRat (145997) 1000000))⟩,
    ⟨147, true, ((mkRat (131611) 1000000))⟩,
    ⟨46, true, ((mkRat (208243) 1000000))⟩,
    ⟨349, true, ((mkRat (17543) 125000))⟩,
    ⟨48, true, ((mkRat (327297) 1000000))⟩,
    ⟨49, true, ((mkRat (330297) 1000000))⟩,
    ⟨234, true, ((mkRat (65831) 200000))⟩,
    ⟨348, true, ((mkRat (40793) 125000))⟩,
    ⟨467, true, ((mkRat (98849) 500000))⟩,
    ⟨36, true, ((mkRat (124101) 1000000))⟩,
    ⟨236, true, ((mkRat (2313) 20000))⟩,
    ⟨469, true, ((mkRat (2178) 15625))⟩,
    ⟨16, true, ((mkRat (153057) 1000000))⟩,
    ⟨249, true, ((mkRat (20337) 62500))⟩,
    ⟨47, true, ((mkRat (750153) 1000000))⟩,
    ⟨346, true, ((mkRat (30201) 250000))⟩,
    ⟨37, true, ((mkRat (19267) 125000))⟩,
    ⟨347, true, ((mkRat (146589) 1000000))⟩,
    ⟨147, true, ((mkRat (131723) 1000000))⟩,
    ⟨46, true, ((mkRat (13017) 62500))⟩,
    ⟨349, true, ((mkRat (70499) 500000))⟩,
    ⟨48, true, ((mkRat (330297) 1000000))⟩,
    ⟨49, true, ((mkRat (330951) 1000000))⟩,
    ⟨234, true, ((mkRat (164727) 500000))⟩,
    ⟨348, true, ((mkRat (163499) 500000))⟩,
    ⟨467, true, ((mkRat (19797) 100000))⟩,
    ⟨36, true, ((mkRat (124171) 1000000))⟩,
    ⟨236, true, ((mkRat (57839) 500000))⟩,
    ⟨469, true, ((mkRat (69863) 500000))⟩,
    ⟨16, true, ((mkRat (76531) 500000))⟩,
    ⟨249, true, ((mkRat (162863) 500000))⟩,
    ⟨47, true, ((mkRat (750747) 1000000))⟩,
    ⟨346, true, ((mkRat (120817) 1000000))⟩,
    ⟨37, true, ((mkRat (154219) 1000000))⟩,
    ⟨347, true, ((mkRat (5869) 40000))⟩,
    ⟨147, true, ((mkRat (131799) 1000000))⟩,
    ⟨46, true, ((mkRat (5207) 25000))⟩,
    ⟨349, true, ((mkRat (141143) 1000000))⟩,
    ⟨48, true, ((mkRat (330951) 1000000))⟩,
    ⟨49, true, ((mkRat (41387) 125000))⟩,
    ⟨234, true, ((mkRat (65899) 200000))⟩,
    ⟨348, true, ((mkRat (327143) 1000000))⟩,
    ⟨467, true, ((mkRat (19811) 100000))⟩,
    ⟨36, true, ((mkRat (12419) 100000))⟩,
    ⟨236, true, ((mkRat (57841) 500000))⟩,
    ⟨469, true, ((mkRat (139797) 1000000))⟩,
    ⟨16, true, ((mkRat (19133) 125000))⟩,
    ⟨249, true, ((mkRat (325797) 1000000))⟩,
    ⟨47, true, ((mkRat (750883) 1000000))⟩,
    ⟨346, true, ((mkRat (6041) 50000))⟩,
    ⟨37, true, ((mkRat (77119) 500000))⟩,
    ⟨347, true, ((mkRat (29351) 200000))⟩,
    ⟨147, true, ((mkRat (16477) 125000))⟩,
    ⟨46, true, ((mkRat (104141) 500000))⟩,
    ⟨349, true, ((mkRat (5647) 40000))⟩,
    ⟨48, true, ((mkRat (41387) 125000))⟩,
    ⟨49, true, ((mkRat (41391) 125000))⟩,
    ⟨234, true, ((mkRat (164751) 500000))⟩,
    ⟨348, true, ((mkRat (13087) 40000))⟩,
    ⟨467, true, ((mkRat (99071) 500000))⟩,
    ⟨36, true, ((mkRat (62097) 500000))⟩,
    ⟨236, true, ((mkRat (115683) 1000000))⟩,
    ⟨469, true, ((mkRat (34953) 250000))⟩,
    ⟨249, true, ((mkRat (81453) 250000))⟩,
    ⟨47, true, ((mkRat (750913) 1000000))⟩,
    ⟨346, true, ((mkRat (120821) 1000000))⟩,
    ⟨37, true, ((mkRat (154243) 1000000))⟩,
    ⟨347, true, ((mkRat (73381) 500000))⟩,
    ⟨147, true, ((mkRat (6591) 50000))⟩,
    ⟨349, true, ((mkRat (70591) 500000))⟩,
    ⟨48, true, ((mkRat (41391) 125000))⟩,
    ⟨49, true, ((mkRat (66227) 200000))⟩,
    ⟨234, true, ((mkRat (10297) 31250))⟩,
    ⟨348, true, ((mkRat (163591) 500000))⟩,
    ⟨467, true, ((mkRat (198149) 1000000))⟩,
    ⟨36, true, ((mkRat (31049) 250000))⟩,
    ⟨469, true, ((mkRat (17477) 125000))⟩,
    ⟨367, true, ((mkRat (50699) 500000))⟩,
    ⟨249, true, ((mkRat (40727) 125000))⟩,
    ⟨38, true, ((mkRat (366113) 500000))⟩,
    ⟨37, true, ((mkRat (38561) 250000))⟩,
    ⟨347, true, ((mkRat (146763) 1000000))⟩,
    ⟨349, true, ((mkRat (2206) 15625))⟩,
    ⟨39, true, ((mkRat (409203) 1000000))⟩]
theorem ppmp_node_rmppmmmmmStage0Records_eq : ppmp_node_rmppmmmmmStage0Records = ppmp_node_rmppmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppmmmmmStage0Area0_checked :
    ppmp_node_rmppmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 ppmp_node_rmppmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Area1_checked :
    ppmp_node_rmppmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 ppmp_node_rmppmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Area2_checked :
    ppmp_node_rmppmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 ppmp_node_rmppmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Area3_checked :
    ppmp_node_rmppmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 ppmp_node_rmppmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Area4_checked :
    ppmp_node_rmppmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 ppmp_node_rmppmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Area5_checked :
    ppmp_node_rmppmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 ppmp_node_rmppmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Area6_checked :
    ppmp_node_rmppmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 ppmp_node_rmppmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Area7_checked :
    ppmp_node_rmppmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 ppmp_node_rmppmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Area8_checked :
    ppmp_node_rmppmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 ppmp_node_rmppmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Area9_checked :
    ppmp_node_rmppmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 ppmp_node_rmppmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Area10_checked :
    ppmp_node_rmppmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 ppmp_node_rmppmmmmmStage0Records (120,11) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Area_checked :
    ppmp_node_rmppmmmmmStage0.area.check .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 11)] ppmp_node_rmppmmmmmStage0Records_eq (by decide +kernel) ppmp_node_rmppmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmmmmStage0Area0_checked, ppmp_node_rmppmmmmmStage0Area1_checked, ppmp_node_rmppmmmmmStage0Area2_checked, ppmp_node_rmppmmmmmStage0Area3_checked, ppmp_node_rmppmmmmmStage0Area4_checked, ppmp_node_rmppmmmmmStage0Area5_checked, ppmp_node_rmppmmmmmStage0Area6_checked, ppmp_node_rmppmmmmmStage0Area7_checked, ppmp_node_rmppmmmmmStage0Area8_checked, ppmp_node_rmppmmmmmStage0Area9_checked, ppmp_node_rmppmmmmmStage0Area10_checked]

theorem ppmp_node_rmppmmmmmStage0Factors0_checked :
    (listSlice ppmp_node_rmppmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 ppmp_node_rmppmmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Factors1_checked :
    (listSlice ppmp_node_rmppmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 ppmp_node_rmppmmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Factors2_checked :
    (listSlice ppmp_node_rmppmmmmmStage0.coordinate.factors (16,6)).all (CoordinateFactor.check .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 ppmp_node_rmppmmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Factors_checked : ppmp_node_rmppmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 ppmp_node_rmppmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmmmmStage0Factors0_checked, ppmp_node_rmppmmmmmStage0Factors1_checked, ppmp_node_rmppmmmmmStage0Factors2_checked]

def ppmp_node_rmppmmmmmStage0CutData1 : List Cut := (ppmp_node_rmppmmmmmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmppmmmmmStage0CutBox1 : Box := [((mkRat (6542) 15625), (mkRat (902509) 1000000)), ((mkRat (408661) 1000000), (mkRat (85049) 100000)), ((mkRat (27337) 250000), (mkRat (56893) 250000)), ((mkRat (6439) 62500), (mkRat (111061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182683) 1000000), (mkRat (203299) 250000)), ((mkRat (36703) 250000), (mkRat (343109) 500000)), ((mkRat (840953) 1000000), 1), ((mkRat (73681) 250000), (mkRat (151789) 250000)), ((mkRat (498613) 1000000), (mkRat (813229) 1000000)), ((mkRat (840953) 1000000), 1), ((mkRat (19651) 50000), (mkRat (203299) 250000)), ((mkRat (451819) 1000000), (mkRat (217263) 250000))]
theorem ppmp_node_rmppmmmmmStage0Cut1_checked : fastRefineBox (ppmp_node_rmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0CutData1 = some ppmp_node_rmppmmmmmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage0CutData2 : List Cut := (ppmp_node_rmppmmmmmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmppmmmmmStage0CutBox2 : Box := [((mkRat (6542) 15625), (mkRat (902509) 1000000)), ((mkRat (408661) 1000000), (mkRat (418839) 500000)), ((mkRat (27337) 250000), (mkRat (56893) 250000)), ((mkRat (51523) 500000), (mkRat (111061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182683) 1000000), (mkRat (203299) 250000)), ((mkRat (36703) 250000), (mkRat (343109) 500000)), ((mkRat (840953) 1000000), 1), ((mkRat (294833) 1000000), (mkRat (151789) 250000)), ((mkRat (498613) 1000000), (mkRat (813181) 1000000)), ((mkRat (840953) 1000000), 1), ((mkRat (19651) 50000), (mkRat (203299) 250000)), ((mkRat (451819) 1000000), (mkRat (217263) 250000))]
theorem ppmp_node_rmppmmmmmStage0Cut2_checked : fastRefineBox (ppmp_node_rmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage0CutBox1 ppmp_node_rmppmmmmmStage0CutData2 = some ppmp_node_rmppmmmmmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage0CutData3 : List Cut := (ppmp_node_rmppmmmmmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmppmmmmmStage0CutBox3 : Box := [((mkRat (6542) 15625), (mkRat (451213) 500000)), ((mkRat (408661) 1000000), (mkRat (418839) 500000)), ((mkRat (27337) 250000), (mkRat (56893) 250000)), ((mkRat (51523) 500000), (mkRat (111061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182683) 1000000), (mkRat (99537) 125000)), ((mkRat (36703) 250000), (mkRat (343109) 500000)), ((mkRat (840953) 1000000), 1), ((mkRat (294833) 1000000), (mkRat (607117) 1000000)), ((mkRat (62337) 125000), (mkRat (813181) 1000000)), ((mkRat (840953) 1000000), 1), ((mkRat (19651) 50000), (mkRat (813167) 1000000)), ((mkRat (451819) 1000000), (mkRat (217263) 250000))]
theorem ppmp_node_rmppmmmmmStage0Cut3_checked : fastRefineBox (ppmp_node_rmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage0CutBox2 ppmp_node_rmppmmmmmStage0CutData3 = some ppmp_node_rmppmmmmmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage0CutData4 : List Cut := (ppmp_node_rmppmmmmmStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rmppmmmmmStage0CutBox4 : Box := [((mkRat (6542) 15625), (mkRat (451213) 500000)), ((mkRat (408661) 1000000), (mkRat (418839) 500000)), ((mkRat (27337) 250000), (mkRat (56893) 250000)), ((mkRat (51523) 500000), (mkRat (111061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182961) 1000000), (mkRat (99537) 125000)), ((mkRat (7343) 50000), (mkRat (343109) 500000)), ((mkRat (840953) 1000000), 1), ((mkRat (294833) 1000000), (mkRat (607117) 1000000)), ((mkRat (62337) 125000), (mkRat (813181) 1000000)), ((mkRat (840953) 1000000), 1), ((mkRat (393451) 1000000), (mkRat (813167) 1000000)), ((mkRat (28267) 62500), (mkRat (869039) 1000000))]
theorem ppmp_node_rmppmmmmmStage0Cut4_checked : fastRefineBox (ppmp_node_rmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage0CutBox3 ppmp_node_rmppmmmmmStage0CutData4 = some ppmp_node_rmppmmmmmStage0CutBox4 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage0CutData5 : List Cut := (ppmp_node_rmppmmmmmStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rmppmmmmmStage0CutBox5 : Box := [((mkRat (6542) 15625), (mkRat (451213) 500000)), ((mkRat (408661) 1000000), (mkRat (418839) 500000)), ((mkRat (27337) 250000), (mkRat (56893) 250000)), ((mkRat (51523) 500000), (mkRat (111061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146011) 500000), (mkRat (741081) 1000000)), ((mkRat (4879) 31250), (mkRat (137191) 200000)), ((mkRat (840953) 1000000), 1), ((mkRat (294833) 1000000), (mkRat (607117) 1000000)), ((mkRat (62337) 125000), (mkRat (813181) 1000000)), ((mkRat (840953) 1000000), 1), ((mkRat (93777) 200000), (mkRat (813167) 1000000)), ((mkRat (28267) 62500), (mkRat (869039) 1000000))]
theorem ppmp_node_rmppmmmmmStage0Cut5_checked : fastRefineBox (ppmp_node_rmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage0CutBox4 ppmp_node_rmppmmmmmStage0CutData5 = some ppmp_node_rmppmmmmmStage0CutBox5 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage0CutData6 : List Cut := (ppmp_node_rmppmmmmmStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rmppmmmmmStage0CutBox6 : Box := [((mkRat (6542) 15625), (mkRat (451213) 500000)), ((mkRat (81739) 200000), (mkRat (418839) 500000)), ((mkRat (111021) 1000000), (mkRat (227553) 1000000)), ((mkRat (51523) 500000), (mkRat (222087) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146011) 500000), (mkRat (741081) 1000000)), ((mkRat (4879) 31250), (mkRat (137191) 200000)), ((mkRat (105129) 125000), 1), ((mkRat (294833) 1000000), (mkRat (607117) 1000000)), ((mkRat (62337) 125000), (mkRat (813181) 1000000)), ((mkRat (840953) 1000000), 1), ((mkRat (93777) 200000), (mkRat (813167) 1000000)), ((mkRat (28267) 62500), (mkRat (869039) 1000000))]
theorem ppmp_node_rmppmmmmmStage0Cut6_checked : fastRefineBox (ppmp_node_rmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage0CutBox5 ppmp_node_rmppmmmmmStage0CutData6 = some ppmp_node_rmppmmmmmStage0CutBox6 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage0CutData7 : List Cut := (ppmp_node_rmppmmmmmStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rmppmmmmmStage0CutBox7 : Box := [((mkRat (209377) 500000), (mkRat (451213) 500000)), ((mkRat (81739) 200000), (mkRat (41883) 50000)), ((mkRat (111021) 1000000), (mkRat (227553) 1000000)), ((mkRat (51523) 500000), (mkRat (222087) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146011) 500000), (mkRat (741081) 1000000)), ((mkRat (4879) 31250), (mkRat (137191) 200000)), ((mkRat (105129) 125000), 1), ((mkRat (296537) 1000000), (mkRat (607117) 1000000)), ((mkRat (62337) 125000), (mkRat (812537) 1000000)), ((mkRat (105129) 125000), 1), ((mkRat (93777) 200000), (mkRat (813167) 1000000)), ((mkRat (28267) 62500), (mkRat (869039) 1000000))]
theorem ppmp_node_rmppmmmmmStage0Cut7_checked : fastRefineBox (ppmp_node_rmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage0CutBox6 ppmp_node_rmppmmmmmStage0CutData7 = some ppmp_node_rmppmmmmmStage0CutBox7 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage0CutData8 : List Cut := (ppmp_node_rmppmmmmmStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rmppmmmmmStage0CutBox8 : Box := [((mkRat (209377) 500000), (mkRat (451143) 500000)), ((mkRat (81739) 200000), (mkRat (41883) 50000)), ((mkRat (111021) 1000000), (mkRat (227553) 1000000)), ((mkRat (51523) 500000), (mkRat (222087) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146011) 500000), (mkRat (741081) 1000000)), ((mkRat (4879) 31250), (mkRat (137191) 200000)), ((mkRat (105129) 125000), 1), ((mkRat (296537) 1000000), (mkRat (606761) 1000000)), ((mkRat (99931) 200000), (mkRat (812537) 1000000)), ((mkRat (105129) 125000), 1), ((mkRat (93777) 200000), (mkRat (406201) 500000)), ((mkRat (28267) 62500), (mkRat (868921) 1000000))]
theorem ppmp_node_rmppmmmmmStage0Cut8_checked : fastRefineBox (ppmp_node_rmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage0CutBox7 ppmp_node_rmppmmmmmStage0CutData8 = some ppmp_node_rmppmmmmmStage0CutBox8 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage0CutData9 : List Cut := (ppmp_node_rmppmmmmmStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rmppmmmmmStage0CutBox9 : Box := [((mkRat (209377) 500000), (mkRat (451143) 500000)), ((mkRat (81739) 200000), (mkRat (41883) 50000)), ((mkRat (111021) 1000000), (mkRat (227553) 1000000)), ((mkRat (51523) 500000), (mkRat (222087) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (314561) 1000000), (mkRat (740149) 1000000)), ((mkRat (35919) 200000), (mkRat (2449) 4000)), ((mkRat (105129) 125000), 1), ((mkRat (296537) 1000000), (mkRat (606761) 1000000)), ((mkRat (99931) 200000), (mkRat (812537) 1000000)), ((mkRat (105129) 125000), 1), ((mkRat (93777) 200000), (mkRat (406201) 500000)), ((mkRat (227177) 500000), (mkRat (868921) 1000000))]
theorem ppmp_node_rmppmmmmmStage0Cut9_checked : fastRefineBox (ppmp_node_rmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage0CutBox8 ppmp_node_rmppmmmmmStage0CutData9 = some ppmp_node_rmppmmmmmStage0CutBox9 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage0CutData10 : List Cut := (ppmp_node_rmppmmmmmStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rmppmmmmmStage0CutBox10 : Box := [((mkRat (209377) 500000), (mkRat (451143) 500000)), ((mkRat (81739) 200000), (mkRat (41883) 50000)), ((mkRat (111021) 1000000), (mkRat (227553) 1000000)), ((mkRat (51523) 500000), (mkRat (220623) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (314561) 1000000), (mkRat (740149) 1000000)), ((mkRat (35919) 200000), (mkRat (2449) 4000)), ((mkRat (421083) 500000), 1), ((mkRat (296537) 1000000), (mkRat (606761) 1000000)), ((mkRat (99931) 200000), (mkRat (812537) 1000000)), ((mkRat (421083) 500000), 1), ((mkRat (234463) 500000), (mkRat (406201) 500000)), ((mkRat (461259) 1000000), (mkRat (868921) 1000000))]
theorem ppmp_node_rmppmmmmmStage0Cut10_checked : fastRefineBox (ppmp_node_rmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage0CutBox9 ppmp_node_rmppmmmmmStage0CutData10 = some ppmp_node_rmppmmmmmStage0CutBox10 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage0CutData11 : List Cut := (ppmp_node_rmppmmmmmStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rmppmmmmmStage0CutBox11 : Box := [((mkRat (421533) 1000000), (mkRat (451143) 500000)), ((mkRat (81739) 200000), (mkRat (41883) 50000)), ((mkRat (111021) 1000000), (mkRat (227553) 1000000)), ((mkRat (103071) 1000000), (mkRat (220623) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (314561) 1000000), (mkRat (740149) 1000000)), ((mkRat (35919) 200000), (mkRat (2449) 4000)), ((mkRat (421083) 500000), 1), ((mkRat (74223) 250000), (mkRat (37917) 62500)), ((mkRat (99931) 200000), (mkRat (406201) 500000)), ((mkRat (421083) 500000), 1), ((mkRat (234463) 500000), (mkRat (406201) 500000)), ((mkRat (461259) 1000000), (mkRat (868921) 1000000))]
theorem ppmp_node_rmppmmmmmStage0Cut11_checked : fastRefineBox (ppmp_node_rmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage0CutBox10 ppmp_node_rmppmmmmmStage0CutData11 = some ppmp_node_rmppmmmmmStage0CutBox11 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage0CutData12 : List Cut := (ppmp_node_rmppmmmmmStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rmppmmmmmStage0CutBox12 : Box := [((mkRat (421533) 1000000), (mkRat (90169) 100000)), ((mkRat (81739) 200000), (mkRat (41883) 50000)), ((mkRat (111021) 1000000), (mkRat (227553) 1000000)), ((mkRat (103071) 1000000), (mkRat (220623) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (314561) 1000000), (mkRat (740149) 1000000)), ((mkRat (18639) 100000), (mkRat (2449) 4000)), ((mkRat (421083) 500000), 1), ((mkRat (74223) 250000), (mkRat (37917) 62500)), ((mkRat (12497) 25000), (mkRat (406201) 500000)), ((mkRat (421083) 500000), 1), ((mkRat (234463) 500000), (mkRat (50773) 62500)), ((mkRat (461259) 1000000), (mkRat (868891) 1000000))]
theorem ppmp_node_rmppmmmmmStage0Cut12_checked : fastRefineBox (ppmp_node_rmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage0CutBox11 ppmp_node_rmppmmmmmStage0CutData12 = some ppmp_node_rmppmmmmmStage0CutBox12 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage0CutData13 : List Cut := (ppmp_node_rmppmmmmmStage0.coordinate.updates.drop 60).take 5
def ppmp_node_rmppmmmmmStage0CutBox13 : Box := [((mkRat (421533) 1000000), (mkRat (90169) 100000)), ((mkRat (81739) 200000), (mkRat (41883) 50000)), ((mkRat (111021) 1000000), (mkRat (227553) 1000000)), ((mkRat (103071) 1000000), (mkRat (220623) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (319349) 1000000), (mkRat (36461) 50000)), ((mkRat (18639) 100000), (mkRat (596633) 1000000)), ((mkRat (421083) 500000), 1), ((mkRat (74223) 250000), (mkRat (37917) 62500)), ((mkRat (12497) 25000), (mkRat (406201) 500000)), ((mkRat (421083) 500000), 1), ((mkRat (468957) 1000000), (mkRat (50773) 62500)), ((mkRat (461259) 1000000), (mkRat (868891) 1000000))]
theorem ppmp_node_rmppmmmmmStage0Cut13_checked : fastRefineBox (ppmp_node_rmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage0CutBox12 ppmp_node_rmppmmmmmStage0CutData13 = some ppmp_node_rmppmmmmmStage0CutBox13 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage0CutData14 : List Cut := (ppmp_node_rmppmmmmmStage0.coordinate.updates.drop 65).take 1
def ppmp_node_rmppmmmmmStage0CutBox14 : Box := [((mkRat (421533) 1000000), (mkRat (90169) 100000)), ((mkRat (81739) 200000), (mkRat (41883) 50000)), ((mkRat (111021) 1000000), (mkRat (227531) 1000000)), ((mkRat (103071) 1000000), (mkRat (220623) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (319349) 1000000), (mkRat (36461) 50000)), ((mkRat (18639) 100000), (mkRat (596633) 1000000)), ((mkRat (421083) 500000), 1), ((mkRat (74223) 250000), (mkRat (37917) 62500)), ((mkRat (12497) 25000), (mkRat (406201) 500000)), ((mkRat (421083) 500000), 1), ((mkRat (468957) 1000000), (mkRat (50773) 62500)), ((mkRat (461259) 1000000), (mkRat (868891) 1000000))]
theorem ppmp_node_rmppmmmmmStage0Cut14_checked : fastRefineBox (ppmp_node_rmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage0CutBox13 ppmp_node_rmppmmmmmStage0CutData14 = some ppmp_node_rmppmmmmmStage0CutBox14 := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0.coordinate.updates = some ppmp_node_rmppmmmmmStage0.coordinate.final := by
  let chunks := ppmp_node_rmppmmmmmStage0CutData1 ++ (ppmp_node_rmppmmmmmStage0CutData2 ++ (ppmp_node_rmppmmmmmStage0CutData3 ++ (ppmp_node_rmppmmmmmStage0CutData4 ++ (ppmp_node_rmppmmmmmStage0CutData5 ++ (ppmp_node_rmppmmmmmStage0CutData6 ++ (ppmp_node_rmppmmmmmStage0CutData7 ++ (ppmp_node_rmppmmmmmStage0CutData8 ++ (ppmp_node_rmppmmmmmStage0CutData9 ++ (ppmp_node_rmppmmmmmStage0CutData10 ++ (ppmp_node_rmppmmmmmStage0CutData11 ++ (ppmp_node_rmppmmmmmStage0CutData12 ++ (ppmp_node_rmppmmmmmStage0CutData13 ++ (ppmp_node_rmppmmmmmStage0CutData14)))))))))))))
  have hUpdates : chunks = ppmp_node_rmppmmmmmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmppmmmmmStage0CutBox14 = ppmp_node_rmppmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage0Input updates = some ppmp_node_rmppmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmppmmmmmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage0Cut3_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage0Cut4_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage0Cut5_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage0Cut6_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage0Cut7_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage0Cut8_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage0Cut9_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage0Cut10_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage0Cut11_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage0Cut12_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage0Cut13_checked (ppmp_node_rmppmmmmmStage0Cut14_checked)))))))))))))))

theorem ppmp_node_rmppmmmmmStage0Coordinate_checked :
    ppmp_node_rmppmmmmmStage0.coordinate.check .ppmp ppmp_node_rmppmmmmmStage0Input ppmp_node_rmppmmmmmStage0Facts3 ppmp_node_rmppmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmppmmmmmStage0Factors_checked ppmp_node_rmppmmmmmStage0Cuts_checked

theorem ppmp_node_rmppmmmmmStage0_checked : ppmp_node_rmppmmmmmStage0.check .ppmp ppmp_node_rmppmmmmmStage0Input (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmppmmmmmStage0Signs_checked ppmp_node_rmppmmmmmStage0Area_checked (ppmp_node_rmppmmmmmStage0Records_eq ▸ ppmp_node_rmppmmmmmStage0Coordinate_checked)

def ppmp_node_rmppmmmmmStage1Input : Box := [((mkRat (421533) 1000000), (mkRat (90169) 100000)), ((mkRat (81739) 200000), (mkRat (41883) 50000)), ((mkRat (111021) 1000000), (mkRat (227531) 1000000)), ((mkRat (103071) 1000000), (mkRat (220623) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (319349) 1000000), (mkRat (36461) 50000)), ((mkRat (18639) 100000), (mkRat (596633) 1000000)), ((mkRat (421083) 500000), 1), ((mkRat (74223) 250000), (mkRat (37917) 62500)), ((mkRat (12497) 25000), (mkRat (406201) 500000)), ((mkRat (421083) 500000), 1), ((mkRat (468957) 1000000), (mkRat (50773) 62500)), ((mkRat (461259) 1000000), (mkRat (868891) 1000000))]

def ppmp_node_rmppmmmmmStage1Facts0 : List SFact := (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmppmmmmmStage1SignData1 : List SignStep := (ppmp_node_rmppmmmmmStage1.signs.drop 0).take 8
def ppmp_node_rmppmmmmmStage1Facts1 : List SFact := ppmp_node_rmppmmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmmStage1Facts0
theorem ppmp_node_rmppmmmmmStage1Signs1_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts0 ppmp_node_rmppmmmmmStage1SignData1 = some ppmp_node_rmppmmmmmStage1Facts1 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage1SignData2 : List SignStep := (ppmp_node_rmppmmmmmStage1.signs.drop 8).take 8
def ppmp_node_rmppmmmmmStage1Facts2 : List SFact := ppmp_node_rmppmmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmmStage1Facts1
theorem ppmp_node_rmppmmmmmStage1Signs2_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts1 ppmp_node_rmppmmmmmStage1SignData2 = some ppmp_node_rmppmmmmmStage1Facts2 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage1SignData3 : List SignStep := (ppmp_node_rmppmmmmmStage1.signs.drop 16).take 4
def ppmp_node_rmppmmmmmStage1Facts3 : List SFact := ppmp_node_rmppmmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmmStage1Facts2
theorem ppmp_node_rmppmmmmmStage1Signs3_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts2 ppmp_node_rmppmmmmmStage1SignData3 = some ppmp_node_rmppmmmmmStage1Facts3 := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Signs_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts0 ppmp_node_rmppmmmmmStage1.signs = some ppmp_node_rmppmmmmmStage1Facts3 := by
  let chunks := ppmp_node_rmppmmmmmStage1SignData1 ++ (ppmp_node_rmppmmmmmStage1SignData2 ++ (ppmp_node_rmppmmmmmStage1SignData3))
  have hSteps : chunks = ppmp_node_rmppmmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts0 steps = some ppmp_node_rmppmmmmmStage1Facts3)
    hSteps (replaySigns_compose ppmp_node_rmppmmmmmStage1Signs1_checked (replaySigns_compose ppmp_node_rmppmmmmmStage1Signs2_checked (ppmp_node_rmppmmmmmStage1Signs3_checked)))

theorem ppmp_node_rmppmmmmmStage1Seeds0_checked :
    (listSlice ppmp_node_rmppmmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Seeds1_checked :
    (listSlice ppmp_node_rmppmmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Seeds2_checked :
    (listSlice ppmp_node_rmppmmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Seeds3_checked :
    (listSlice ppmp_node_rmppmmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Seeds4_checked :
    (listSlice ppmp_node_rmppmmmmmStage1.area.seeds (32,7)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Seeds_checked : ppmp_node_rmppmmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmmmmStage1Seeds0_checked, ppmp_node_rmppmmmmmStage1Seeds1_checked, ppmp_node_rmppmmmmmStage1Seeds2_checked, ppmp_node_rmppmmmmmStage1Seeds3_checked, ppmp_node_rmppmmmmmStage1Seeds4_checked]

def ppmp_node_rmppmmmmmStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (34455685887) 200000000000))⟩,
    ⟨13, true, ((mkRat (421533) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (81739) 200000))⟩,
    ⟨34, true, ((mkRat (949801428187) 1000000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (187718037641) 1000000000000))⟩,
    ⟨48, true, ((mkRat (279257) 1000000))⟩,
    ⟨49, true, ((mkRat (277259660907) 1000000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (1663961193) 12500000000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (167796242289) 1000000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (90169) 100000))⟩,
    ⟨38, false, ((mkRat (23612570563) 25000000000))⟩,
    ⟨47, false, ((mkRat (242349761167) 250000000000))⟩,
    ⟨48, false, ((mkRat (362799554107) 500000000000))⟩,
    ⟨123, false, ((mkRat (125232917499) 200000000000))⟩,
    ⟨234, false, ((mkRat (82605491793) 125000000000))⟩,
    ⟨478, false, ((mkRat (124684075187) 250000000000))⟩,
    ⟨39, false, ((mkRat (758503) 1000000))⟩,
    ⟨36, true, ((mkRat (13641) 125000))⟩,
    ⟨38, true, ((mkRat (17669) 25000))⟩,
    ⟨47, true, ((mkRat (72539) 100000))⟩,
    ⟨346, true, ((mkRat (118269) 1000000))⟩,
    ⟨37, true, ((mkRat (2293) 15625))⟩,
    ⟨347, true, ((mkRat (136871) 1000000))⟩,
    ⟨147, true, ((mkRat (32183) 250000))⟩,
    ⟨46, true, ((mkRat (206807) 1000000))⟩,
    ⟨348, true, ((mkRat (78197) 250000))⟩,
    ⟨349, true, ((mkRat (65133) 500000))⟩,
    ⟨39, true, ((mkRat (168133) 500000))⟩,
    ⟨16, true, ((mkRat (138819) 1000000))⟩,
    ⟨48, true, ((mkRat (159043) 500000))⟩,
    ⟨49, true, ((mkRat (80391) 250000))⟩,
    ⟨234, true, ((mkRat (304269) 1000000))⟩,
    ⟨348, true, ((mkRat (158133) 500000))⟩,
    ⟨467, true, ((mkRat (47881) 250000))⟩,
    ⟨149, true, ((mkRat (25091) 250000))⟩,
    ⟨36, true, ((mkRat (122427) 1000000))⟩,
    ⟨236, true, ((mkRat (28317) 250000))⟩,
    ⟨469, true, ((mkRat (16417) 125000))⟩,
    ⟨16, true, ((mkRat (76711) 500000))⟩,
    ⟨249, true, ((mkRat (39667) 125000))⟩,
    ⟨47, true, ((mkRat (149463) 200000))⟩,
    ⟨346, true, ((mkRat (15093) 125000))⟩,
    ⟨37, true, ((mkRat (76463) 500000))⟩,
    ⟨347, true, ((mkRat (18091) 125000))⟩,
    ⟨147, true, ((mkRat (65771) 500000))⟩,
    ⟨46, true, ((mkRat (104169) 500000))⟩,
    ⟨348, true, ((mkRat (20053) 62500))⟩,
    ⟨349, true, ((mkRat (17391) 125000))⟩,
    ⟨48, true, ((mkRat (163073) 500000))⟩,
    ⟨49, true, ((mkRat (165213) 500000))⟩,
    ⟨234, true, ((mkRat (81753) 250000))⟩,
    ⟨348, true, ((mkRat (40641) 125000))⟩,
    ⟨467, true, ((mkRat (12331) 62500))⟩,
    ⟨36, true, ((mkRat (24797) 200000))⟩,
    ⟨236, true, ((mkRat (2309) 20000))⟩,
    ⟨469, true, ((mkRat (69173) 500000))⟩,
    ⟨16, true, ((mkRat (153719) 1000000))⟩,
    ⟨249, true, ((mkRat (162173) 500000))⟩,
    ⟨47, true, ((mkRat (7507) 10000))⟩,
    ⟨346, true, ((mkRat (60517) 500000))⟩,
    ⟨37, true, ((mkRat (9627) 62500))⟩,
    ⟨347, true, ((mkRat (9159) 62500))⟩,
    ⟨147, true, ((mkRat (16497) 125000))⟩,
    ⟨46, true, ((mkRat (208517) 1000000))⟩,
    ⟨349, true, ((mkRat (14107) 100000))⟩,
    ⟨48, true, ((mkRat (165213) 500000))⟩,
    ⟨49, true, ((mkRat (20773) 62500))⟩,
    ⟨234, true, ((mkRat (82371) 250000))⟩,
    ⟨348, true, ((mkRat (32707) 100000))⟩,
    ⟨467, true, ((mkRat (99137) 500000))⟩,
    ⟨36, true, ((mkRat (31063) 250000))⟩,
    ⟨236, true, ((mkRat (115687) 1000000))⟩,
    ⟨469, true, ((mkRat (34919) 250000))⟩,
    ⟨16, true, ((mkRat (76877) 500000))⟩,
    ⟨249, true, ((mkRat (81419) 250000))⟩,
    ⟨47, true, ((mkRat (37589) 50000))⟩,
    ⟨346, true, ((mkRat (30271) 250000))⟩,
    ⟨37, true, ((mkRat (154287) 1000000))⟩,
    ⟨347, true, ((mkRat (146949) 1000000))⟩,
    ⟨147, true, ((mkRat (26423) 200000))⟩,
    ⟨46, true, ((mkRat (52137) 250000))⟩,
    ⟨349, true, ((mkRat (70751) 500000))⟩,
    ⟨48, true, ((mkRat (20773) 62500))⟩,
    ⟨49, true, ((mkRat (208) 625))⟩,
    ⟨234, true, ((mkRat (329771) 1000000))⟩,
    ⟨348, true, ((mkRat (163751) 500000))⟩,
    ⟨467, true, ((mkRat (49639) 250000))⟩,
    ⟨36, true, ((mkRat (124311) 1000000))⟩,
    ⟨236, true, ((mkRat (57857) 500000))⟩,
    ⟨469, true, ((mkRat (69969) 500000))⟩,
    ⟨16, true, ((mkRat (961) 6250))⟩,
    ⟨249, true, ((mkRat (162969) 500000))⟩,
    ⟨47, true, ((mkRat (376093) 500000))⟩,
    ⟨346, true, ((mkRat (24219) 200000))⟩,
    ⟨37, true, ((mkRat (19293) 125000))⟩,
    ⟨347, true, ((mkRat (147039) 1000000))⟩,
    ⟨147, true, ((mkRat (132167) 1000000))⟩,
    ⟨46, true, ((mkRat (41711) 200000))⟩,
    ⟨349, true, ((mkRat (141599) 1000000))⟩,
    ⟨48, true, ((mkRat (208) 625))⟩,
    ⟨49, true, ((mkRat (332897) 1000000))⟩,
    ⟨234, true, ((mkRat (329809) 1000000))⟩,
    ⟨348, true, ((mkRat (327599) 1000000))⟩,
    ⟨467, true, ((mkRat (198651) 1000000))⟩,
    ⟨36, true, ((mkRat (4973) 40000))⟩,
    ⟨236, true, ((mkRat (57859) 500000))⟩,
    ⟨469, true, ((mkRat (139991) 1000000))⟩,
    ⟨16, true, ((mkRat (153761) 1000000))⟩,
    ⟨249, true, ((mkRat (325991) 1000000))⟩,
    ⟨47, true, ((mkRat (752277) 1000000))⟩,
    ⟨346, true, ((mkRat (121097) 1000000))⟩,
    ⟨37, true, ((mkRat (154357) 1000000))⟩,
    ⟨347, true, ((mkRat (7353) 50000))⟩,
    ⟨147, true, ((mkRat (66089) 500000))⟩,
    ⟨46, true, ((mkRat (52139) 250000))⟩,
    ⟨349, true, ((mkRat (141621) 1000000))⟩,
    ⟨49, true, ((mkRat (332919) 1000000))⟩,
    ⟨234, true, ((mkRat (65963) 200000))⟩,
    ⟨348, true, ((mkRat (327621) 1000000))⟩,
    ⟨467, true, ((mkRat (12417) 62500))⟩,
    ⟨36, true, ((mkRat (15541) 125000))⟩,
    ⟨236, true, ((mkRat (115719) 1000000))⟩,
    ⟨469, true, ((mkRat (70001) 500000))⟩,
    ⟨249, true, ((mkRat (163001) 500000))⟩,
    ⟨346, true, ((mkRat (60549) 500000))⟩,
    ⟨37, true, ((mkRat (3859) 25000))⟩,
    ⟨347, true, ((mkRat (18383) 125000))⟩,
    ⟨349, true, ((mkRat (1133) 8000))⟩,
    ⟨49, true, ((mkRat (332923) 1000000))⟩,
    ⟨234, true, ((mkRat (329817) 1000000))⟩,
    ⟨348, true, ((mkRat (2621) 8000))⟩,
    ⟨469, true, ((mkRat (35001) 250000))⟩,
    ⟨249, true, ((mkRat (81501) 250000))⟩,
    ⟨347, true, ((mkRat (29413) 200000))⟩,
    ⟨349, true, ((mkRat (70813) 500000))⟩,
    ⟨48, true, ((mkRat (332923) 1000000))⟩,
    ⟨469, true, ((mkRat (28001) 200000))⟩,
    ⟨249, true, ((mkRat (65201) 200000))⟩,
    ⟨38, true, ((mkRat (366491) 500000))⟩,
    ⟨37, true, ((mkRat (154361) 1000000))⟩,
    ⟨39, true, ((mkRat (51323) 125000))⟩]
theorem ppmp_node_rmppmmmmmStage1Records_eq : ppmp_node_rmppmmmmmStage1Records = ppmp_node_rmppmmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppmmmmmStage1Area0_checked :
    ppmp_node_rmppmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 ppmp_node_rmppmmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Area1_checked :
    ppmp_node_rmppmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 ppmp_node_rmppmmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Area2_checked :
    ppmp_node_rmppmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 ppmp_node_rmppmmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Area3_checked :
    ppmp_node_rmppmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 ppmp_node_rmppmmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Area4_checked :
    ppmp_node_rmppmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 ppmp_node_rmppmmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Area5_checked :
    ppmp_node_rmppmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 ppmp_node_rmppmmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Area6_checked :
    ppmp_node_rmppmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 ppmp_node_rmppmmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Area7_checked :
    ppmp_node_rmppmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 ppmp_node_rmppmmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Area8_checked :
    ppmp_node_rmppmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 ppmp_node_rmppmmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Area9_checked :
    ppmp_node_rmppmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 ppmp_node_rmppmmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Area10_checked :
    ppmp_node_rmppmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 ppmp_node_rmppmmmmmStage1Records (120,5) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Area_checked :
    ppmp_node_rmppmmmmmStage1.area.check .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppmmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 5)] ppmp_node_rmppmmmmmStage1Records_eq (by decide +kernel) ppmp_node_rmppmmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmmmmStage1Area0_checked, ppmp_node_rmppmmmmmStage1Area1_checked, ppmp_node_rmppmmmmmStage1Area2_checked, ppmp_node_rmppmmmmmStage1Area3_checked, ppmp_node_rmppmmmmmStage1Area4_checked, ppmp_node_rmppmmmmmStage1Area5_checked, ppmp_node_rmppmmmmmStage1Area6_checked, ppmp_node_rmppmmmmmStage1Area7_checked, ppmp_node_rmppmmmmmStage1Area8_checked, ppmp_node_rmppmmmmmStage1Area9_checked, ppmp_node_rmppmmmmmStage1Area10_checked]

theorem ppmp_node_rmppmmmmmStage1Factors0_checked :
    (listSlice ppmp_node_rmppmmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 ppmp_node_rmppmmmmmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Factors1_checked :
    (listSlice ppmp_node_rmppmmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 ppmp_node_rmppmmmmmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Factors_checked : ppmp_node_rmppmmmmmStage1.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 ppmp_node_rmppmmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmmmmStage1Factors0_checked, ppmp_node_rmppmmmmmStage1Factors1_checked]

def ppmp_node_rmppmmmmmStage1CutData1 : List Cut := (ppmp_node_rmppmmmmmStage1.coordinate.updates.drop 0).take 5
def ppmp_node_rmppmmmmmStage1CutBox1 : Box := [((mkRat (421533) 1000000), (mkRat (90169) 100000)), ((mkRat (81747) 200000), (mkRat (418603) 500000)), ((mkRat (111021) 1000000), (mkRat (227531) 1000000)), ((mkRat (103139) 1000000), (mkRat (220623) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (319349) 1000000), (mkRat (36461) 50000)), ((mkRat (18639) 100000), (mkRat (596633) 1000000)), ((mkRat (84241) 100000), 1), ((mkRat (74223) 250000), (mkRat (37917) 62500)), ((mkRat (12497) 25000), (mkRat (406201) 500000)), ((mkRat (84241) 100000), 1), ((mkRat (468957) 1000000), (mkRat (50773) 62500)), ((mkRat (461259) 1000000), (mkRat (868891) 1000000))]
theorem ppmp_node_rmppmmmmmStage1Cut1_checked : fastRefineBox (ppmp_node_rmppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1CutData1 = some ppmp_node_rmppmmmmmStage1CutBox1 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage1CutData2 : List Cut := (ppmp_node_rmppmmmmmStage1.coordinate.updates.drop 5).take 5
def ppmp_node_rmppmmmmmStage1CutBox2 : Box := [((mkRat (421533) 1000000), (mkRat (901593) 1000000)), ((mkRat (81747) 200000), (mkRat (418603) 500000)), ((mkRat (111021) 1000000), (mkRat (227531) 1000000)), ((mkRat (103139) 1000000), (mkRat (220623) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (319349) 1000000), (mkRat (36461) 50000)), ((mkRat (18639) 100000), (mkRat (596633) 1000000)), ((mkRat (84241) 100000), 1), ((mkRat (18561) 62500), (mkRat (75827) 125000)), ((mkRat (124999) 250000), (mkRat (50773) 62500)), ((mkRat (84241) 100000), 1), ((mkRat (468957) 1000000), (mkRat (50773) 62500)), ((mkRat (461259) 1000000), (mkRat (868891) 1000000))]
theorem ppmp_node_rmppmmmmmStage1Cut2_checked : fastRefineBox (ppmp_node_rmppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage1CutBox1 ppmp_node_rmppmmmmmStage1CutData2 = some ppmp_node_rmppmmmmmStage1CutBox2 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage1CutData3 : List Cut := (ppmp_node_rmppmmmmmStage1.coordinate.updates.drop 10).take 5
def ppmp_node_rmppmmmmmStage1CutBox3 : Box := [((mkRat (421533) 1000000), (mkRat (901593) 1000000)), ((mkRat (81747) 200000), (mkRat (418603) 500000)), ((mkRat (111021) 1000000), (mkRat (227531) 1000000)), ((mkRat (103139) 1000000), (mkRat (220623) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (64083) 200000), (mkRat (36461) 50000)), ((mkRat (93919) 500000), (mkRat (148333) 250000)), ((mkRat (84241) 100000), 1), ((mkRat (18561) 62500), (mkRat (75827) 125000)), ((mkRat (124999) 250000), (mkRat (50773) 62500)), ((mkRat (84241) 100000), 1), ((mkRat (468957) 1000000), (mkRat (812347) 1000000)), ((mkRat (461259) 1000000), (mkRat (108609) 125000))]
theorem ppmp_node_rmppmmmmmStage1Cut3_checked : fastRefineBox (ppmp_node_rmppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage1CutBox2 ppmp_node_rmppmmmmmStage1CutData3 = some ppmp_node_rmppmmmmmStage1CutBox3 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage1CutData4 : List Cut := (ppmp_node_rmppmmmmmStage1.coordinate.updates.drop 15).take 5
def ppmp_node_rmppmmmmmStage1CutBox4 : Box := [((mkRat (421533) 1000000), (mkRat (901593) 1000000)), ((mkRat (408839) 1000000), (mkRat (418603) 500000)), ((mkRat (111021) 1000000), (mkRat (227473) 1000000)), ((mkRat (103139) 1000000), (mkRat (220623) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (64083) 200000), (mkRat (181573) 250000)), ((mkRat (93919) 500000), (mkRat (148333) 250000)), ((mkRat (84241) 100000), 1), ((mkRat (18561) 62500), (mkRat (75827) 125000)), ((mkRat (124999) 250000), (mkRat (50773) 62500)), ((mkRat (84241) 100000), 1), ((mkRat (14663) 31250), (mkRat (812347) 1000000)), ((mkRat (57831) 125000), (mkRat (108609) 125000))]
theorem ppmp_node_rmppmmmmmStage1Cut4_checked : fastRefineBox (ppmp_node_rmppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage1CutBox3 ppmp_node_rmppmmmmmStage1CutData4 = some ppmp_node_rmppmmmmmStage1CutBox4 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage1CutData5 : List Cut := (ppmp_node_rmppmmmmmStage1.coordinate.updates.drop 20).take 5
def ppmp_node_rmppmmmmmStage1CutBox5 : Box := [((mkRat (421533) 1000000), (mkRat (901593) 1000000)), ((mkRat (408839) 1000000), (mkRat (209287) 250000)), ((mkRat (111083) 1000000), (mkRat (227473) 1000000)), ((mkRat (2063) 20000), (mkRat (220623) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (64083) 200000), (mkRat (181573) 250000)), ((mkRat (93919) 500000), (mkRat (148333) 250000)), ((mkRat (421243) 500000), 1), ((mkRat (18561) 62500), (mkRat (75827) 125000)), ((mkRat (124999) 250000), (mkRat (50773) 62500)), ((mkRat (421243) 500000), 1), ((mkRat (14663) 31250), (mkRat (812347) 1000000)), ((mkRat (57831) 125000), (mkRat (108609) 125000))]
theorem ppmp_node_rmppmmmmmStage1Cut5_checked : fastRefineBox (ppmp_node_rmppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage1CutBox4 ppmp_node_rmppmmmmmStage1CutData5 = some ppmp_node_rmppmmmmmStage1CutBox5 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage1CutData6 : List Cut := (ppmp_node_rmppmmmmmStage1.coordinate.updates.drop 25).take 5
def ppmp_node_rmppmmmmmStage1CutBox6 : Box := [((mkRat (421533) 1000000), (mkRat (450779) 500000)), ((mkRat (408839) 1000000), (mkRat (209287) 250000)), ((mkRat (111083) 1000000), (mkRat (227473) 1000000)), ((mkRat (2063) 20000), (mkRat (220623) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (64083) 200000), (mkRat (181573) 250000)), ((mkRat (93919) 500000), (mkRat (148333) 250000)), ((mkRat (421243) 500000), 1), ((mkRat (297081) 1000000), (mkRat (121317) 200000)), ((mkRat (250033) 500000), (mkRat (203081) 250000)), ((mkRat (421243) 500000), 1), ((mkRat (14663) 31250), (mkRat (812347) 1000000)), ((mkRat (57831) 125000), (mkRat (108609) 125000))]
theorem ppmp_node_rmppmmmmmStage1Cut6_checked : fastRefineBox (ppmp_node_rmppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage1CutBox5 ppmp_node_rmppmmmmmStage1CutData6 = some ppmp_node_rmppmmmmmStage1CutBox6 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage1CutData7 : List Cut := (ppmp_node_rmppmmmmmStage1.coordinate.updates.drop 30).take 5
def ppmp_node_rmppmmmmmStage1CutBox7 : Box := [((mkRat (421533) 1000000), (mkRat (450779) 500000)), ((mkRat (408839) 1000000), (mkRat (209287) 250000)), ((mkRat (111083) 1000000), (mkRat (227473) 1000000)), ((mkRat (2063) 20000), (mkRat (220623) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (40087) 125000), (mkRat (181573) 250000)), ((mkRat (188189) 1000000), (mkRat (148143) 250000)), ((mkRat (421243) 500000), 1), ((mkRat (297081) 1000000), (mkRat (121317) 200000)), ((mkRat (250033) 500000), (mkRat (203081) 250000)), ((mkRat (421243) 500000), 1), ((mkRat (14663) 31250), (mkRat (101539) 125000)), ((mkRat (57831) 125000), (mkRat (434431) 500000))]
theorem ppmp_node_rmppmmmmmStage1Cut7_checked : fastRefineBox (ppmp_node_rmppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage1CutBox6 ppmp_node_rmppmmmmmStage1CutData7 = some ppmp_node_rmppmmmmmStage1CutBox7 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage1CutData8 : List Cut := (ppmp_node_rmppmmmmmStage1.coordinate.updates.drop 35).take 5
def ppmp_node_rmppmmmmmStage1CutBox8 : Box := [((mkRat (421533) 1000000), (mkRat (450779) 500000)), ((mkRat (408839) 1000000), (mkRat (209287) 250000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (40087) 125000), (mkRat (724733) 1000000)), ((mkRat (188189) 1000000), (mkRat (148143) 250000)), ((mkRat (421243) 500000), 1), ((mkRat (297081) 1000000), (mkRat (121317) 200000)), ((mkRat (250033) 500000), (mkRat (203081) 250000)), ((mkRat (421243) 500000), 1), ((mkRat (234621) 500000), (mkRat (101539) 125000)), ((mkRat (92541) 200000), (mkRat (434431) 500000))]
theorem ppmp_node_rmppmmmmmStage1Cut8_checked : fastRefineBox (ppmp_node_rmppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage1CutBox7 ppmp_node_rmppmmmmmStage1CutData8 = some ppmp_node_rmppmmmmmStage1CutBox8 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage1CutData9 : List Cut := (ppmp_node_rmppmmmmmStage1.coordinate.updates.drop 40).take 5
def ppmp_node_rmppmmmmmStage1CutBox9 : Box := [((mkRat (105409) 250000), (mkRat (450779) 500000)), ((mkRat (408857) 1000000), (mkRat (209287) 250000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (40087) 125000), (mkRat (724733) 1000000)), ((mkRat (188189) 1000000), (mkRat (148143) 250000)), ((mkRat (2633) 3125), 1), ((mkRat (297107) 1000000), (mkRat (121317) 200000)), ((mkRat (250033) 500000), (mkRat (203081) 250000)), ((mkRat (2633) 3125), 1), ((mkRat (234621) 500000), (mkRat (101539) 125000)), ((mkRat (92541) 200000), (mkRat (434431) 500000))]
theorem ppmp_node_rmppmmmmmStage1Cut9_checked : fastRefineBox (ppmp_node_rmppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage1CutBox8 ppmp_node_rmppmmmmmStage1CutData9 = some ppmp_node_rmppmmmmmStage1CutBox9 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage1CutData10 : List Cut := (ppmp_node_rmppmmmmmStage1.coordinate.updates.drop 45).take 5
def ppmp_node_rmppmmmmmStage1CutBox10 : Box := [((mkRat (105409) 250000), (mkRat (901523) 1000000)), ((mkRat (408857) 1000000), (mkRat (209287) 250000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (40087) 125000), (mkRat (724733) 1000000)), ((mkRat (188281) 1000000), (mkRat (118471) 200000)), ((mkRat (2633) 3125), 1), ((mkRat (297107) 1000000), (mkRat (121317) 200000)), ((mkRat (6251) 12500), (mkRat (101539) 125000)), ((mkRat (2633) 3125), 1), ((mkRat (234621) 500000), (mkRat (101539) 125000)), ((mkRat (92541) 200000), (mkRat (434431) 500000))]
theorem ppmp_node_rmppmmmmmStage1Cut10_checked : fastRefineBox (ppmp_node_rmppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage1CutBox9 ppmp_node_rmppmmmmmStage1CutData10 = some ppmp_node_rmppmmmmmStage1CutBox10 := by
  decide +kernel

def ppmp_node_rmppmmmmmStage1CutData11 : List Cut := (ppmp_node_rmppmmmmmStage1.coordinate.updates.drop 50).take 1
def ppmp_node_rmppmmmmmStage1CutBox11 : Box := [((mkRat (105409) 250000), (mkRat (901523) 1000000)), ((mkRat (408857) 1000000), (mkRat (209287) 250000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (320769) 1000000), (mkRat (724733) 1000000)), ((mkRat (188281) 1000000), (mkRat (118471) 200000)), ((mkRat (2633) 3125), 1), ((mkRat (297107) 1000000), (mkRat (121317) 200000)), ((mkRat (6251) 12500), (mkRat (101539) 125000)), ((mkRat (2633) 3125), 1), ((mkRat (234621) 500000), (mkRat (101539) 125000)), ((mkRat (92541) 200000), (mkRat (434431) 500000))]
theorem ppmp_node_rmppmmmmmStage1Cut11_checked : fastRefineBox (ppmp_node_rmppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage1CutBox10 ppmp_node_rmppmmmmmStage1CutData11 = some ppmp_node_rmppmmmmmStage1CutBox11 := by
  decide +kernel

theorem ppmp_node_rmppmmmmmStage1Cuts_checked :
    fastRefineBox (ppmp_node_rmppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1.coordinate.updates = some ppmp_node_rmppmmmmmStage1.coordinate.final := by
  let chunks := ppmp_node_rmppmmmmmStage1CutData1 ++ (ppmp_node_rmppmmmmmStage1CutData2 ++ (ppmp_node_rmppmmmmmStage1CutData3 ++ (ppmp_node_rmppmmmmmStage1CutData4 ++ (ppmp_node_rmppmmmmmStage1CutData5 ++ (ppmp_node_rmppmmmmmStage1CutData6 ++ (ppmp_node_rmppmmmmmStage1CutData7 ++ (ppmp_node_rmppmmmmmStage1CutData8 ++ (ppmp_node_rmppmmmmmStage1CutData9 ++ (ppmp_node_rmppmmmmmStage1CutData10 ++ (ppmp_node_rmppmmmmmStage1CutData11))))))))))
  have hUpdates : chunks = ppmp_node_rmppmmmmmStage1.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmppmmmmmStage1CutBox11 = ppmp_node_rmppmmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage1Input updates = some ppmp_node_rmppmmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmppmmmmmStage1Cut1_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage1Cut2_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage1Cut3_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage1Cut4_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage1Cut5_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage1Cut6_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage1Cut7_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage1Cut8_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage1Cut9_checked (fastRefineBox_compose ppmp_node_rmppmmmmmStage1Cut10_checked (ppmp_node_rmppmmmmmStage1Cut11_checked))))))))))))

theorem ppmp_node_rmppmmmmmStage1Coordinate_checked :
    ppmp_node_rmppmmmmmStage1.coordinate.check .ppmp ppmp_node_rmppmmmmmStage1Input ppmp_node_rmppmmmmmStage1Facts3 ppmp_node_rmppmmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmppmmmmmStage1Factors_checked ppmp_node_rmppmmmmmStage1Cuts_checked

theorem ppmp_node_rmppmmmmmStage1_checked : ppmp_node_rmppmmmmmStage1.check .ppmp ppmp_node_rmppmmmmmStage1Input (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmppmmmmmStage1Signs_checked ppmp_node_rmppmmmmmStage1Area_checked (ppmp_node_rmppmmmmmStage1Records_eq ▸ ppmp_node_rmppmmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
