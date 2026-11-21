module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmmpp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmmppStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-27939484191) 226750000000)),
    .box (0, 3, 9) true ((mkRat (-2685384747) 22675000000)),
    .box (0, 4, 6) false ((mkRat (-29166892667) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-1388115507) 500000000000)),
    .box (1, 5, 8) true ((mkRat (20586957047) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-4659973621) 500000000000)),
    .box (4, 5, 7) true ((mkRat (1618880051) 100000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 1, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (67278540867) 100000000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .mesh (0, 4, 7, 9, 5, 6) true],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (95263989729) 113375000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (37353460777) 250000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (198479) 500000))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 2, 4) true .box, ((mkRat (918711) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247646449) 250000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (47990549) 50000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (205455981) 250000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (67278540867) 100000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [36, 19, 5], ⟨areaIndex (0, 3, 5), false, ((mkRat (309293) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [5, 2, 1, 9, 37], ⟨areaIndex (0, 1, 5), true, ((mkRat (94277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [29, 1, 14, 6, 38], ⟨areaIndex (1, 4, 7), true, ((mkRat (103657) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [12, 5, 17, 1, 13, 4, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (109597) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 7), [1, 30, 42, 8, 6, 16, 34], ⟨areaIndex (4, 5, 6), true, ((mkRat (23707) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 5), [0, 30, 43, 11, 41, 23, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (33747) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [45, 34, 11], ⟨areaIndex (0, 1, 6), false, ((mkRat (193003) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [44, 5, 8], ⟨areaIndex (0, 4, 6), true, ((mkRat (70207) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [46, 16, 8, 41, 7, 15, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (57703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [37, 27, 11, 47, 33, 34], ⟨areaIndex (0, 1, 6), false, ((mkRat (650887) 1000000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [5], ⟨areaIndex (0, 4, 7), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [37], ⟨areaIndex (0, 4, 5), false, ((mkRat (229389) 1000000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 3), [], ⟨areaIndex (5, 6, 9), false, ((mkRat (93) 625))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [48, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (150703) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 9⟩), [21, 32, 24, 30, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (93) 800))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [21, 54, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (1209) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [49, 16, 8, 41, 53, 15, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (122777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [39, 30, 54, 21, 4, 5, 50], ⟨areaIndex (0, 4, 6), true, ((mkRat (297261) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [56, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (308777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [49, 16, 8, 41, 58, 15, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (12383) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [59, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (30983) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [49, 16, 8, 41, 60, 15, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (123981) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [61, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (309981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [49, 16, 8, 41, 62, 15, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (62001) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [63, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (155001) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [49, 16, 8, 41, 64, 15, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (24801) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [65, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (62001) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [49, 16, 8, 41, 66, 15, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (62003) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [67, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (155003) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 50 (0, 4, 7) false, [((mkRat (-411711) 500000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 18 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 13 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 55 (3, 5, 7) false, [((mkRat (-1209) 4000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 54 (3, 6, 7) false, [((mkRat (-93) 800), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 21 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 51 (0, 4, 5) false, [((mkRat (229389) 1000000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 9 (0, 5, 7) false, [((mkRat (-279) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 57 (0, 4, 6) false, [((mkRat (-297261) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 27 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 22 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [((mkRat (-365211) 500000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [8])]⟩,
    ⟨.top .extremeSum, [((mkRat (-17029) 10000), []), (1, [8]), (1, [11])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 20 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 26 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 5 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 68 (0, 4, 9) false, [((mkRat (-155003) 500000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 31 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 25 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩],
    [⟨0, 8, true, ((mkRat (863611) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (114793) 125000))⟩,
    ⟨2, 4, false, ((mkRat (259973) 500000))⟩,
    ⟨3, 9, true, ((mkRat (446233) 1000000))⟩,
    ⟨4, 6, false, ((mkRat (53039) 62500))⟩,
    ⟨5, 7, true, ((mkRat (247353) 1000000))⟩,
    ⟨6, 4, false, ((mkRat (254831) 500000))⟩,
    ⟨7, 5, true, ((mkRat (334299) 1000000))⟩,
    ⟨8, 6, true, ((mkRat (40033) 125000))⟩,
    ⟨9, 7, false, ((mkRat (131923) 200000))⟩,
    ⟨10, 13, true, ((mkRat (460073) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (702197) 1000000))⟩,
    ⟨12, 4, false, ((mkRat (74237) 200000))⟩,
    ⟨13, 11, true, ((mkRat (7029) 10000))⟩,
    ⟨14, 11, true, ((mkRat (353411) 500000))⟩,
    ⟨15, 2, true, ((mkRat (101269) 1000000))⟩,
    ⟨0, 3, false, ((mkRat (395709) 1000000))⟩,
    ⟨0, 8, true, ((mkRat (864921) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (458607) 500000))⟩,
    ⟨16, 10, true, ((mkRat (403437) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (325861) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (223137) 500000))⟩,
    ⟨17, 12, false, ((mkRat (424087) 500000))⟩,
    ⟨5, 7, true, ((mkRat (247689) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (124089) 1000000))⟩,
    ⟨7, 5, true, ((mkRat (334377) 1000000))⟩,
    ⟨8, 6, true, ((mkRat (40037) 125000))⟩,
    ⟨19, 12, true, ((mkRat (44099) 125000))⟩,
    ⟨10, 13, true, ((mkRat (2301) 5000))⟩,
    ⟨20, 13, true, ((mkRat (466631) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (175351) 250000))⟩,
    ⟨12, 4, false, ((mkRat (46317) 125000))⟩,
    ⟨14, 11, true, ((mkRat (706847) 1000000))⟩,
    ⟨15, 2, true, ((mkRat (50697) 500000))⟩,
    ⟨0, 3, false, ((mkRat (49459) 125000))⟩,
    ⟨21, 10, false, ((mkRat (878873) 1000000))⟩,
    ⟨16, 10, true, ((mkRat (10087) 25000))⟩,
    ⟨2, 1, true, ((mkRat (5096) 15625))⟩,
    ⟨3, 9, true, ((mkRat (446463) 1000000))⟩,
    ⟨4, 6, false, ((mkRat (53037) 62500))⟩,
    ⟨17, 12, false, ((mkRat (33891) 40000))⟩,
    ⟨5, 7, true, ((mkRat (123921) 500000))⟩,
    ⟨7, 5, true, ((mkRat (334401) 1000000))⟩,
    ⟨8, 6, true, ((mkRat (32031) 100000))⟩,
    ⟨19, 12, true, ((mkRat (176701) 500000))⟩,
    ⟨20, 13, true, ((mkRat (116897) 250000))⟩,
    ⟨11, 5, false, ((mkRat (175333) 250000))⟩,
    ⟨12, 4, false, ((mkRat (370423) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (353461) 500000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (5096) 15625), (mkRat (458607) 500000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (49459) 125000)), ((mkRat (124089) 1000000), (mkRat (370423) 1000000)), ((mkRat (334401) 1000000), (mkRat (175333) 250000)), ((mkRat (32031) 100000), (mkRat (53037) 62500)), ((mkRat (123921) 500000), (mkRat (131923) 200000)), ((mkRat (864921) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (869183) 1000000)), ((mkRat (10087) 25000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176701) 500000), (mkRat (33891) 40000)), ((mkRat (116897) 250000), (mkRat (881667) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmmppStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-42024698423) 226750000000)),
    .box (0, 3, 9) true ((mkRat (-1148503301) 9070000000)),
    .box (0, 4, 6) false ((mkRat (-1482970343) 25000000000)),
    .box (0, 4, 9) false ((mkRat (-568881847) 125000000000)),
    .box (1, 5, 8) true ((mkRat (2420209389) 500000000000)),
    .box (1, 5, 9) true ((mkRat (4583389087) 50000000000)),
    .box (2, 5, 7) false ((mkRat (-1771012669) 12500000000)),
    .box (2, 5, 8) false ((mkRat (2302220533) 125000000000)),
    .box (3, 4, 5) true ((mkRat (-10798951831) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-6077095359039) 453500000000000)),
    .box (4, 5, 7) true ((mkRat (-76984206077) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (3496479487) 50000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 1, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (16733337) 62500000)),
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (672514830779) 1000000000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .mesh (0, 4, 7, 9, 5, 6) true],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (23830665709) 28343750000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (37613370079) 250000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (49459) 125000))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 2, 4) true .box, ((mkRat (458607) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (495285179) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (958478941) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (406564627) 500000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (672514830779) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [32, 18, 4], ⟨areaIndex (0, 3, 5), false, ((mkRat (618571) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [33, 23, 10], ⟨areaIndex (0, 4, 6), false, ((mkRat (586479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [4, 2, 1, 8, 33], ⟨areaIndex (0, 1, 5), true, ((mkRat (11801) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [25, 1, 13, 5, 34], ⟨areaIndex (1, 4, 7), true, ((mkRat (20953) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [11, 4, 16, 1, 12, 3, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (54967) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 7), [1, 26, 39, 7, 5, 15, 30], ⟨areaIndex (4, 5, 6), true, ((mkRat (94931) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 5), [0, 26, 40, 10, 38, 20, 36], ⟨areaIndex (1, 6, 7), true, ((mkRat (67531) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [42, 30, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (385969) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [41, 4, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (280931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [43, 15, 7, 38, 6, 14, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (7213) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [33, 23, 10, 44, 29, 30], ⟨areaIndex (0, 1, 6), false, ((mkRat (650277) 1000000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [4], ⟨areaIndex (0, 4, 7), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 3), [], ⟨areaIndex (5, 6, 9), false, ((mkRat (93) 625))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [45, 4, 9], ⟨areaIndex (0, 4, 9), true, ((mkRat (9419) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 9⟩), [19, 28, 21, 26, 48], ⟨areaIndex (3, 6, 7), true, ((mkRat (93) 800))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [46, 15, 7, 38, 49, 14, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (24561) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [35, 26, 50, 19, 3, 4, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (59483) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [51, 4, 9], ⟨areaIndex (0, 4, 9), true, ((mkRat (61761) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [46, 15, 7, 38, 53, 14, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (123863) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [54, 4, 9], ⟨areaIndex (0, 4, 9), true, ((mkRat (309863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [46, 15, 7, 38, 55, 14, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (62007) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [56, 4, 9], ⟨areaIndex (0, 4, 9), true, ((mkRat (155007) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [46, 15, 7, 38, 57, 14, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (31009) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [58, 4, 9], ⟨areaIndex (0, 4, 9), true, ((mkRat (77509) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [46, 15, 7, 38, 59, 14, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (124039) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [60, 4, 9], ⟨areaIndex (0, 4, 9), true, ((mkRat (310039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [46, 15, 7, 38, 61, 14, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (3101) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [62, 4, 9], ⟨areaIndex (0, 4, 9), true, ((mkRat (7751) 25000))⟩⟩]⟩,
   ⟨[⟨.endpoint 47 (0, 4, 7) false, [((mkRat (-411711) 500000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 17 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 12 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 22 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 4 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 52 (0, 4, 6) false, [((mkRat (-59483) 200000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 37 (0, 4, 6) false, [((mkRat (586479) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 63 (0, 4, 9) false, [((mkRat (-7751) 25000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 23 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 27 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [((mkRat (-365211) 500000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [8])]⟩,
    ⟨.endpoint 19 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩],
    [⟨0, 3, false, ((mkRat (79101) 200000))⟩,
    ⟨0, 8, true, ((mkRat (864943) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (229299) 250000))⟩,
    ⟨2, 1, true, ((mkRat (65231) 200000))⟩,
    ⟨3, 12, false, ((mkRat (423573) 500000))⟩,
    ⟨4, 4, true, ((mkRat (124099) 1000000))⟩,
    ⟨5, 6, true, ((mkRat (20029) 62500))⟩,
    ⟨6, 6, false, ((mkRat (847361) 1000000))⟩,
    ⟨7, 12, true, ((mkRat (14141) 40000))⟩,
    ⟨8, 7, false, ((mkRat (329793) 500000))⟩,
    ⟨9, 13, true, ((mkRat (93553) 200000))⟩,
    ⟨10, 5, false, ((mkRat (350617) 500000))⟩,
    ⟨11, 4, false, ((mkRat (185171) 500000))⟩,
    ⟨2, 1, true, ((mkRat (32617) 100000))⟩,
    ⟨3, 12, false, ((mkRat (423561) 500000))⟩,
    ⟨12, 7, true, ((mkRat (9927) 40000))⟩,
    ⟨5, 6, true, ((mkRat (64099) 200000))⟩,
    ⟨6, 6, false, ((mkRat (847349) 1000000))⟩,
    ⟨7, 12, true, ((mkRat (176771) 500000))⟩,
    ⟨9, 13, true, ((mkRat (467831) 1000000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (32617) 100000), (mkRat (229299) 250000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (79101) 200000)), ((mkRat (124099) 1000000), (mkRat (185171) 500000)), ((mkRat (334401) 1000000), (mkRat (350617) 500000)), ((mkRat (64099) 200000), (mkRat (847349) 1000000)), ((mkRat (9927) 40000), (mkRat (329793) 500000)), ((mkRat (864943) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (869183) 1000000)), ((mkRat (10087) 25000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176771) 500000), (mkRat (423561) 500000)), ((mkRat (467831) 1000000), (mkRat (881667) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmmppStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (325003) 1000000), (mkRat (918711) 1000000)), ((mkRat (25307) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198479) 500000)), ((mkRat (61963) 500000), (mkRat (520191) 1000000)), ((mkRat (332553) 1000000), (mkRat (14121) 20000)), ((mkRat (160089) 500000), (mkRat (849663) 1000000)), ((mkRat (247079) 1000000), (mkRat (659627) 1000000)), ((mkRat (172637) 200000), 1), ((mkRat (21607) 50000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (153433) 250000), 1), ((mkRat (352761) 1000000), (mkRat (42411) 50000)), ((mkRat (459771) 1000000), (mkRat (881667) 1000000))]

def bittt_node_rmmppppmmmmmppStage0Facts0 : List SFact := (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmmppppmmmmmppStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmmppStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmmppStage0Facts1 : List SFact := bittt_node_rmmppppmmmmmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmppStage0Facts0
theorem bittt_node_rmmppppmmmmmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts0 bittt_node_rmmppppmmmmmppStage0SignData1 = some bittt_node_rmmppppmmmmmppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmmppStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmmppStage0Facts2 : List SFact := bittt_node_rmmppppmmmmmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmppStage0Facts1
theorem bittt_node_rmmppppmmmmmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts1 bittt_node_rmmppppmmmmmppStage0SignData2 = some bittt_node_rmmppppmmmmmppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmmppStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmmppStage0Facts3 : List SFact := bittt_node_rmmppppmmmmmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmppStage0Facts2
theorem bittt_node_rmmppppmmmmmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts2 bittt_node_rmmppppmmmmmppStage0SignData3 = some bittt_node_rmmppppmmmmmppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmmppStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmmppStage0Facts4 : List SFact := bittt_node_rmmppppmmmmmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmppStage0Facts3
theorem bittt_node_rmmppppmmmmmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts3 bittt_node_rmmppppmmmmmppStage0SignData4 = some bittt_node_rmmppppmmmmmppStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmmppStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmmmmppStage0Facts5 : List SFact := bittt_node_rmmppppmmmmmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmppStage0Facts4
theorem bittt_node_rmmppppmmmmmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts4 bittt_node_rmmppppmmmmmppStage0SignData5 = some bittt_node_rmmppppmmmmmppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts0 bittt_node_rmmppppmmmmmppStage0.signs = some bittt_node_rmmppppmmmmmppStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmmppStage0SignData1 ++ (bittt_node_rmmppppmmmmmppStage0SignData2 ++ (bittt_node_rmmppppmmmmmppStage0SignData3 ++ (bittt_node_rmmppppmmmmmppStage0SignData4 ++ (bittt_node_rmmppppmmmmmppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts0 steps = some bittt_node_rmmppppmmmmmppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmmppStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmmppStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmmppStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmmppStage0Signs4_checked (bittt_node_rmmppppmmmmmppStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmmppStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage0Seeds_checked : bittt_node_rmmppppmmmmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmppStage0Seeds0_checked, bittt_node_rmmppppmmmmmppStage0Seeds1_checked, bittt_node_rmmppppmmmmmppStage0Seeds2_checked, bittt_node_rmmppppmmmmmppStage0Seeds3_checked, bittt_node_rmmppppmmmmmppStage0Seeds4_checked]

def bittt_node_rmmppppmmmmmppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (95263989729) 113375000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (823) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (37353460777) 250000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (198479) 500000))⟩,
    ⟨17, false, (1)⟩,
    ⟨24, false, ((mkRat (918711) 1000000))⟩,
    ⟨34, false, ((mkRat (247646449) 250000000))⟩,
    ⟨47, false, ((mkRat (47990549) 50000000))⟩,
    ⟨48, false, ((mkRat (205455981) 250000000))⟩,
    ⟨357, false, ((mkRat (67278540867) 100000000000))⟩,
    ⟨35, false, ((mkRat (309293) 500000))⟩,
    ⟨15, true, ((mkRat (94277) 1000000))⟩,
    ⟨147, true, ((mkRat (103657) 1000000))⟩,
    ⟨135, true, ((mkRat (109597) 1000000))⟩,
    ⟨456, true, ((mkRat (23707) 250000))⟩,
    ⟨167, true, ((mkRat (33747) 250000))⟩,
    ⟨16, false, ((mkRat (193003) 250000))⟩,
    ⟨46, true, ((mkRat (70207) 250000))⟩,
    ⟨459, true, ((mkRat (57703) 500000))⟩,
    ⟨16, false, ((mkRat (650887) 1000000))⟩,
    ⟨47, true, ((mkRat (411711) 500000))⟩,
    ⟨45, false, ((mkRat (229389) 1000000))⟩,
    ⟨569, false, ((mkRat (93) 625))⟩,
    ⟨49, true, ((mkRat (150703) 500000))⟩,
    ⟨367, true, ((mkRat (93) 800))⟩,
    ⟨357, true, ((mkRat (1209) 4000))⟩,
    ⟨459, true, ((mkRat (122777) 1000000))⟩,
    ⟨46, true, ((mkRat (297261) 1000000))⟩,
    ⟨49, true, ((mkRat (308777) 1000000))⟩,
    ⟨459, true, ((mkRat (12383) 100000))⟩,
    ⟨49, true, ((mkRat (30983) 100000))⟩,
    ⟨459, true, ((mkRat (123981) 1000000))⟩,
    ⟨49, true, ((mkRat (309981) 1000000))⟩,
    ⟨459, true, ((mkRat (62001) 500000))⟩,
    ⟨49, true, ((mkRat (155001) 500000))⟩,
    ⟨459, true, ((mkRat (24801) 200000))⟩,
    ⟨49, true, ((mkRat (62001) 200000))⟩,
    ⟨459, true, ((mkRat (62003) 500000))⟩,
    ⟨49, true, ((mkRat (155003) 500000))⟩]
theorem bittt_node_rmmppppmmmmmppStage0Records_eq : bittt_node_rmmppppmmmmmppStage0Records = bittt_node_rmmppppmmmmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmmppStage0Area0_checked :
    bittt_node_rmmppppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts5 bittt_node_rmmppppmmmmmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage0Area1_checked :
    bittt_node_rmmppppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts5 bittt_node_rmmppppmmmmmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage0Area2_checked :
    bittt_node_rmmppppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts5 bittt_node_rmmppppmmmmmppStage0Records (24,5) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage0Area_checked :
    bittt_node_rmmppppmmmmmppStage0.area.check .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmmppStage0Records [(0, 12), (12, 12), (24, 5)] bittt_node_rmmppppmmmmmppStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmppStage0Area0_checked, bittt_node_rmmppppmmmmmppStage0Area1_checked, bittt_node_rmmppppmmmmmppStage0Area2_checked]

theorem bittt_node_rmmppppmmmmmppStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts5 bittt_node_rmmppppmmmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts5 bittt_node_rmmppppmmmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmmppStage0.coordinate.factors (16,6)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts5 bittt_node_rmmppppmmmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage0Factors_checked : bittt_node_rmmppppmmmmmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts5 bittt_node_rmmppppmmmmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmppStage0Factors0_checked, bittt_node_rmmppppmmmmmppStage0Factors1_checked, bittt_node_rmmppppmmmmmppStage0Factors2_checked]

def bittt_node_rmmppppmmmmmppStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmmppStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (325003) 1000000), (mkRat (114793) 125000)), ((mkRat (25307) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198479) 500000)), ((mkRat (61963) 500000), (mkRat (259973) 500000)), ((mkRat (332553) 1000000), (mkRat (14121) 20000)), ((mkRat (160089) 500000), (mkRat (53039) 62500)), ((mkRat (247079) 1000000), (mkRat (659627) 1000000)), ((mkRat (863611) 1000000), 1), ((mkRat (446233) 1000000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (153433) 250000), 1), ((mkRat (352761) 1000000), (mkRat (42411) 50000)), ((mkRat (459771) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmppStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0CutData1 = some bittt_node_rmmppppmmmmmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmmppStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (325003) 1000000), (mkRat (114793) 125000)), ((mkRat (25307) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198479) 500000)), ((mkRat (61963) 500000), (mkRat (254831) 500000)), ((mkRat (334299) 1000000), (mkRat (14121) 20000)), ((mkRat (40033) 125000), (mkRat (53039) 62500)), ((mkRat (247353) 1000000), (mkRat (131923) 200000)), ((mkRat (863611) 1000000), 1), ((mkRat (446233) 1000000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (153433) 250000), 1), ((mkRat (352761) 1000000), (mkRat (42411) 50000)), ((mkRat (459771) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmppStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage0CutBox1 bittt_node_rmmppppmmmmmppStage0CutData2 = some bittt_node_rmmppppmmmmmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmmppStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (325003) 1000000), (mkRat (114793) 125000)), ((mkRat (25307) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198479) 500000)), ((mkRat (61963) 500000), (mkRat (74237) 200000)), ((mkRat (334299) 1000000), (mkRat (702197) 1000000)), ((mkRat (40033) 125000), (mkRat (53039) 62500)), ((mkRat (247353) 1000000), (mkRat (131923) 200000)), ((mkRat (863611) 1000000), 1), ((mkRat (446233) 1000000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (353411) 500000), 1), ((mkRat (352761) 1000000), (mkRat (42411) 50000)), ((mkRat (460073) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmppStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage0CutBox2 bittt_node_rmmppppmmmmmppStage0CutData3 = some bittt_node_rmmppppmmmmmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmmppStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (325003) 1000000), (mkRat (458607) 500000)), ((mkRat (101269) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (395709) 1000000)), ((mkRat (61963) 500000), (mkRat (74237) 200000)), ((mkRat (334299) 1000000), (mkRat (702197) 1000000)), ((mkRat (40033) 125000), (mkRat (53039) 62500)), ((mkRat (247353) 1000000), (mkRat (131923) 200000)), ((mkRat (864921) 1000000), 1), ((mkRat (446233) 1000000), (mkRat (869183) 1000000)), ((mkRat (403437) 1000000), (mkRat (878901) 1000000)), ((mkRat (353411) 500000), 1), ((mkRat (352761) 1000000), (mkRat (42411) 50000)), ((mkRat (460073) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmppStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage0CutBox3 bittt_node_rmmppppmmmmmppStage0CutData4 = some bittt_node_rmmppppmmmmmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmmppStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (325861) 1000000), (mkRat (458607) 500000)), ((mkRat (101269) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (395709) 1000000)), ((mkRat (124089) 1000000), (mkRat (74237) 200000)), ((mkRat (334299) 1000000), (mkRat (702197) 1000000)), ((mkRat (40033) 125000), (mkRat (53039) 62500)), ((mkRat (247689) 1000000), (mkRat (131923) 200000)), ((mkRat (864921) 1000000), 1), ((mkRat (223137) 500000), (mkRat (869183) 1000000)), ((mkRat (403437) 1000000), (mkRat (878901) 1000000)), ((mkRat (353411) 500000), 1), ((mkRat (352761) 1000000), (mkRat (424087) 500000)), ((mkRat (460073) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmppStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage0CutBox4 bittt_node_rmmppppmmmmmppStage0CutData5 = some bittt_node_rmmppppmmmmmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmmppStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (325861) 1000000), (mkRat (458607) 500000)), ((mkRat (101269) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (395709) 1000000)), ((mkRat (124089) 1000000), (mkRat (74237) 200000)), ((mkRat (334377) 1000000), (mkRat (702197) 1000000)), ((mkRat (40037) 125000), (mkRat (53039) 62500)), ((mkRat (247689) 1000000), (mkRat (131923) 200000)), ((mkRat (864921) 1000000), 1), ((mkRat (223137) 500000), (mkRat (869183) 1000000)), ((mkRat (403437) 1000000), (mkRat (878901) 1000000)), ((mkRat (353411) 500000), 1), ((mkRat (44099) 125000), (mkRat (424087) 500000)), ((mkRat (466631) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmppStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage0CutBox5 bittt_node_rmmppppmmmmmppStage0CutData6 = some bittt_node_rmmppppmmmmmppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmmppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmmppStage0CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (325861) 1000000), (mkRat (458607) 500000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (49459) 125000)), ((mkRat (124089) 1000000), (mkRat (46317) 125000)), ((mkRat (334377) 1000000), (mkRat (175351) 250000)), ((mkRat (40037) 125000), (mkRat (53039) 62500)), ((mkRat (247689) 1000000), (mkRat (131923) 200000)), ((mkRat (864921) 1000000), 1), ((mkRat (223137) 500000), (mkRat (869183) 1000000)), ((mkRat (403437) 1000000), (mkRat (878901) 1000000)), ((mkRat (706847) 1000000), 1), ((mkRat (44099) 125000), (mkRat (424087) 500000)), ((mkRat (466631) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmppStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage0CutBox6 bittt_node_rmmppppmmmmmppStage0CutData7 = some bittt_node_rmmppppmmmmmppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage0CutData8 : List Cut := (bittt_node_rmmppppmmmmmppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmmppStage0CutBox8 : Box := [((mkRat (347) 500), 1), ((mkRat (5096) 15625), (mkRat (458607) 500000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (49459) 125000)), ((mkRat (124089) 1000000), (mkRat (46317) 125000)), ((mkRat (334377) 1000000), (mkRat (175351) 250000)), ((mkRat (40037) 125000), (mkRat (53037) 62500)), ((mkRat (247689) 1000000), (mkRat (131923) 200000)), ((mkRat (864921) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (869183) 1000000)), ((mkRat (10087) 25000), (mkRat (878873) 1000000)), ((mkRat (706847) 1000000), 1), ((mkRat (44099) 125000), (mkRat (424087) 500000)), ((mkRat (466631) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmppStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage0CutBox7 bittt_node_rmmppppmmmmmppStage0CutData8 = some bittt_node_rmmppppmmmmmppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage0CutData9 : List Cut := (bittt_node_rmmppppmmmmmppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmmppStage0CutBox9 : Box := [((mkRat (347) 500), 1), ((mkRat (5096) 15625), (mkRat (458607) 500000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (49459) 125000)), ((mkRat (124089) 1000000), (mkRat (46317) 125000)), ((mkRat (334401) 1000000), (mkRat (175351) 250000)), ((mkRat (32031) 100000), (mkRat (53037) 62500)), ((mkRat (123921) 500000), (mkRat (131923) 200000)), ((mkRat (864921) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (869183) 1000000)), ((mkRat (10087) 25000), (mkRat (878873) 1000000)), ((mkRat (706847) 1000000), 1), ((mkRat (176701) 500000), (mkRat (33891) 40000)), ((mkRat (466631) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmppStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage0CutBox8 bittt_node_rmmppppmmmmmppStage0CutData9 = some bittt_node_rmmppppmmmmmppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage0CutData10 : List Cut := (bittt_node_rmmppppmmmmmppStage0.coordinate.updates.drop 45).take 4
def bittt_node_rmmppppmmmmmppStage0CutBox10 : Box := [((mkRat (347) 500), 1), ((mkRat (5096) 15625), (mkRat (458607) 500000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (49459) 125000)), ((mkRat (124089) 1000000), (mkRat (370423) 1000000)), ((mkRat (334401) 1000000), (mkRat (175333) 250000)), ((mkRat (32031) 100000), (mkRat (53037) 62500)), ((mkRat (123921) 500000), (mkRat (131923) 200000)), ((mkRat (864921) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (869183) 1000000)), ((mkRat (10087) 25000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176701) 500000), (mkRat (33891) 40000)), ((mkRat (116897) 250000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmppStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage0CutBox9 bittt_node_rmmppppmmmmmppStage0CutData10 = some bittt_node_rmmppppmmmmmppStage0CutBox10 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0.coordinate.updates = some bittt_node_rmmppppmmmmmppStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmmppStage0CutData1 ++ (bittt_node_rmmppppmmmmmppStage0CutData2 ++ (bittt_node_rmmppppmmmmmppStage0CutData3 ++ (bittt_node_rmmppppmmmmmppStage0CutData4 ++ (bittt_node_rmmppppmmmmmppStage0CutData5 ++ (bittt_node_rmmppppmmmmmppStage0CutData6 ++ (bittt_node_rmmppppmmmmmppStage0CutData7 ++ (bittt_node_rmmppppmmmmmppStage0CutData8 ++ (bittt_node_rmmppppmmmmmppStage0CutData9 ++ (bittt_node_rmmppppmmmmmppStage0CutData10)))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmmppStage0CutBox10 = bittt_node_rmmppppmmmmmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage0Input updates = some bittt_node_rmmppppmmmmmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppStage0Cut9_checked (bittt_node_rmmppppmmmmmppStage0Cut10_checked)))))))))))

theorem bittt_node_rmmppppmmmmmppStage0Coordinate_checked :
    bittt_node_rmmppppmmmmmppStage0.coordinate.check .bittt bittt_node_rmmppppmmmmmppStage0Input bittt_node_rmmppppmmmmmppStage0Facts5 bittt_node_rmmppppmmmmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmmppStage0Factors_checked bittt_node_rmmppppmmmmmppStage0Cuts_checked

theorem bittt_node_rmmppppmmmmmppStage0_checked : bittt_node_rmmppppmmmmmppStage0.check .bittt bittt_node_rmmppppmmmmmppStage0Input (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmmppStage0Signs_checked bittt_node_rmmppppmmmmmppStage0Area_checked (bittt_node_rmmppppmmmmmppStage0Records_eq ▸ bittt_node_rmmppppmmmmmppStage0Coordinate_checked)

def bittt_node_rmmppppmmmmmppStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (5096) 15625), (mkRat (458607) 500000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (49459) 125000)), ((mkRat (124089) 1000000), (mkRat (370423) 1000000)), ((mkRat (334401) 1000000), (mkRat (175333) 250000)), ((mkRat (32031) 100000), (mkRat (53037) 62500)), ((mkRat (123921) 500000), (mkRat (131923) 200000)), ((mkRat (864921) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (869183) 1000000)), ((mkRat (10087) 25000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176701) 500000), (mkRat (33891) 40000)), ((mkRat (116897) 250000), (mkRat (881667) 1000000))]

def bittt_node_rmmppppmmmmmppStage1Facts0 : List SFact := (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmmppppmmmmmppStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmmppStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmmppStage1Facts1 : List SFact := bittt_node_rmmppppmmmmmppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmppStage1Facts0
theorem bittt_node_rmmppppmmmmmppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts0 bittt_node_rmmppppmmmmmppStage1SignData1 = some bittt_node_rmmppppmmmmmppStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmmppStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmmppStage1Facts2 : List SFact := bittt_node_rmmppppmmmmmppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmppStage1Facts1
theorem bittt_node_rmmppppmmmmmppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts1 bittt_node_rmmppppmmmmmppStage1SignData2 = some bittt_node_rmmppppmmmmmppStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmmppStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmmppStage1Facts3 : List SFact := bittt_node_rmmppppmmmmmppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmppStage1Facts2
theorem bittt_node_rmmppppmmmmmppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts2 bittt_node_rmmppppmmmmmppStage1SignData3 = some bittt_node_rmmppppmmmmmppStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmmppStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmmppStage1Facts4 : List SFact := bittt_node_rmmppppmmmmmppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmppStage1Facts3
theorem bittt_node_rmmppppmmmmmppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts3 bittt_node_rmmppppmmmmmppStage1SignData4 = some bittt_node_rmmppppmmmmmppStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmmppStage1.signs.drop 32).take 5
def bittt_node_rmmppppmmmmmppStage1Facts5 : List SFact := bittt_node_rmmppppmmmmmppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmppStage1Facts4
theorem bittt_node_rmmppppmmmmmppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts4 bittt_node_rmmppppmmmmmppStage1SignData5 = some bittt_node_rmmppppmmmmmppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts0 bittt_node_rmmppppmmmmmppStage1.signs = some bittt_node_rmmppppmmmmmppStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmmppStage1SignData1 ++ (bittt_node_rmmppppmmmmmppStage1SignData2 ++ (bittt_node_rmmppppmmmmmppStage1SignData3 ++ (bittt_node_rmmppppmmmmmppStage1SignData4 ++ (bittt_node_rmmppppmmmmmppStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmmppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts0 steps = some bittt_node_rmmppppmmmmmppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmmppStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmmppStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmmppStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmmppStage1Signs4_checked (bittt_node_rmmppppmmmmmppStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmmppStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmmppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmmppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmmppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmmppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmmppStage1.area.seeds (32,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage1Seeds_checked : bittt_node_rmmppppmmmmmppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmppStage1Seeds0_checked, bittt_node_rmmppppmmmmmppStage1Seeds1_checked, bittt_node_rmmppppmmmmmppStage1Seeds2_checked, bittt_node_rmmppppmmmmmppStage1Seeds3_checked, bittt_node_rmmppppmmmmmppStage1Seeds4_checked]

def bittt_node_rmmppppmmmmmppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (23830665709) 28343750000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (823) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (37613370079) 250000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (49459) 125000))⟩,
    ⟨17, false, (1)⟩,
    ⟨24, false, ((mkRat (458607) 500000))⟩,
    ⟨34, false, ((mkRat (495285179) 500000000))⟩,
    ⟨47, false, ((mkRat (958478941) 1000000000))⟩,
    ⟨48, false, ((mkRat (406564627) 500000000))⟩,
    ⟨357, false, ((mkRat (672514830779) 1000000000000))⟩,
    ⟨35, false, ((mkRat (618571) 1000000))⟩,
    ⟨46, false, ((mkRat (586479) 1000000))⟩,
    ⟨15, true, ((mkRat (11801) 125000))⟩,
    ⟨147, true, ((mkRat (20953) 200000))⟩,
    ⟨135, true, ((mkRat (54967) 500000))⟩,
    ⟨456, true, ((mkRat (94931) 1000000))⟩,
    ⟨167, true, ((mkRat (67531) 500000))⟩,
    ⟨16, false, ((mkRat (385969) 500000))⟩,
    ⟨46, true, ((mkRat (280931) 1000000))⟩,
    ⟨459, true, ((mkRat (7213) 62500))⟩,
    ⟨16, false, ((mkRat (650277) 1000000))⟩,
    ⟨47, true, ((mkRat (411711) 500000))⟩,
    ⟨569, false, ((mkRat (93) 625))⟩,
    ⟨49, true, ((mkRat (9419) 31250))⟩,
    ⟨367, true, ((mkRat (93) 800))⟩,
    ⟨459, true, ((mkRat (24561) 200000))⟩,
    ⟨46, true, ((mkRat (59483) 200000))⟩,
    ⟨49, true, ((mkRat (61761) 200000))⟩,
    ⟨459, true, ((mkRat (123863) 1000000))⟩,
    ⟨49, true, ((mkRat (309863) 1000000))⟩,
    ⟨459, true, ((mkRat (62007) 500000))⟩,
    ⟨49, true, ((mkRat (155007) 500000))⟩,
    ⟨459, true, ((mkRat (31009) 250000))⟩,
    ⟨49, true, ((mkRat (77509) 250000))⟩,
    ⟨459, true, ((mkRat (124039) 1000000))⟩,
    ⟨49, true, ((mkRat (310039) 1000000))⟩,
    ⟨459, true, ((mkRat (3101) 25000))⟩,
    ⟨49, true, ((mkRat (7751) 25000))⟩]
theorem bittt_node_rmmppppmmmmmppStage1Records_eq : bittt_node_rmmppppmmmmmppStage1Records = bittt_node_rmmppppmmmmmppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmmppStage1Area0_checked :
    bittt_node_rmmppppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts5 bittt_node_rmmppppmmmmmppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage1Area1_checked :
    bittt_node_rmmppppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts5 bittt_node_rmmppppmmmmmppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage1Area2_checked :
    bittt_node_rmmppppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts5 bittt_node_rmmppppmmmmmppStage1Records (24,4) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage1Area_checked :
    bittt_node_rmmppppmmmmmppStage1.area.check .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmmppStage1Records [(0, 12), (12, 12), (24, 4)] bittt_node_rmmppppmmmmmppStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmmppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmppStage1Area0_checked, bittt_node_rmmppppmmmmmppStage1Area1_checked, bittt_node_rmmppppmmmmmppStage1Area2_checked]

theorem bittt_node_rmmppppmmmmmppStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmmppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts5 bittt_node_rmmppppmmmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmmppStage1.coordinate.factors (8,5)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts5 bittt_node_rmmppppmmmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage1Factors_checked : bittt_node_rmmppppmmmmmppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts5 bittt_node_rmmppppmmmmmppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmppStage1Factors0_checked, bittt_node_rmmppppmmmmmppStage1Factors1_checked]

def bittt_node_rmmppppmmmmmppStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmmppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmmppStage1CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (65231) 200000), (mkRat (229299) 250000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (79101) 200000)), ((mkRat (124089) 1000000), (mkRat (370423) 1000000)), ((mkRat (334401) 1000000), (mkRat (175333) 250000)), ((mkRat (32031) 100000), (mkRat (53037) 62500)), ((mkRat (123921) 500000), (mkRat (131923) 200000)), ((mkRat (864943) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (869183) 1000000)), ((mkRat (10087) 25000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176701) 500000), (mkRat (423573) 500000)), ((mkRat (116897) 250000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmppStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1CutData1 = some bittt_node_rmmppppmmmmmppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmmppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmmppStage1CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (65231) 200000), (mkRat (229299) 250000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (79101) 200000)), ((mkRat (124099) 1000000), (mkRat (370423) 1000000)), ((mkRat (334401) 1000000), (mkRat (175333) 250000)), ((mkRat (20029) 62500), (mkRat (847361) 1000000)), ((mkRat (123921) 500000), (mkRat (329793) 500000)), ((mkRat (864943) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (869183) 1000000)), ((mkRat (10087) 25000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (14141) 40000), (mkRat (423573) 500000)), ((mkRat (116897) 250000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmppStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage1CutBox1 bittt_node_rmmppppmmmmmppStage1CutData2 = some bittt_node_rmmppppmmmmmppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage1CutData3 : List Cut := (bittt_node_rmmppppmmmmmppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmmppStage1CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (32617) 100000), (mkRat (229299) 250000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (79101) 200000)), ((mkRat (124099) 1000000), (mkRat (185171) 500000)), ((mkRat (334401) 1000000), (mkRat (350617) 500000)), ((mkRat (20029) 62500), (mkRat (847361) 1000000)), ((mkRat (123921) 500000), (mkRat (329793) 500000)), ((mkRat (864943) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (869183) 1000000)), ((mkRat (10087) 25000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (14141) 40000), (mkRat (423561) 500000)), ((mkRat (93553) 200000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmppStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage1CutBox2 bittt_node_rmmppppmmmmmppStage1CutData3 = some bittt_node_rmmppppmmmmmppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppStage1CutData4 : List Cut := (bittt_node_rmmppppmmmmmppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmmppStage1CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (32617) 100000), (mkRat (229299) 250000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (79101) 200000)), ((mkRat (124099) 1000000), (mkRat (185171) 500000)), ((mkRat (334401) 1000000), (mkRat (350617) 500000)), ((mkRat (64099) 200000), (mkRat (847349) 1000000)), ((mkRat (9927) 40000), (mkRat (329793) 500000)), ((mkRat (864943) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (869183) 1000000)), ((mkRat (10087) 25000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176771) 500000), (mkRat (423561) 500000)), ((mkRat (467831) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmppStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage1CutBox3 bittt_node_rmmppppmmmmmppStage1CutData4 = some bittt_node_rmmppppmmmmmppStage1CutBox4 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1.coordinate.updates = some bittt_node_rmmppppmmmmmppStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmmppStage1CutData1 ++ (bittt_node_rmmppppmmmmmppStage1CutData2 ++ (bittt_node_rmmppppmmmmmppStage1CutData3 ++ (bittt_node_rmmppppmmmmmppStage1CutData4)))
  have hUpdates : chunks = bittt_node_rmmppppmmmmmppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmmppStage1CutBox4 = bittt_node_rmmppppmmmmmppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage1Input updates = some bittt_node_rmmppppmmmmmppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmmppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppStage1Cut3_checked (bittt_node_rmmppppmmmmmppStage1Cut4_checked)))))

theorem bittt_node_rmmppppmmmmmppStage1Coordinate_checked :
    bittt_node_rmmppppmmmmmppStage1.coordinate.check .bittt bittt_node_rmmppppmmmmmppStage1Input bittt_node_rmmppppmmmmmppStage1Facts5 bittt_node_rmmppppmmmmmppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmmppStage1Factors_checked bittt_node_rmmppppmmmmmppStage1Cuts_checked

theorem bittt_node_rmmppppmmmmmppStage1_checked : bittt_node_rmmppppmmmmmppStage1.check .bittt bittt_node_rmmppppmmmmmppStage1Input (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmmppStage1Signs_checked bittt_node_rmmppppmmmmmppStage1Area_checked (bittt_node_rmmppppmmmmmppStage1Records_eq ▸ bittt_node_rmmppppmmmmmppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
