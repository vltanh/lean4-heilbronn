module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rppmmp in the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rppmmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (9024186031) 100000000000)),
    .box (0, 3, 8) true ((mkRat (-15819592657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2616218543) 6250000000)),
    .box (0, 4, 6) false ((mkRat (9023686031) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-2616218543) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-15819592657) 100000000000)),
    .box (1, 2, 8) true ((mkRat (-19310368833) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-19310368833) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (572249491) 6250000000)),
    .box (1, 7, 8) false ((mkRat (3299690539) 250000000000)),
    .box (2, 4, 8) false ((mkRat (572249491) 6250000000)),
    .box (2, 7, 9) true ((mkRat (3299690539) 250000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), true)⟩ 4 1 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (918456253) 3906250000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6], ((mkRat (279) 1000))),
    (.floor (0, 4, 8) false, ((mkRat (2616218543) 6250000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (78889992371) 125000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (42987801349) 50000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (28651098651) 50000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (28651098651) 50000000000)))], #[⟨.relation (.plucker ⟨0, 1, 3, 6, 8⟩), [6, 2, 0, 9, 27], ⟨areaIndex (0, 1, 6), true, ((mkRat (23711) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 9, 6, 8, 27], ⟨areaIndex (0, 4, 6), true, ((mkRat (100701) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [15, 7, 19, 5, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (132743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [14, 1, 12, 5, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (361087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [14, 22, 36, 21, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (67089) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [37, 25, 24], ⟨areaIndex (0, 1, 3), false, ((mkRat (104667) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [14, 5, 26], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [14, 5, 29], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.contact 0), [39], ⟨areaIndex (0, 2, 4), false, ((mkRat (104667) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [39, 11, 6, 34, 5, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (72707) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [25, 43, 35, 6, 41, 14], ⟨areaIndex (3, 6, 7), true, ((mkRat (172587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [27, 16, 9, 6, 41, 10], ⟨areaIndex (0, 6, 7), true, ((mkRat (121393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [27, 16, 9, 6, 40, 14, 20], ⟨areaIndex (4, 6, 7), true, ((mkRat (40673) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [32, 23, 19, 17, 14, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (134411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [33, 23, 22, 21, 14, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (8403) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [41, 1, 40, 0, 25], ⟨areaIndex (0, 1, 7), true, ((mkRat (370319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [48, 7, 19, 5, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (146193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [48, 40, 21, 5, 31], ⟨areaIndex (0, 4, 9), true, ((mkRat (28863) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [50, 51, 22, 5, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (141827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [31, 21, 18, 52, 5, 40], ⟨areaIndex (0, 4, 9), true, ((mkRat (237583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [52, 7, 19, 5, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (37147) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [54, 53, 22, 5, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (17953) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [31, 21, 18, 55, 5, 40], ⟨areaIndex (0, 4, 9), true, ((mkRat (23921) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [55, 7, 19, 5, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (149171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [57, 56, 22, 5, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (144067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [31, 21, 18, 58, 5, 40], ⟨areaIndex (0, 4, 9), true, ((mkRat (239611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [58, 7, 19, 5, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (29863) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [60, 59, 22, 5, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (144177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [31, 21, 18, 61, 5, 40], ⟨areaIndex (0, 4, 9), true, ((mkRat (23971) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [61, 7, 19, 5, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (149351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [63, 62, 22, 5, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (36051) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [31, 21, 18, 64, 5, 40], ⟨areaIndex (0, 4, 9), true, ((mkRat (47947) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [64, 7, 19, 5, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (149359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [66, 65, 22, 5, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (144211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 1, true⟩, [31, 20, 17, 66, 0, 1, 49], ⟨areaIndex (0, 1, 8), true, ((mkRat (63331) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [31, 21, 18, 67, 5, 40], ⟨areaIndex (0, 4, 9), true, ((mkRat (239741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 8⟩), [6, 68, 0, 9, 27], ⟨areaIndex (0, 1, 6), true, ((mkRat (48763) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [67, 7, 19, 5, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (74681) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [71, 69, 22, 5, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (144213) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 42 (0, 2, 4) true, [((mkRat (104667) 125000), []), (-1, [1])]⟩,
    ⟨.endpoint 39 (0, 1, 3) false, [((mkRat (104667) 125000), []), (-1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 14 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 37 (1, 3, 4) true, [((mkRat (638913) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 12 (1, 4, 7) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 4 (0, 2, 6) true, [((mkRat (-93) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 44 (3, 6, 7) false, [((mkRat (-172587) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 46 (4, 6, 7) true, [((mkRat (-40673) 100000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 70 (0, 1, 6) false, [((mkRat (-48763) 500000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 20 (4, 7, 8) false, [((mkRat (-279) 1000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 71 (3, 4, 8) false, [((mkRat (-574681) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 21 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 72 (3, 4, 9) false, [((mkRat (-1144213) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 45 (0, 6, 7) true, [((mkRat (-121393) 1000000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 9 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 11 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 13 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 6 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 17 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 18 (3, 7, 9) true, [((mkRat (-279) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩],
    [⟨0, 1, false, ((mkRat (104667) 125000))⟩,
    ⟨1, 0, false, ((mkRat (104667) 125000))⟩,
    ⟨2, 3, true, ((mkRat (55533) 500000))⟩,
    ⟨3, 2, false, ((mkRat (21929) 100000))⟩,
    ⟨3, 8, true, ((mkRat (883411) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (220537) 250000))⟩,
    ⟨4, 0, false, ((mkRat (797339) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (350433) 500000))⟩,
    ⟨6, 7, true, ((mkRat (55533) 500000))⟩,
    ⟨7, 6, false, ((mkRat (80793) 100000))⟩,
    ⟨8, 7, false, ((mkRat (16983) 31250))⟩,
    ⟨9, 6, true, ((mkRat (2783) 20000))⟩,
    ⟨10, 11, false, ((mkRat (686141) 1000000))⟩,
    ⟨11, 10, true, ((mkRat (117557) 200000))⟩,
    ⟨11, 11, true, ((mkRat (93519) 250000))⟩,
    ⟨12, 13, false, ((mkRat (895381) 1000000))⟩,
    ⟨13, 12, true, ((mkRat (375057) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (72191) 125000))⟩,
    ⟨14, 6, true, ((mkRat (219509) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (46137) 200000))⟩,
    ⟨16, 7, false, ((mkRat (248387) 500000))⟩,
    ⟨17, 13, true, ((mkRat (42447) 62500))⟩,
    ⟨18, 7, true, ((mkRat (291) 2500))⟩,
    ⟨19, 1, false, ((mkRat (350433) 500000))⟩,
    ⟨20, 11, true, ((mkRat (212101) 500000))⟩,
    ⟨21, 1, true, ((mkRat (84819) 200000))⟩,
    ⟨21, 2, true, ((mkRat (33173) 250000))⟩,
    ⟨2, 3, true, ((mkRat (33173) 250000))⟩,
    ⟨3, 2, false, ((mkRat (199823) 1000000))⟩,
    ⟨3, 3, false, ((mkRat (199823) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (932869) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (932869) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (344293) 500000))⟩,
    ⟨6, 7, true, ((mkRat (33173) 250000))⟩,
    ⟨7, 6, false, ((mkRat (801009) 1000000))⟩,
    ⟨22, 10, false, ((mkRat (223193) 250000))⟩,
    ⟨10, 11, false, ((mkRat (135663) 200000))⟩,
    ⟨11, 10, true, ((mkRat (62659) 100000))⟩,
    ⟨23, 12, false, ((mkRat (135663) 200000))⟩,
    ⟨12, 13, false, ((mkRat (223193) 250000))⟩,
    ⟨13, 12, true, ((mkRat (101549) 250000))⟩,
    ⟨14, 6, true, ((mkRat (245177) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (259677) 1000000))⟩,
    ⟨16, 7, false, ((mkRat (234333) 500000))⟩,
    ⟨17, 13, true, ((mkRat (714503) 1000000))⟩,
    ⟨19, 0, true, ((mkRat (84819) 200000))⟩,
    ⟨19, 1, false, ((mkRat (344293) 500000))⟩,
    ⟨20, 11, true, ((mkRat (436611) 1000000))⟩,
    ⟨21, 1, true, ((mkRat (465411) 1000000))⟩,
    ⟨21, 2, true, ((mkRat (135059) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (465411) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (135059) 1000000))⟩,
    ⟨3, 2, false, ((mkRat (98817) 500000))⟩,
    ⟨3, 3, false, ((mkRat (98817) 500000))⟩,
    ⟨3, 8, true, ((mkRat (37497) 40000))⟩,
    ⟨3, 9, true, ((mkRat (37497) 40000))⟩,
    ⟨5, 0, false, ((mkRat (343603) 500000))⟩,
    ⟨6, 7, true, ((mkRat (135059) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (50029) 62500))⟩,
    ⟨22, 10, false, ((mkRat (892479) 1000000))⟩,
    ⟨10, 11, false, ((mkRat (135487) 200000))⟩,
    ⟨11, 10, true, ((mkRat (157577) 250000))⟩,
    ⟨23, 12, false, ((mkRat (135487) 200000))⟩,
    ⟨12, 13, false, ((mkRat (892479) 1000000))⟩,
    ⟨13, 12, true, ((mkRat (409311) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (52589) 200000))⟩,
    ⟨16, 7, false, ((mkRat (116369) 250000))⟩,
    ⟨17, 13, true, ((mkRat (751611) 1000000))⟩,
    ⟨19, 1, false, ((mkRat (343603) 500000))⟩,
    ⟨20, 11, true, ((mkRat (87551) 200000))⟩],
    [((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (52589) 200000), (mkRat (50029) 62500)), ((mkRat (135059) 1000000), (mkRat (116369) 250000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (157577) 250000), (mkRat (892479) 1000000)), ((mkRat (87551) 200000), (mkRat (135487) 200000)), ((mkRat (409311) 1000000), (mkRat (135487) 200000)), ((mkRat (751611) 1000000), (mkRat (892479) 1000000))]⟩⟩

def mmpm_node_rppmmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (723121943) 31250000000)),
    .box (0, 3, 8) true ((mkRat (-130685402657) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-61772681121) 100000000000)),
    .box (0, 4, 6) false ((mkRat (-21368889527) 125000000000)),
    .box (0, 4, 8) false ((mkRat (-49642381121) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-116463402657) 500000000000)),
    .box (0, 7, 9) true ((mkRat (-1085757667) 40000000000)),
    .box (0, 8, 9) true ((mkRat (-14828246963) 1000000000000)),
    .box (1, 2, 8) true ((mkRat (-130863607771) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-311255770521) 1000000000000)),
    .box (1, 3, 8) true ((mkRat (-3695634261) 62500000000)),
    .box (1, 3, 9) true ((mkRat (-66198051223) 250000000000)),
    .box (1, 6, 7) true ((mkRat (-12404872123) 100000000000)),
    .box (1, 6, 8) true ((mkRat (7489794053) 125000000000)),
    .box (1, 6, 9) true ((mkRat (-3008433029) 40000000000)),
    .box (1, 7, 8) false ((mkRat (-10686275039) 125000000000)),
    .box (1, 8, 9) true ((mkRat (-919041779) 25000000000)),
    .box (2, 4, 8) false ((mkRat (-7870729543) 50000000000)),
    .box (2, 4, 9) false ((mkRat (-22518175123) 250000000000)),
    .box (2, 7, 9) true ((mkRat (-71373457277) 500000000000)),
    .box (2, 8, 9) true ((mkRat (46502966037) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (15438443127) 250000000000)),
    .box (3, 6, 9) false ((mkRat (72149367441) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (18294952061) 500000000000)),
    .box (6, 7, 9) true ((mkRat (714062949) 25000000000)),
    .box (6, 8, 9) true ((mkRat (11454896417) 125000000000)),
    .support ⟨(3, 6, 8), [], 4, ((4, 6, 8), true)⟩ 7 4 true,
    .support ⟨(6, 7, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (216607398921) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (465411) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (240235200511) 250000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 9) false, ((mkRat (116463402657) 500000000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (7091560321) 10000000000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (343603) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (33953817651) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (981759066519) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (34935692677) 40000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (837197865651) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (34935692677) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (166671249491) 200000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (114838451477) 250000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (18746180849) 31250000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (235419630587) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (748122933481) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (510911134349) 1000000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (97261750509) 200000000000)))], #[⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [10, 1, 11, 0, 31], ⟨areaIndex (0, 1, 6), true, ((mkRat (863) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [16, 20, 17, 18, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (28651) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [16, 2, 12, 5, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (5951) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [38, 7, 23, 5, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (73639) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [40, 12, 22, 39, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (10227) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [16, 23, 38, 22, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (160113) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 22, 5, 13, 2, 19, 32], ⟨areaIndex (0, 7, 9), true, ((mkRat (264383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [16, 5, 27], ⟨areaIndex (0, 4, 7), true, ((mkRat (195387) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [16, 5, 29], ⟨areaIndex (0, 3, 7), true, ((mkRat (195387) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [42, 5, 28], ⟨areaIndex (0, 4, 9), true, ((mkRat (56771) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [22, 41, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (28827) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 42, 22], ⟨areaIndex (3, 7, 9), false, ((mkRat (49501) 100000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [6] false), [25], ⟨areaIndex (0, 3, 8), true, ((mkRat (9787) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [29, 22, 43, 46, 2, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (103591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 4, false⟩, [29, 22, 43, 46, 5, 34], ⟨areaIndex (3, 4, 9), false, ((mkRat (339677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [29, 22, 43, 46, 45, 16], ⟨areaIndex (3, 7, 9), true, ((mkRat (293299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 7, 8, true⟩, [29, 22, 43, 46, 9, 21], ⟨areaIndex (7, 8, 9), true, ((mkRat (47179) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 4, false⟩, [33, 22, 13, 50, 2, 29], ⟨areaIndex (0, 4, 9), false, ((mkRat (509999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [34, 22, 52, 42, 26, 27], ⟨areaIndex (0, 3, 9), false, ((mkRat (836523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [34, 22, 52, 42, 39, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (109041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [48, 53, 20, 18, 16, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (80233) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [36, 53, 23, 22, 16, 57], ⟨areaIndex (3, 4, 9), true, ((mkRat (32681) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [22, 56, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (295041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [58, 49, 20, 5, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (21001) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [16, 2, 59, 5, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (398513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [58, 44, 22, 5, 34], ⟨areaIndex (0, 4, 9), true, ((mkRat (290161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [60, 62, 23, 5, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (33147) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [63, 59, 22, 61, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (114901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [52, 23, 20, 22, 51], ⟨areaIndex (7, 8, 9), true, ((mkRat (26441) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 22, 5, 13, 2, 52, 32], ⟨areaIndex (0, 7, 9), true, ((mkRat (1333) 5000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 65, 44, 20, 45, 23, 34], ⟨areaIndex (0, 8, 9), true, ((mkRat (4127) 12500))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [22, 64, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (300901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [29, 22, 66, 62, 45, 16], ⟨areaIndex (3, 7, 9), true, ((mkRat (295061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [34, 22, 69, 63, 26, 27], ⟨areaIndex (0, 3, 9), false, ((mkRat (835709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [34, 22, 69, 63, 5, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (58519) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [34, 22, 69, 63, 61, 68], ⟨areaIndex (1, 4, 9), true, ((mkRat (116199) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [22, 72, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (302199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [63, 49, 20, 5, 70], ⟨areaIndex (3, 4, 8), true, ((mkRat (33809) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [16, 2, 73, 5, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (406389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [74, 71, 23, 5, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (16659) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [76, 73, 22, 75, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (117811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [22, 67, 23, 66, 54], ⟨areaIndex (7, 8, 9), true, ((mkRat (108821) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 22, 5, 13, 2, 69, 32], ⟨areaIndex (0, 7, 9), true, ((mkRat (266873) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 78, 44, 20, 45, 23, 34], ⟨areaIndex (0, 8, 9), true, ((mkRat (334087) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [22, 77, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (303811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [29, 22, 79, 71, 45, 16], ⟨areaIndex (3, 7, 9), true, ((mkRat (147639) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [34, 22, 82, 76, 26, 27], ⟨areaIndex (0, 3, 9), false, ((mkRat (167117) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [34, 22, 82, 76, 5, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (18343) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [34, 22, 82, 76, 75, 81], ⟨areaIndex (1, 4, 9), true, ((mkRat (11817) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [22, 85, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (30417) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [76, 49, 20, 5, 83], ⟨areaIndex (3, 4, 8), true, ((mkRat (169391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [16, 2, 86, 5, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (408557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [87, 84, 23, 5, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (166893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [89, 86, 22, 88, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (118643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [22, 80, 23, 79, 54], ⟨areaIndex (7, 8, 9), true, ((mkRat (109587) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 22, 5, 13, 2, 82, 32], ⟨areaIndex (0, 7, 9), true, ((mkRat (133453) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 91, 44, 20, 45, 23, 34], ⟨areaIndex (0, 8, 9), true, ((mkRat (335071) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [22, 90, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (304643) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [18, 20, 91], ⟨areaIndex (3, 7, 9), true, ((mkRat (295587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [34, 22, 95, 89, 26, 27], ⟨areaIndex (0, 3, 9), false, ((mkRat (835541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [34, 22, 95, 89, 5, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (58761) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [34, 22, 95, 89, 88, 94], ⟨areaIndex (1, 4, 9), true, ((mkRat (29687) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [22, 98, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (76187) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [89, 49, 20, 5, 96], ⟨areaIndex (3, 4, 8), true, ((mkRat (169513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [16, 2, 99, 5, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (409193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [100, 97, 23, 5, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (167) 1000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [102, 99, 22, 101, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (59447) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [22, 93, 23, 92, 54], ⟨areaIndex (7, 8, 9), true, ((mkRat (27443) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 22, 5, 13, 2, 95, 32], ⟨areaIndex (0, 7, 9), true, ((mkRat (133477) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 104, 44, 20, 45, 23, 34], ⟨areaIndex (0, 8, 9), true, ((mkRat (83827) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [22, 103, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (152447) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [18, 20, 104], ⟨areaIndex (3, 7, 9), true, ((mkRat (73943) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [34, 22, 108, 102, 26, 27], ⟨areaIndex (0, 3, 9), false, ((mkRat (417763) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [34, 22, 108, 102, 5, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (73479) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [34, 22, 108, 102, 101, 107], ⟨areaIndex (1, 4, 9), true, ((mkRat (118927) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [22, 111, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (304927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [102, 49, 20, 5, 109], ⟨areaIndex (3, 4, 8), true, ((mkRat (42389) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [16, 2, 112, 5, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (40939) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [113, 110, 23, 5, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (83519) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [115, 112, 22, 114, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (59487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [22, 106, 23, 105, 54], ⟨areaIndex (7, 8, 9), true, ((mkRat (1716) 15625))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 22, 5, 13, 2, 108, 32], ⟨areaIndex (0, 7, 9), true, ((mkRat (266983) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 117, 44, 20, 45, 23, 34], ⟨areaIndex (0, 8, 9), true, ((mkRat (2683) 8000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [22, 116, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (152487) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [18, 20, 117], ⟨areaIndex (3, 7, 9), true, ((mkRat (18489) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [34, 22, 121, 115, 26, 27], ⟨areaIndex (0, 3, 9), false, ((mkRat (2611) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [34, 22, 121, 115, 5, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (73489) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [34, 22, 121, 115, 114, 120], ⟨areaIndex (1, 4, 9), true, ((mkRat (23797) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [22, 124, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (60997) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [115, 49, 20, 5, 122], ⟨areaIndex (3, 4, 8), true, ((mkRat (42393) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [16, 2, 125, 5, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (204727) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [126, 123, 23, 5, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (41763) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [128, 125, 22, 127, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (119001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [22, 119, 23, 118, 54], ⟨areaIndex (7, 8, 9), true, ((mkRat (109841) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 22, 5, 13, 2, 121, 32], ⟨areaIndex (0, 7, 9), true, ((mkRat (266991) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 130, 44, 20, 45, 23, 34], ⟨areaIndex (0, 8, 9), true, ((mkRat (335397) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [22, 129, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (305001) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [18, 20, 130], ⟨areaIndex (3, 7, 9), true, ((mkRat (295841) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [22, 23, 130], ⟨areaIndex (4, 7, 8), true, ((mkRat (295841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, true⟩, [34, 135, 18, 126, 26, 27], ⟨areaIndex (0, 3, 8), false, ((mkRat (284483) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [34, 22, 134, 128, 26, 27], ⟨areaIndex (0, 3, 9), false, ((mkRat (417759) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [34, 22, 134, 128, 5, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (293971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [34, 22, 134, 128, 127, 133], ⟨areaIndex (1, 4, 9), true, ((mkRat (29751) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [22, 139, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (76251) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [128, 49, 20, 5, 137], ⟨areaIndex (3, 4, 8), true, ((mkRat (84789) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [16, 2, 140, 5, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (16379) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [141, 138, 23, 5, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (167057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [143, 140, 22, 142, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (11901) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [22, 132, 23, 131, 54], ⟨areaIndex (7, 8, 9), true, ((mkRat (109847) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 22, 5, 13, 2, 134, 32], ⟨areaIndex (0, 7, 9), true, ((mkRat (133497) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 145, 44, 20, 45, 23, 34], ⟨areaIndex (0, 8, 9), true, ((mkRat (67081) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [141, 5, 136], ⟨areaIndex (0, 4, 8), true, ((mkRat (35097) 62500))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [22, 144, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (30501) 100000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [18, 20, 145], ⟨areaIndex (3, 7, 9), true, ((mkRat (295847) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [22, 23, 145], ⟨areaIndex (4, 7, 8), true, ((mkRat (295847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, true⟩, [34, 151, 18, 141, 26, 27], ⟨areaIndex (0, 3, 8), false, ((mkRat (568957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [34, 22, 150, 143, 5, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (36747) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [34, 22, 150, 143, 142, 149], ⟨areaIndex (1, 4, 9), true, ((mkRat (119011) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [22, 154, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (305011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 8, 6, 148, 152], ⟨areaIndex (0, 4, 6), true, ((mkRat (124431) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [143, 49, 20, 5, 137], ⟨areaIndex (3, 4, 8), true, ((mkRat (169579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [16, 2, 155, 5, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (409483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [157, 153, 23, 5, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (83529) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [159, 155, 22, 158, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (119013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [22, 147, 23, 146, 54], ⟨areaIndex (7, 8, 9), true, ((mkRat (109849) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [22, 160, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (305013) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [18, 20, 161], ⟨areaIndex (3, 7, 9), true, ((mkRat (295849) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [22, 23, 161], ⟨areaIndex (4, 7, 8), true, ((mkRat (295849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [24, 11, 6, 37, 5, 158], ⟨areaIndex (3, 4, 6), true, ((mkRat (9273) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [26, 165, 156, 6, 45, 16], ⟨areaIndex (3, 6, 7), true, ((mkRat (10669) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, true⟩, [34, 164, 18, 157, 26, 27], ⟨areaIndex (0, 3, 8), false, ((mkRat (284477) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 3, 4, false⟩, [34, 164, 18, 157, 34], ⟨areaIndex (3, 4, 8), false, ((mkRat (179637) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [34, 22, 163, 159, 26, 27], ⟨areaIndex (0, 3, 9), false, ((mkRat (835517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [34, 22, 163, 159, 5, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (293977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [45, 8, 6, 9, 167], ⟨areaIndex (0, 6, 7), true, ((mkRat (142951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [159, 49, 20, 5, 169], ⟨areaIndex (3, 4, 8), true, ((mkRat (8479) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [16, 2, 162, 5, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (81897) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [172, 170, 23, 5, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (167059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [174, 162, 22, 173, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (59507) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [22, 175, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (152507) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 7, true⟩, [31, 14, 11, 10, 176, 15, 16], ⟨areaIndex (4, 6, 7), true, ((mkRat (465589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [34, 22, 163, 174, 5, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (146989) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 16 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 176 (1, 4, 7) false, [((mkRat (-152507) 500000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 4 (0, 2, 6) true, [((mkRat (-93) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 166 (3, 6, 7) false, [((mkRat (-10669) 50000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 177 (4, 6, 7) true, [((mkRat (-465589) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 18 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 164 (4, 7, 8) false, [((mkRat (-295849) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 172 (3, 4, 8) false, [((mkRat (-58479) 50000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 163 (3, 7, 9) true, [((mkRat (-295849) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 22 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 174 (3, 4, 9) false, [((mkRat (-1167059) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 171 (0, 6, 7) true, [((mkRat (-142951) 1000000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 8 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 11 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 13 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (5421) 10000)), ⟨.record 20, (mkRat (93) 1000)⟩, ⟨.record 23, (mkRat (93) 1000)⟩, ⟨.record 178, (mkRat (146989) 500000)⟩, ⟨.record 49, (mkRat (9787) 31250)⟩, ⟨.record 168, (mkRat (179637) 500000)⟩, ⟨.record 5, (mkRat (240235200511) 250000000000)⟩, ⟨.record 30, (mkRat (166671249491) 200000000000)⟩⟩, false, ⟨.record 26, (mkRat (981759066519) 1000000000000)⟩⟩, [((mkRat (-1454458164589) 1000000000000), []), ((mkRat (1454458164589) 1000000000000), [2, 3]), ((mkRat (-981759066519) 1000000000000), [2, 10]), ((mkRat (-1454458164589) 1000000000000), [3, 11]), ((mkRat (1454458164589) 1000000000000), [10]), ((mkRat (981759066519) 1000000000000), [11])]⟩,
    ⟨.endpoint 20 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩],
    [⟨0, 1, true, ((mkRat (235283) 500000))⟩,
    ⟨0, 2, true, ((mkRat (13533) 100000))⟩,
    ⟨1, 0, true, ((mkRat (235283) 500000))⟩,
    ⟨1, 3, true, ((mkRat (13533) 100000))⟩,
    ⟨2, 2, false, ((mkRat (98691) 500000))⟩,
    ⟨2, 3, false, ((mkRat (98691) 500000))⟩,
    ⟨2, 8, true, ((mkRat (234487) 250000))⟩,
    ⟨2, 9, true, ((mkRat (234487) 250000))⟩,
    ⟨3, 0, false, ((mkRat (2053) 3125))⟩,
    ⟨4, 7, true, ((mkRat (13533) 100000))⟩,
    ⟨5, 6, false, ((mkRat (94153) 125000))⟩,
    ⟨6, 7, false, ((mkRat (230771) 500000))⟩,
    ⟨7, 10, false, ((mkRat (178489) 200000))⟩,
    ⟨8, 11, false, ((mkRat (82231) 125000))⟩,
    ⟨9, 10, true, ((mkRat (673603) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (219503) 500000))⟩,
    ⟨10, 12, false, ((mkRat (82231) 125000))⟩,
    ⟨11, 13, false, ((mkRat (178489) 200000))⟩,
    ⟨12, 12, true, ((mkRat (43609) 100000))⟩,
    ⟨13, 6, true, ((mkRat (269883) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (279941) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (217653) 500000))⟩,
    ⟨16, 13, true, ((mkRat (383693) 500000))⟩,
    ⟨17, 1, false, ((mkRat (2053) 3125))⟩,
    ⟨18, 11, true, ((mkRat (112813) 250000))⟩,
    ⟨19, 10, true, ((mkRat (10776) 15625))⟩,
    ⟨0, 1, true, ((mkRat (471167) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (141561) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (471167) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (141561) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (47889) 250000))⟩,
    ⟨2, 3, false, ((mkRat (47889) 250000))⟩,
    ⟨2, 8, true, ((mkRat (190001) 200000))⟩,
    ⟨2, 9, true, ((mkRat (190001) 200000))⟩,
    ⟨3, 0, false, ((mkRat (652933) 1000000))⟩,
    ⟨4, 7, true, ((mkRat (141561) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (751433) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (55729) 62500))⟩,
    ⟨8, 11, false, ((mkRat (163841) 250000))⟩,
    ⟨10, 12, false, ((mkRat (163841) 250000))⟩,
    ⟨11, 13, false, ((mkRat (55729) 62500))⟩,
    ⟨12, 12, true, ((mkRat (55563) 125000))⟩,
    ⟨20, 10, true, ((mkRat (692541) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (291497) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (425443) 1000000))⟩,
    ⟨16, 13, true, ((mkRat (194253) 250000))⟩,
    ⟨17, 1, false, ((mkRat (652933) 1000000))⟩,
    ⟨18, 11, true, ((mkRat (227303) 500000))⟩,
    ⟨19, 10, true, ((mkRat (696961) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (485497) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (71217) 500000))⟩,
    ⟨1, 0, true, ((mkRat (485497) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (71217) 500000))⟩,
    ⟨2, 2, false, ((mkRat (190733) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (190733) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (951701) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (951701) 1000000))⟩,
    ⟨3, 0, false, ((mkRat (163087) 250000))⟩,
    ⟨4, 7, true, ((mkRat (71217) 500000))⟩,
    ⟨5, 6, false, ((mkRat (37559) 50000))⟩,
    ⟨7, 10, false, ((mkRat (445777) 500000))⟩,
    ⟨8, 11, false, ((mkRat (327507) 500000))⟩,
    ⟨10, 12, false, ((mkRat (327507) 500000))⟩,
    ⟨11, 13, false, ((mkRat (445777) 500000))⟩,
    ⟨12, 12, true, ((mkRat (89137) 200000))⟩,
    ⟨20, 10, true, ((mkRat (349403) 500000))⟩,
    ⟨14, 6, true, ((mkRat (146969) 500000))⟩,
    ⟨15, 7, false, ((mkRat (211831) 500000))⟩,
    ⟨16, 13, true, ((mkRat (786277) 1000000))⟩,
    ⟨17, 1, false, ((mkRat (163087) 250000))⟩,
    ⟨18, 11, true, ((mkRat (455617) 1000000))⟩],
    [((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146969) 500000), (mkRat (37559) 50000)), ((mkRat (71217) 500000), (mkRat (211831) 500000)), ((mkRat (951701) 1000000), 1), ((mkRat (951701) 1000000), 1), ((mkRat (349403) 500000), (mkRat (445777) 500000)), ((mkRat (455617) 1000000), (mkRat (327507) 500000)), ((mkRat (89137) 200000), (mkRat (327507) 500000)), ((mkRat (786277) 1000000), (mkRat (445777) 500000))]⟩⟩

def mmpm_node_rppmmpStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rppmmpStage0Facts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rppmmpStage0SignData1 : List SignStep := (mmpm_node_rppmmpStage0.signs.drop 0).take 8
def mmpm_node_rppmmpStage0Facts1 : List SFact := mmpm_node_rppmmpStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpStage0Facts0
theorem mmpm_node_rppmmpStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts0 mmpm_node_rppmmpStage0SignData1 = some mmpm_node_rppmmpStage0Facts1 := by
  decide +kernel

def mmpm_node_rppmmpStage0SignData2 : List SignStep := (mmpm_node_rppmmpStage0.signs.drop 8).take 8
def mmpm_node_rppmmpStage0Facts2 : List SFact := mmpm_node_rppmmpStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpStage0Facts1
theorem mmpm_node_rppmmpStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts1 mmpm_node_rppmmpStage0SignData2 = some mmpm_node_rppmmpStage0Facts2 := by
  decide +kernel

def mmpm_node_rppmmpStage0SignData3 : List SignStep := (mmpm_node_rppmmpStage0.signs.drop 16).take 8
def mmpm_node_rppmmpStage0Facts3 : List SFact := mmpm_node_rppmmpStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpStage0Facts2
theorem mmpm_node_rppmmpStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts2 mmpm_node_rppmmpStage0SignData3 = some mmpm_node_rppmmpStage0Facts3 := by
  decide +kernel

def mmpm_node_rppmmpStage0SignData4 : List SignStep := (mmpm_node_rppmmpStage0.signs.drop 24).take 4
def mmpm_node_rppmmpStage0Facts4 : List SFact := mmpm_node_rppmmpStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpStage0Facts3
theorem mmpm_node_rppmmpStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts3 mmpm_node_rppmmpStage0SignData4 = some mmpm_node_rppmmpStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rppmmpStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts0 mmpm_node_rppmmpStage0.signs = some mmpm_node_rppmmpStage0Facts4 := by
  let chunks := mmpm_node_rppmmpStage0SignData1 ++ (mmpm_node_rppmmpStage0SignData2 ++ (mmpm_node_rppmmpStage0SignData3 ++ (mmpm_node_rppmmpStage0SignData4)))
  have hSteps : chunks = mmpm_node_rppmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts0 steps = some mmpm_node_rppmmpStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rppmmpStage0Signs1_checked (replaySigns_compose mmpm_node_rppmmpStage0Signs2_checked (replaySigns_compose mmpm_node_rppmmpStage0Signs3_checked (mmpm_node_rppmmpStage0Signs4_checked))))

theorem mmpm_node_rppmmpStage0Seeds0_checked :
    (listSlice mmpm_node_rppmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage0Seeds1_checked :
    (listSlice mmpm_node_rppmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage0Seeds2_checked :
    (listSlice mmpm_node_rppmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage0Seeds3_checked :
    (listSlice mmpm_node_rppmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage0Seeds4_checked :
    (listSlice mmpm_node_rppmmpStage0.area.seeds (32,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage0Seeds_checked : mmpm_node_rppmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmpStage0Seeds0_checked, mmpm_node_rppmmpStage0Seeds1_checked, mmpm_node_rppmmpStage0Seeds2_checked, mmpm_node_rppmmpStage0Seeds3_checked, mmpm_node_rppmmpStage0Seeds4_checked]

def mmpm_node_rppmmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (918456253) 3906250000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (279) 1000))⟩,
    ⟨48, true, ((mkRat (2616218543) 6250000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨38, false, ((mkRat (78889992371) 125000000000))⟩,
    ⟨39, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨478, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨16, true, ((mkRat (23711) 250000))⟩,
    ⟨46, true, ((mkRat (100701) 500000))⟩,
    ⟨348, true, ((mkRat (132743) 1000000))⟩,
    ⟨134, true, ((mkRat (361087) 1000000))⟩,
    ⟨349, true, ((mkRat (67089) 500000))⟩,
    ⟨13, false, ((mkRat (104667) 125000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨24, false, ((mkRat (104667) 125000))⟩,
    ⟨346, true, ((mkRat (72707) 500000))⟩,
    ⟨367, true, ((mkRat (172587) 1000000))⟩,
    ⟨67, true, ((mkRat (121393) 1000000))⟩,
    ⟨467, true, ((mkRat (40673) 100000))⟩,
    ⟨348, true, ((mkRat (134411) 1000000))⟩,
    ⟨349, true, ((mkRat (8403) 62500))⟩,
    ⟨17, true, ((mkRat (370319) 1000000))⟩,
    ⟨348, true, ((mkRat (146193) 1000000))⟩,
    ⟨49, true, ((mkRat (28863) 125000))⟩,
    ⟨349, true, ((mkRat (141827) 1000000))⟩,
    ⟨49, true, ((mkRat (237583) 1000000))⟩,
    ⟨348, true, ((mkRat (37147) 250000))⟩,
    ⟨349, true, ((mkRat (17953) 125000))⟩,
    ⟨49, true, ((mkRat (23921) 100000))⟩,
    ⟨348, true, ((mkRat (149171) 1000000))⟩,
    ⟨349, true, ((mkRat (144067) 1000000))⟩,
    ⟨49, true, ((mkRat (239611) 1000000))⟩,
    ⟨348, true, ((mkRat (29863) 200000))⟩,
    ⟨349, true, ((mkRat (144177) 1000000))⟩,
    ⟨49, true, ((mkRat (23971) 100000))⟩,
    ⟨348, true, ((mkRat (149351) 1000000))⟩,
    ⟨349, true, ((mkRat (36051) 250000))⟩,
    ⟨49, true, ((mkRat (47947) 200000))⟩,
    ⟨348, true, ((mkRat (149359) 1000000))⟩,
    ⟨349, true, ((mkRat (144211) 1000000))⟩,
    ⟨18, true, ((mkRat (63331) 250000))⟩,
    ⟨49, true, ((mkRat (239741) 1000000))⟩,
    ⟨16, true, ((mkRat (48763) 500000))⟩,
    ⟨348, true, ((mkRat (74681) 500000))⟩,
    ⟨349, true, ((mkRat (144213) 1000000))⟩]
theorem mmpm_node_rppmmpStage0Records_eq : mmpm_node_rppmmpStage0Records = mmpm_node_rppmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmmpStage0Area0_checked :
    mmpm_node_rppmmpStage0.area.checkSlice .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts4 mmpm_node_rppmmpStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage0Area1_checked :
    mmpm_node_rppmmpStage0.area.checkSlice .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts4 mmpm_node_rppmmpStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage0Area2_checked :
    mmpm_node_rppmmpStage0.area.checkSlice .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts4 mmpm_node_rppmmpStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage0Area3_checked :
    mmpm_node_rppmmpStage0.area.checkSlice .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts4 mmpm_node_rppmmpStage0Records (36,3) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage0Area_checked :
    mmpm_node_rppmmpStage0.area.check .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 3)] mmpm_node_rppmmpStage0Records_eq (by decide +kernel) mmpm_node_rppmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmpStage0Area0_checked, mmpm_node_rppmmpStage0Area1_checked, mmpm_node_rppmmpStage0Area2_checked, mmpm_node_rppmmpStage0Area3_checked]

theorem mmpm_node_rppmmpStage0Factors0_checked :
    (listSlice mmpm_node_rppmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts4 mmpm_node_rppmmpStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage0Factors1_checked :
    (listSlice mmpm_node_rppmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts4 mmpm_node_rppmmpStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage0Factors2_checked :
    (listSlice mmpm_node_rppmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts4 mmpm_node_rppmmpStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage0Factors_checked : mmpm_node_rppmmpStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts4 mmpm_node_rppmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmpStage0Factors0_checked, mmpm_node_rppmmpStage0Factors1_checked, mmpm_node_rppmmpStage0Factors2_checked]

def mmpm_node_rppmmpStage0CutData1 : List Cut := (mmpm_node_rppmmpStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rppmmpStage0CutBox1 : Box := [((mkRat (6383) 15625), (mkRat (104667) 125000)), ((mkRat (6383) 15625), (mkRat (104667) 125000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (883411) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rppmmpStage0Cut1_checked : fastRefineBox (mmpm_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0CutData1 = some mmpm_node_rppmmpStage0CutBox1 := by
  decide +kernel

def mmpm_node_rppmmpStage0CutData2 : List Cut := (mmpm_node_rppmmpStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rppmmpStage0CutBox2 : Box := [((mkRat (6383) 15625), (mkRat (350433) 500000)), ((mkRat (6383) 15625), (mkRat (104667) 125000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (80793) 100000)), ((mkRat (55533) 500000), (mkRat (425501) 500000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rppmmpStage0Cut2_checked : fastRefineBox (mmpm_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage0CutBox1 mmpm_node_rppmmpStage0CutData2 = some mmpm_node_rppmmpStage0CutBox2 := by
  decide +kernel

def mmpm_node_rppmmpStage0CutData3 : List Cut := (mmpm_node_rppmmpStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rppmmpStage0CutBox3 : Box := [((mkRat (6383) 15625), (mkRat (350433) 500000)), ((mkRat (6383) 15625), (mkRat (104667) 125000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2783) 20000), (mkRat (80793) 100000)), ((mkRat (55533) 500000), (mkRat (16983) 31250)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (117557) 200000), (mkRat (448253) 500000)), ((mkRat (93519) 250000), (mkRat (686141) 1000000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rppmmpStage0Cut3_checked : fastRefineBox (mmpm_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage0CutBox2 mmpm_node_rppmmpStage0CutData3 = some mmpm_node_rppmmpStage0CutBox3 := by
  decide +kernel

def mmpm_node_rppmmpStage0CutData4 : List Cut := (mmpm_node_rppmmpStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rppmmpStage0CutBox4 : Box := [((mkRat (6383) 15625), (mkRat (350433) 500000)), ((mkRat (6383) 15625), (mkRat (104667) 125000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (46137) 200000), (mkRat (80793) 100000)), ((mkRat (55533) 500000), (mkRat (16983) 31250)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (117557) 200000), (mkRat (448253) 500000)), ((mkRat (93519) 250000), (mkRat (686141) 1000000)), ((mkRat (375057) 1000000), (mkRat (21547) 31250)), ((mkRat (72191) 125000), (mkRat (895381) 1000000))]
theorem mmpm_node_rppmmpStage0Cut4_checked : fastRefineBox (mmpm_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage0CutBox3 mmpm_node_rppmmpStage0CutData4 = some mmpm_node_rppmmpStage0CutBox4 := by
  decide +kernel

def mmpm_node_rppmmpStage0CutData5 : List Cut := (mmpm_node_rppmmpStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rppmmpStage0CutBox5 : Box := [((mkRat (6383) 15625), (mkRat (350433) 500000)), ((mkRat (6383) 15625), (mkRat (350433) 500000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (46137) 200000), (mkRat (80793) 100000)), ((mkRat (291) 2500), (mkRat (248387) 500000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (117557) 200000), (mkRat (448253) 500000)), ((mkRat (212101) 500000), (mkRat (686141) 1000000)), ((mkRat (375057) 1000000), (mkRat (21547) 31250)), ((mkRat (42447) 62500), (mkRat (895381) 1000000))]
theorem mmpm_node_rppmmpStage0Cut5_checked : fastRefineBox (mmpm_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage0CutBox4 mmpm_node_rppmmpStage0CutData5 = some mmpm_node_rppmmpStage0CutBox5 := by
  decide +kernel

def mmpm_node_rppmmpStage0CutData6 : List Cut := (mmpm_node_rppmmpStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rppmmpStage0CutBox6 : Box := [((mkRat (6383) 15625), (mkRat (350433) 500000)), ((mkRat (84819) 200000), (mkRat (350433) 500000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (46137) 200000), (mkRat (80793) 100000)), ((mkRat (291) 2500), (mkRat (248387) 500000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (117557) 200000), (mkRat (448253) 500000)), ((mkRat (212101) 500000), (mkRat (686141) 1000000)), ((mkRat (375057) 1000000), (mkRat (21547) 31250)), ((mkRat (42447) 62500), (mkRat (895381) 1000000))]
theorem mmpm_node_rppmmpStage0Cut6_checked : fastRefineBox (mmpm_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage0CutBox5 mmpm_node_rppmmpStage0CutData6 = some mmpm_node_rppmmpStage0CutBox6 := by
  decide +kernel

def mmpm_node_rppmmpStage0CutData7 : List Cut := (mmpm_node_rppmmpStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rppmmpStage0CutBox7 : Box := [((mkRat (6383) 15625), (mkRat (344293) 500000)), ((mkRat (84819) 200000), (mkRat (350433) 500000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (46137) 200000), (mkRat (801009) 1000000)), ((mkRat (33173) 250000), (mkRat (248387) 500000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (117557) 200000), (mkRat (448253) 500000)), ((mkRat (212101) 500000), (mkRat (686141) 1000000)), ((mkRat (375057) 1000000), (mkRat (21547) 31250)), ((mkRat (42447) 62500), (mkRat (895381) 1000000))]
theorem mmpm_node_rppmmpStage0Cut7_checked : fastRefineBox (mmpm_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage0CutBox6 mmpm_node_rppmmpStage0CutData7 = some mmpm_node_rppmmpStage0CutBox7 := by
  decide +kernel

def mmpm_node_rppmmpStage0CutData8 : List Cut := (mmpm_node_rppmmpStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rppmmpStage0CutBox8 : Box := [((mkRat (6383) 15625), (mkRat (344293) 500000)), ((mkRat (84819) 200000), (mkRat (350433) 500000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (46137) 200000), (mkRat (801009) 1000000)), ((mkRat (33173) 250000), (mkRat (248387) 500000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (62659) 100000), (mkRat (223193) 250000)), ((mkRat (212101) 500000), (mkRat (135663) 200000)), ((mkRat (375057) 1000000), (mkRat (135663) 200000)), ((mkRat (42447) 62500), (mkRat (223193) 250000))]
theorem mmpm_node_rppmmpStage0Cut8_checked : fastRefineBox (mmpm_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage0CutBox7 mmpm_node_rppmmpStage0CutData8 = some mmpm_node_rppmmpStage0CutBox8 := by
  decide +kernel

def mmpm_node_rppmmpStage0CutData9 : List Cut := (mmpm_node_rppmmpStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rppmmpStage0CutBox9 : Box := [((mkRat (6383) 15625), (mkRat (344293) 500000)), ((mkRat (84819) 200000), (mkRat (350433) 500000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (259677) 1000000), (mkRat (801009) 1000000)), ((mkRat (33173) 250000), (mkRat (234333) 500000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (62659) 100000), (mkRat (223193) 250000)), ((mkRat (212101) 500000), (mkRat (135663) 200000)), ((mkRat (101549) 250000), (mkRat (135663) 200000)), ((mkRat (714503) 1000000), (mkRat (223193) 250000))]
theorem mmpm_node_rppmmpStage0Cut9_checked : fastRefineBox (mmpm_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage0CutBox8 mmpm_node_rppmmpStage0CutData9 = some mmpm_node_rppmmpStage0CutBox9 := by
  decide +kernel

def mmpm_node_rppmmpStage0CutData10 : List Cut := (mmpm_node_rppmmpStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rppmmpStage0CutBox10 : Box := [((mkRat (84819) 200000), (mkRat (344293) 500000)), ((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (259677) 1000000), (mkRat (801009) 1000000)), ((mkRat (33173) 250000), (mkRat (234333) 500000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (62659) 100000), (mkRat (223193) 250000)), ((mkRat (436611) 1000000), (mkRat (135663) 200000)), ((mkRat (101549) 250000), (mkRat (135663) 200000)), ((mkRat (714503) 1000000), (mkRat (223193) 250000))]
theorem mmpm_node_rppmmpStage0Cut10_checked : fastRefineBox (mmpm_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage0CutBox9 mmpm_node_rppmmpStage0CutData10 = some mmpm_node_rppmmpStage0CutBox10 := by
  decide +kernel

def mmpm_node_rppmmpStage0CutData11 : List Cut := (mmpm_node_rppmmpStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rppmmpStage0CutBox11 : Box := [((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (259677) 1000000), (mkRat (801009) 1000000)), ((mkRat (33173) 250000), (mkRat (234333) 500000)), ((mkRat (37497) 40000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (62659) 100000), (mkRat (223193) 250000)), ((mkRat (436611) 1000000), (mkRat (135663) 200000)), ((mkRat (101549) 250000), (mkRat (135663) 200000)), ((mkRat (714503) 1000000), (mkRat (223193) 250000))]
theorem mmpm_node_rppmmpStage0Cut11_checked : fastRefineBox (mmpm_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage0CutBox10 mmpm_node_rppmmpStage0CutData11 = some mmpm_node_rppmmpStage0CutBox11 := by
  decide +kernel

def mmpm_node_rppmmpStage0CutData12 : List Cut := (mmpm_node_rppmmpStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rppmmpStage0CutBox12 : Box := [((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (259677) 1000000), (mkRat (50029) 62500)), ((mkRat (135059) 1000000), (mkRat (234333) 500000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (62659) 100000), (mkRat (892479) 1000000)), ((mkRat (436611) 1000000), (mkRat (135663) 200000)), ((mkRat (101549) 250000), (mkRat (135663) 200000)), ((mkRat (714503) 1000000), (mkRat (223193) 250000))]
theorem mmpm_node_rppmmpStage0Cut12_checked : fastRefineBox (mmpm_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage0CutBox11 mmpm_node_rppmmpStage0CutData12 = some mmpm_node_rppmmpStage0CutBox12 := by
  decide +kernel

def mmpm_node_rppmmpStage0CutData13 : List Cut := (mmpm_node_rppmmpStage0.coordinate.updates.drop 60).take 5
def mmpm_node_rppmmpStage0CutBox13 : Box := [((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (259677) 1000000), (mkRat (50029) 62500)), ((mkRat (135059) 1000000), (mkRat (234333) 500000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (157577) 250000), (mkRat (892479) 1000000)), ((mkRat (436611) 1000000), (mkRat (135487) 200000)), ((mkRat (409311) 1000000), (mkRat (135487) 200000)), ((mkRat (714503) 1000000), (mkRat (892479) 1000000))]
theorem mmpm_node_rppmmpStage0Cut13_checked : fastRefineBox (mmpm_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage0CutBox12 mmpm_node_rppmmpStage0CutData13 = some mmpm_node_rppmmpStage0CutBox13 := by
  decide +kernel

def mmpm_node_rppmmpStage0CutData14 : List Cut := (mmpm_node_rppmmpStage0.coordinate.updates.drop 65).take 5
def mmpm_node_rppmmpStage0CutBox14 : Box := [((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (52589) 200000), (mkRat (50029) 62500)), ((mkRat (135059) 1000000), (mkRat (116369) 250000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (157577) 250000), (mkRat (892479) 1000000)), ((mkRat (87551) 200000), (mkRat (135487) 200000)), ((mkRat (409311) 1000000), (mkRat (135487) 200000)), ((mkRat (751611) 1000000), (mkRat (892479) 1000000))]
theorem mmpm_node_rppmmpStage0Cut14_checked : fastRefineBox (mmpm_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage0CutBox13 mmpm_node_rppmmpStage0CutData14 = some mmpm_node_rppmmpStage0CutBox14 := by
  decide +kernel

theorem mmpm_node_rppmmpStage0Cuts_checked :
    fastRefineBox (mmpm_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0.coordinate.updates = some mmpm_node_rppmmpStage0.coordinate.final := by
  let chunks := mmpm_node_rppmmpStage0CutData1 ++ (mmpm_node_rppmmpStage0CutData2 ++ (mmpm_node_rppmmpStage0CutData3 ++ (mmpm_node_rppmmpStage0CutData4 ++ (mmpm_node_rppmmpStage0CutData5 ++ (mmpm_node_rppmmpStage0CutData6 ++ (mmpm_node_rppmmpStage0CutData7 ++ (mmpm_node_rppmmpStage0CutData8 ++ (mmpm_node_rppmmpStage0CutData9 ++ (mmpm_node_rppmmpStage0CutData10 ++ (mmpm_node_rppmmpStage0CutData11 ++ (mmpm_node_rppmmpStage0CutData12 ++ (mmpm_node_rppmmpStage0CutData13 ++ (mmpm_node_rppmmpStage0CutData14)))))))))))))
  have hUpdates : chunks = mmpm_node_rppmmpStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rppmmpStage0CutBox14 = mmpm_node_rppmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage0Input updates = some mmpm_node_rppmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rppmmpStage0Cut1_checked (fastRefineBox_compose mmpm_node_rppmmpStage0Cut2_checked (fastRefineBox_compose mmpm_node_rppmmpStage0Cut3_checked (fastRefineBox_compose mmpm_node_rppmmpStage0Cut4_checked (fastRefineBox_compose mmpm_node_rppmmpStage0Cut5_checked (fastRefineBox_compose mmpm_node_rppmmpStage0Cut6_checked (fastRefineBox_compose mmpm_node_rppmmpStage0Cut7_checked (fastRefineBox_compose mmpm_node_rppmmpStage0Cut8_checked (fastRefineBox_compose mmpm_node_rppmmpStage0Cut9_checked (fastRefineBox_compose mmpm_node_rppmmpStage0Cut10_checked (fastRefineBox_compose mmpm_node_rppmmpStage0Cut11_checked (fastRefineBox_compose mmpm_node_rppmmpStage0Cut12_checked (fastRefineBox_compose mmpm_node_rppmmpStage0Cut13_checked (mmpm_node_rppmmpStage0Cut14_checked)))))))))))))))

theorem mmpm_node_rppmmpStage0Coordinate_checked :
    mmpm_node_rppmmpStage0.coordinate.check .mmpm mmpm_node_rppmmpStage0Input mmpm_node_rppmmpStage0Facts4 mmpm_node_rppmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rppmmpStage0Factors_checked mmpm_node_rppmmpStage0Cuts_checked

theorem mmpm_node_rppmmpStage0_checked : mmpm_node_rppmmpStage0.check .mmpm mmpm_node_rppmmpStage0Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rppmmpStage0Signs_checked mmpm_node_rppmmpStage0Area_checked (mmpm_node_rppmmpStage0Records_eq ▸ mmpm_node_rppmmpStage0Coordinate_checked)

def mmpm_node_rppmmpStage1Input : Box := [((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (52589) 200000), (mkRat (50029) 62500)), ((mkRat (135059) 1000000), (mkRat (116369) 250000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (157577) 250000), (mkRat (892479) 1000000)), ((mkRat (87551) 200000), (mkRat (135487) 200000)), ((mkRat (409311) 1000000), (mkRat (135487) 200000)), ((mkRat (751611) 1000000), (mkRat (892479) 1000000))]

def mmpm_node_rppmmpStage1Facts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rppmmpStage1SignData1 : List SignStep := (mmpm_node_rppmmpStage1.signs.drop 0).take 8
def mmpm_node_rppmmpStage1Facts1 : List SFact := mmpm_node_rppmmpStage1SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpStage1Facts0
theorem mmpm_node_rppmmpStage1Signs1_checked :
    replaySigns .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts0 mmpm_node_rppmmpStage1SignData1 = some mmpm_node_rppmmpStage1Facts1 := by
  decide +kernel

def mmpm_node_rppmmpStage1SignData2 : List SignStep := (mmpm_node_rppmmpStage1.signs.drop 8).take 8
def mmpm_node_rppmmpStage1Facts2 : List SFact := mmpm_node_rppmmpStage1SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpStage1Facts1
theorem mmpm_node_rppmmpStage1Signs2_checked :
    replaySigns .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts1 mmpm_node_rppmmpStage1SignData2 = some mmpm_node_rppmmpStage1Facts2 := by
  decide +kernel

def mmpm_node_rppmmpStage1SignData3 : List SignStep := (mmpm_node_rppmmpStage1.signs.drop 16).take 8
def mmpm_node_rppmmpStage1Facts3 : List SFact := mmpm_node_rppmmpStage1SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpStage1Facts2
theorem mmpm_node_rppmmpStage1Signs3_checked :
    replaySigns .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts2 mmpm_node_rppmmpStage1SignData3 = some mmpm_node_rppmmpStage1Facts3 := by
  decide +kernel

def mmpm_node_rppmmpStage1SignData4 : List SignStep := (mmpm_node_rppmmpStage1.signs.drop 24).take 4
def mmpm_node_rppmmpStage1Facts4 : List SFact := mmpm_node_rppmmpStage1SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpStage1Facts3
theorem mmpm_node_rppmmpStage1Signs4_checked :
    replaySigns .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts3 mmpm_node_rppmmpStage1SignData4 = some mmpm_node_rppmmpStage1Facts4 := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Signs_checked :
    replaySigns .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts0 mmpm_node_rppmmpStage1.signs = some mmpm_node_rppmmpStage1Facts4 := by
  let chunks := mmpm_node_rppmmpStage1SignData1 ++ (mmpm_node_rppmmpStage1SignData2 ++ (mmpm_node_rppmmpStage1SignData3 ++ (mmpm_node_rppmmpStage1SignData4)))
  have hSteps : chunks = mmpm_node_rppmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts0 steps = some mmpm_node_rppmmpStage1Facts4)
    hSteps (replaySigns_compose mmpm_node_rppmmpStage1Signs1_checked (replaySigns_compose mmpm_node_rppmmpStage1Signs2_checked (replaySigns_compose mmpm_node_rppmmpStage1Signs3_checked (mmpm_node_rppmmpStage1Signs4_checked))))

theorem mmpm_node_rppmmpStage1Seeds0_checked :
    (listSlice mmpm_node_rppmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Seeds1_checked :
    (listSlice mmpm_node_rppmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Seeds2_checked :
    (listSlice mmpm_node_rppmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Seeds3_checked :
    (listSlice mmpm_node_rppmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Seeds4_checked :
    (listSlice mmpm_node_rppmmpStage1.area.seeds (32,5)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Seeds_checked : mmpm_node_rppmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmpStage1Seeds0_checked, mmpm_node_rppmmpStage1Seeds1_checked, mmpm_node_rppmmpStage1Seeds2_checked, mmpm_node_rppmmpStage1Seeds3_checked, mmpm_node_rppmmpStage1Seeds4_checked]

def mmpm_node_rppmmpStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (216607398921) 1000000000000))⟩,
    ⟨13, true, ((mkRat (465411) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (240235200511) 250000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨49, true, ((mkRat (116463402657) 500000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (7091560321) 10000000000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (343603) 500000))⟩,
    ⟨23, false, ((mkRat (33953817651) 250000000000))⟩,
    ⟨34, false, ((mkRat (981759066519) 1000000000000))⟩,
    ⟨37, false, ((mkRat (34935692677) 40000000000))⟩,
    ⟨39, false, ((mkRat (837197865651) 1000000000000))⟩,
    ⟨47, false, ((mkRat (34935692677) 40000000000))⟩,
    ⟨48, false, ((mkRat (166671249491) 200000000000))⟩,
    ⟨123, false, ((mkRat (114838451477) 250000000000))⟩,
    ⟨134, false, ((mkRat (18746180849) 31250000000))⟩,
    ⟨147, false, ((mkRat (235419630587) 500000000000))⟩,
    ⟨347, false, ((mkRat (748122933481) 1000000000000))⟩,
    ⟨379, false, ((mkRat (510911134349) 1000000000000))⟩,
    ⟨478, false, ((mkRat (97261750509) 200000000000))⟩,
    ⟨16, true, ((mkRat (863) 6250))⟩,
    ⟨348, true, ((mkRat (28651) 200000))⟩,
    ⟨134, true, ((mkRat (5951) 15625))⟩,
    ⟨349, true, ((mkRat (73639) 500000))⟩,
    ⟨149, true, ((mkRat (10227) 100000))⟩,
    ⟨349, true, ((mkRat (160113) 1000000))⟩,
    ⟨79, true, ((mkRat (264383) 1000000))⟩,
    ⟨47, true, ((mkRat (195387) 250000))⟩,
    ⟨37, true, ((mkRat (195387) 250000))⟩,
    ⟨49, true, ((mkRat (56771) 200000))⟩,
    ⟨147, true, ((mkRat (28827) 100000))⟩,
    ⟨379, false, ((mkRat (49501) 100000))⟩,
    ⟨38, true, ((mkRat (9787) 31250))⟩,
    ⟨149, true, ((mkRat (103591) 1000000))⟩,
    ⟨349, false, ((mkRat (339677) 1000000))⟩,
    ⟨379, true, ((mkRat (293299) 1000000))⟩,
    ⟨789, true, ((mkRat (47179) 500000))⟩,
    ⟨49, false, ((mkRat (509999) 1000000))⟩,
    ⟨39, false, ((mkRat (836523) 1000000))⟩,
    ⟨149, true, ((mkRat (109041) 1000000))⟩,
    ⟨348, true, ((mkRat (80233) 500000))⟩,
    ⟨349, true, ((mkRat (32681) 200000))⟩,
    ⟨147, true, ((mkRat (295041) 1000000))⟩,
    ⟨348, true, ((mkRat (21001) 125000))⟩,
    ⟨134, true, ((mkRat (398513) 1000000))⟩,
    ⟨49, true, ((mkRat (290161) 1000000))⟩,
    ⟨349, true, ((mkRat (33147) 200000))⟩,
    ⟨149, true, ((mkRat (114901) 1000000))⟩,
    ⟨789, true, ((mkRat (26441) 250000))⟩,
    ⟨79, true, ((mkRat (1333) 5000))⟩,
    ⟨89, true, ((mkRat (4127) 12500))⟩,
    ⟨147, true, ((mkRat (300901) 1000000))⟩,
    ⟨379, true, ((mkRat (295061) 1000000))⟩,
    ⟨39, false, ((mkRat (835709) 1000000))⟩,
    ⟨49, true, ((mkRat (58519) 200000))⟩,
    ⟨149, true, ((mkRat (116199) 1000000))⟩,
    ⟨147, true, ((mkRat (302199) 1000000))⟩,
    ⟨348, true, ((mkRat (33809) 200000))⟩,
    ⟨134, true, ((mkRat (406389) 1000000))⟩,
    ⟨349, true, ((mkRat (16659) 100000))⟩,
    ⟨149, true, ((mkRat (117811) 1000000))⟩,
    ⟨789, true, ((mkRat (108821) 1000000))⟩,
    ⟨79, true, ((mkRat (266873) 1000000))⟩,
    ⟨89, true, ((mkRat (334087) 1000000))⟩,
    ⟨147, true, ((mkRat (303811) 1000000))⟩,
    ⟨379, true, ((mkRat (147639) 500000))⟩,
    ⟨39, false, ((mkRat (167117) 200000))⟩,
    ⟨49, true, ((mkRat (18343) 62500))⟩,
    ⟨149, true, ((mkRat (11817) 100000))⟩,
    ⟨147, true, ((mkRat (30417) 100000))⟩,
    ⟨348, true, ((mkRat (169391) 1000000))⟩,
    ⟨134, true, ((mkRat (408557) 1000000))⟩,
    ⟨349, true, ((mkRat (166893) 1000000))⟩,
    ⟨149, true, ((mkRat (118643) 1000000))⟩,
    ⟨789, true, ((mkRat (109587) 1000000))⟩,
    ⟨79, true, ((mkRat (133453) 500000))⟩,
    ⟨89, true, ((mkRat (335071) 1000000))⟩,
    ⟨147, true, ((mkRat (304643) 1000000))⟩,
    ⟨379, true, ((mkRat (295587) 1000000))⟩,
    ⟨39, false, ((mkRat (835541) 1000000))⟩,
    ⟨49, true, ((mkRat (58761) 200000))⟩,
    ⟨149, true, ((mkRat (29687) 250000))⟩,
    ⟨147, true, ((mkRat (76187) 250000))⟩,
    ⟨348, true, ((mkRat (169513) 1000000))⟩,
    ⟨134, true, ((mkRat (409193) 1000000))⟩,
    ⟨349, true, ((mkRat (167) 1000))⟩,
    ⟨149, true, ((mkRat (59447) 500000))⟩,
    ⟨789, true, ((mkRat (27443) 250000))⟩,
    ⟨79, true, ((mkRat (133477) 500000))⟩,
    ⟨89, true, ((mkRat (83827) 250000))⟩,
    ⟨147, true, ((mkRat (152447) 500000))⟩,
    ⟨379, true, ((mkRat (73943) 250000))⟩,
    ⟨39, false, ((mkRat (417763) 500000))⟩,
    ⟨49, true, ((mkRat (73479) 250000))⟩,
    ⟨149, true, ((mkRat (118927) 1000000))⟩,
    ⟨147, true, ((mkRat (304927) 1000000))⟩,
    ⟨348, true, ((mkRat (42389) 250000))⟩,
    ⟨134, true, ((mkRat (40939) 100000))⟩,
    ⟨349, true, ((mkRat (83519) 500000))⟩,
    ⟨149, true, ((mkRat (59487) 500000))⟩,
    ⟨789, true, ((mkRat (1716) 15625))⟩,
    ⟨79, true, ((mkRat (266983) 1000000))⟩,
    ⟨89, true, ((mkRat (2683) 8000))⟩,
    ⟨147, true, ((mkRat (152487) 500000))⟩,
    ⟨379, true, ((mkRat (18489) 62500))⟩,
    ⟨39, false, ((mkRat (2611) 3125))⟩,
    ⟨49, true, ((mkRat (73489) 250000))⟩,
    ⟨149, true, ((mkRat (23797) 200000))⟩,
    ⟨147, true, ((mkRat (60997) 200000))⟩,
    ⟨348, true, ((mkRat (42393) 250000))⟩,
    ⟨134, true, ((mkRat (204727) 500000))⟩,
    ⟨349, true, ((mkRat (41763) 250000))⟩,
    ⟨149, true, ((mkRat (119001) 1000000))⟩,
    ⟨789, true, ((mkRat (109841) 1000000))⟩,
    ⟨79, true, ((mkRat (266991) 1000000))⟩,
    ⟨89, true, ((mkRat (335397) 1000000))⟩,
    ⟨147, true, ((mkRat (305001) 1000000))⟩,
    ⟨379, true, ((mkRat (295841) 1000000))⟩,
    ⟨478, true, ((mkRat (295841) 1000000))⟩,
    ⟨38, false, ((mkRat (284483) 500000))⟩,
    ⟨39, false, ((mkRat (417759) 500000))⟩,
    ⟨49, true, ((mkRat (293971) 1000000))⟩,
    ⟨149, true, ((mkRat (29751) 250000))⟩,
    ⟨147, true, ((mkRat (76251) 250000))⟩,
    ⟨348, true, ((mkRat (84789) 500000))⟩,
    ⟨134, true, ((mkRat (16379) 40000))⟩,
    ⟨349, true, ((mkRat (167057) 1000000))⟩,
    ⟨149, true, ((mkRat (11901) 100000))⟩,
    ⟨789, true, ((mkRat (109847) 1000000))⟩,
    ⟨79, true, ((mkRat (133497) 500000))⟩,
    ⟨89, true, ((mkRat (67081) 200000))⟩,
    ⟨48, true, ((mkRat (35097) 62500))⟩,
    ⟨147, true, ((mkRat (30501) 100000))⟩,
    ⟨379, true, ((mkRat (295847) 1000000))⟩,
    ⟨478, true, ((mkRat (295847) 1000000))⟩,
    ⟨38, false, ((mkRat (568957) 1000000))⟩,
    ⟨49, true, ((mkRat (36747) 125000))⟩,
    ⟨149, true, ((mkRat (119011) 1000000))⟩,
    ⟨147, true, ((mkRat (305011) 1000000))⟩,
    ⟨46, true, ((mkRat (124431) 500000))⟩,
    ⟨348, true, ((mkRat (169579) 1000000))⟩,
    ⟨134, true, ((mkRat (409483) 1000000))⟩,
    ⟨349, true, ((mkRat (83529) 500000))⟩,
    ⟨149, true, ((mkRat (119013) 1000000))⟩,
    ⟨789, true, ((mkRat (109849) 1000000))⟩,
    ⟨147, true, ((mkRat (305013) 1000000))⟩,
    ⟨379, true, ((mkRat (295849) 1000000))⟩,
    ⟨478, true, ((mkRat (295849) 1000000))⟩,
    ⟨346, true, ((mkRat (9273) 50000))⟩,
    ⟨367, true, ((mkRat (10669) 50000))⟩,
    ⟨38, false, ((mkRat (284477) 500000))⟩,
    ⟨348, false, ((mkRat (179637) 500000))⟩,
    ⟨39, false, ((mkRat (835517) 1000000))⟩,
    ⟨49, true, ((mkRat (293977) 1000000))⟩,
    ⟨67, true, ((mkRat (142951) 1000000))⟩,
    ⟨348, true, ((mkRat (8479) 50000))⟩,
    ⟨134, true, ((mkRat (81897) 200000))⟩,
    ⟨349, true, ((mkRat (167059) 1000000))⟩,
    ⟨149, true, ((mkRat (59507) 500000))⟩,
    ⟨147, true, ((mkRat (152507) 500000))⟩,
    ⟨467, true, ((mkRat (465589) 1000000))⟩,
    ⟨49, true, ((mkRat (146989) 500000))⟩]
theorem mmpm_node_rppmmpStage1Records_eq : mmpm_node_rppmmpStage1Records = mmpm_node_rppmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmmpStage1Area0_checked :
    mmpm_node_rppmmpStage1.area.checkSlice .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 mmpm_node_rppmmpStage1Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Area1_checked :
    mmpm_node_rppmmpStage1.area.checkSlice .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 mmpm_node_rppmmpStage1Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Area2_checked :
    mmpm_node_rppmmpStage1.area.checkSlice .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 mmpm_node_rppmmpStage1Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Area3_checked :
    mmpm_node_rppmmpStage1.area.checkSlice .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 mmpm_node_rppmmpStage1Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Area4_checked :
    mmpm_node_rppmmpStage1.area.checkSlice .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 mmpm_node_rppmmpStage1Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Area5_checked :
    mmpm_node_rppmmpStage1.area.checkSlice .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 mmpm_node_rppmmpStage1Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Area6_checked :
    mmpm_node_rppmmpStage1.area.checkSlice .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 mmpm_node_rppmmpStage1Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Area7_checked :
    mmpm_node_rppmmpStage1.area.checkSlice .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 mmpm_node_rppmmpStage1Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Area8_checked :
    mmpm_node_rppmmpStage1.area.checkSlice .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 mmpm_node_rppmmpStage1Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Area9_checked :
    mmpm_node_rppmmpStage1.area.checkSlice .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 mmpm_node_rppmmpStage1Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Area10_checked :
    mmpm_node_rppmmpStage1.area.checkSlice .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 mmpm_node_rppmmpStage1Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Area11_checked :
    mmpm_node_rppmmpStage1.area.checkSlice .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 mmpm_node_rppmmpStage1Records (132,10) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Area_checked :
    mmpm_node_rppmmpStage1.area.check .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 10)] mmpm_node_rppmmpStage1Records_eq (by decide +kernel) mmpm_node_rppmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmpStage1Area0_checked, mmpm_node_rppmmpStage1Area1_checked, mmpm_node_rppmmpStage1Area2_checked, mmpm_node_rppmmpStage1Area3_checked, mmpm_node_rppmmpStage1Area4_checked, mmpm_node_rppmmpStage1Area5_checked, mmpm_node_rppmmpStage1Area6_checked, mmpm_node_rppmmpStage1Area7_checked, mmpm_node_rppmmpStage1Area8_checked, mmpm_node_rppmmpStage1Area9_checked, mmpm_node_rppmmpStage1Area10_checked, mmpm_node_rppmmpStage1Area11_checked]

theorem mmpm_node_rppmmpStage1Factors0_checked :
    (listSlice mmpm_node_rppmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 mmpm_node_rppmmpStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Factors1_checked :
    (listSlice mmpm_node_rppmmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 mmpm_node_rppmmpStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Factors2_checked :
    (listSlice mmpm_node_rppmmpStage1.coordinate.factors (16,5)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 mmpm_node_rppmmpStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Factors_checked : mmpm_node_rppmmpStage1.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 mmpm_node_rppmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmpStage1Factors0_checked, mmpm_node_rppmmpStage1Factors1_checked, mmpm_node_rppmmpStage1Factors2_checked]

def mmpm_node_rppmmpStage1CutData1 : List Cut := (mmpm_node_rppmmpStage1.coordinate.updates.drop 0).take 5
def mmpm_node_rppmmpStage1CutBox1 : Box := [((mkRat (235283) 500000), (mkRat (343603) 500000)), ((mkRat (235283) 500000), (mkRat (343603) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (52589) 200000), (mkRat (50029) 62500)), ((mkRat (135059) 1000000), (mkRat (116369) 250000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (157577) 250000), (mkRat (892479) 1000000)), ((mkRat (87551) 200000), (mkRat (135487) 200000)), ((mkRat (409311) 1000000), (mkRat (135487) 200000)), ((mkRat (751611) 1000000), (mkRat (892479) 1000000))]
theorem mmpm_node_rppmmpStage1Cut1_checked : fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1CutData1 = some mmpm_node_rppmmpStage1CutBox1 := by
  decide +kernel

def mmpm_node_rppmmpStage1CutData2 : List Cut := (mmpm_node_rppmmpStage1.coordinate.updates.drop 5).take 5
def mmpm_node_rppmmpStage1CutBox2 : Box := [((mkRat (235283) 500000), (mkRat (2053) 3125)), ((mkRat (235283) 500000), (mkRat (343603) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (52589) 200000), (mkRat (50029) 62500)), ((mkRat (13533) 100000), (mkRat (116369) 250000)), ((mkRat (234487) 250000), 1), ((mkRat (234487) 250000), 1), ((mkRat (157577) 250000), (mkRat (892479) 1000000)), ((mkRat (87551) 200000), (mkRat (135487) 200000)), ((mkRat (409311) 1000000), (mkRat (135487) 200000)), ((mkRat (751611) 1000000), (mkRat (892479) 1000000))]
theorem mmpm_node_rppmmpStage1Cut2_checked : fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1CutBox1 mmpm_node_rppmmpStage1CutData2 = some mmpm_node_rppmmpStage1CutBox2 := by
  decide +kernel

def mmpm_node_rppmmpStage1CutData3 : List Cut := (mmpm_node_rppmmpStage1.coordinate.updates.drop 10).take 5
def mmpm_node_rppmmpStage1CutBox3 : Box := [((mkRat (235283) 500000), (mkRat (2053) 3125)), ((mkRat (235283) 500000), (mkRat (343603) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (52589) 200000), (mkRat (94153) 125000)), ((mkRat (13533) 100000), (mkRat (230771) 500000)), ((mkRat (234487) 250000), 1), ((mkRat (234487) 250000), 1), ((mkRat (673603) 1000000), (mkRat (178489) 200000)), ((mkRat (87551) 200000), (mkRat (82231) 125000)), ((mkRat (409311) 1000000), (mkRat (135487) 200000)), ((mkRat (751611) 1000000), (mkRat (892479) 1000000))]
theorem mmpm_node_rppmmpStage1Cut3_checked : fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1CutBox2 mmpm_node_rppmmpStage1CutData3 = some mmpm_node_rppmmpStage1CutBox3 := by
  decide +kernel

def mmpm_node_rppmmpStage1CutData4 : List Cut := (mmpm_node_rppmmpStage1.coordinate.updates.drop 15).take 5
def mmpm_node_rppmmpStage1CutBox4 : Box := [((mkRat (235283) 500000), (mkRat (2053) 3125)), ((mkRat (235283) 500000), (mkRat (343603) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (269883) 1000000), (mkRat (94153) 125000)), ((mkRat (13533) 100000), (mkRat (230771) 500000)), ((mkRat (234487) 250000), 1), ((mkRat (234487) 250000), 1), ((mkRat (673603) 1000000), (mkRat (178489) 200000)), ((mkRat (219503) 500000), (mkRat (82231) 125000)), ((mkRat (43609) 100000), (mkRat (82231) 125000)), ((mkRat (751611) 1000000), (mkRat (178489) 200000))]
theorem mmpm_node_rppmmpStage1Cut4_checked : fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1CutBox3 mmpm_node_rppmmpStage1CutData4 = some mmpm_node_rppmmpStage1CutBox4 := by
  decide +kernel

def mmpm_node_rppmmpStage1CutData5 : List Cut := (mmpm_node_rppmmpStage1.coordinate.updates.drop 20).take 5
def mmpm_node_rppmmpStage1CutBox5 : Box := [((mkRat (235283) 500000), (mkRat (2053) 3125)), ((mkRat (235283) 500000), (mkRat (2053) 3125)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (279941) 1000000), (mkRat (94153) 125000)), ((mkRat (13533) 100000), (mkRat (217653) 500000)), ((mkRat (234487) 250000), 1), ((mkRat (234487) 250000), 1), ((mkRat (673603) 1000000), (mkRat (178489) 200000)), ((mkRat (112813) 250000), (mkRat (82231) 125000)), ((mkRat (43609) 100000), (mkRat (82231) 125000)), ((mkRat (383693) 500000), (mkRat (178489) 200000))]
theorem mmpm_node_rppmmpStage1Cut5_checked : fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1CutBox4 mmpm_node_rppmmpStage1CutData5 = some mmpm_node_rppmmpStage1CutBox5 := by
  decide +kernel

def mmpm_node_rppmmpStage1CutData6 : List Cut := (mmpm_node_rppmmpStage1.coordinate.updates.drop 25).take 5
def mmpm_node_rppmmpStage1CutBox6 : Box := [((mkRat (471167) 1000000), (mkRat (2053) 3125)), ((mkRat (471167) 1000000), (mkRat (2053) 3125)), ((mkRat (141561) 1000000), (mkRat (98691) 500000)), ((mkRat (141561) 1000000), (mkRat (98691) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (279941) 1000000), (mkRat (94153) 125000)), ((mkRat (13533) 100000), (mkRat (217653) 500000)), ((mkRat (234487) 250000), 1), ((mkRat (234487) 250000), 1), ((mkRat (10776) 15625), (mkRat (178489) 200000)), ((mkRat (112813) 250000), (mkRat (82231) 125000)), ((mkRat (43609) 100000), (mkRat (82231) 125000)), ((mkRat (383693) 500000), (mkRat (178489) 200000))]
theorem mmpm_node_rppmmpStage1Cut6_checked : fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1CutBox5 mmpm_node_rppmmpStage1CutData6 = some mmpm_node_rppmmpStage1CutBox6 := by
  decide +kernel

def mmpm_node_rppmmpStage1CutData7 : List Cut := (mmpm_node_rppmmpStage1.coordinate.updates.drop 30).take 5
def mmpm_node_rppmmpStage1CutBox7 : Box := [((mkRat (471167) 1000000), (mkRat (652933) 1000000)), ((mkRat (471167) 1000000), (mkRat (2053) 3125)), ((mkRat (141561) 1000000), (mkRat (47889) 250000)), ((mkRat (141561) 1000000), (mkRat (47889) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (279941) 1000000), (mkRat (94153) 125000)), ((mkRat (13533) 100000), (mkRat (217653) 500000)), ((mkRat (190001) 200000), 1), ((mkRat (190001) 200000), 1), ((mkRat (10776) 15625), (mkRat (178489) 200000)), ((mkRat (112813) 250000), (mkRat (82231) 125000)), ((mkRat (43609) 100000), (mkRat (82231) 125000)), ((mkRat (383693) 500000), (mkRat (178489) 200000))]
theorem mmpm_node_rppmmpStage1Cut7_checked : fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1CutBox6 mmpm_node_rppmmpStage1CutData7 = some mmpm_node_rppmmpStage1CutBox7 := by
  decide +kernel

def mmpm_node_rppmmpStage1CutData8 : List Cut := (mmpm_node_rppmmpStage1.coordinate.updates.drop 35).take 5
def mmpm_node_rppmmpStage1CutBox8 : Box := [((mkRat (471167) 1000000), (mkRat (652933) 1000000)), ((mkRat (471167) 1000000), (mkRat (2053) 3125)), ((mkRat (141561) 1000000), (mkRat (47889) 250000)), ((mkRat (141561) 1000000), (mkRat (47889) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (279941) 1000000), (mkRat (751433) 1000000)), ((mkRat (141561) 1000000), (mkRat (217653) 500000)), ((mkRat (190001) 200000), 1), ((mkRat (190001) 200000), 1), ((mkRat (10776) 15625), (mkRat (55729) 62500)), ((mkRat (112813) 250000), (mkRat (163841) 250000)), ((mkRat (43609) 100000), (mkRat (163841) 250000)), ((mkRat (383693) 500000), (mkRat (178489) 200000))]
theorem mmpm_node_rppmmpStage1Cut8_checked : fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1CutBox7 mmpm_node_rppmmpStage1CutData8 = some mmpm_node_rppmmpStage1CutBox8 := by
  decide +kernel

def mmpm_node_rppmmpStage1CutData9 : List Cut := (mmpm_node_rppmmpStage1.coordinate.updates.drop 40).take 5
def mmpm_node_rppmmpStage1CutBox9 : Box := [((mkRat (471167) 1000000), (mkRat (652933) 1000000)), ((mkRat (471167) 1000000), (mkRat (2053) 3125)), ((mkRat (141561) 1000000), (mkRat (47889) 250000)), ((mkRat (141561) 1000000), (mkRat (47889) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (291497) 1000000), (mkRat (751433) 1000000)), ((mkRat (141561) 1000000), (mkRat (425443) 1000000)), ((mkRat (190001) 200000), 1), ((mkRat (190001) 200000), 1), ((mkRat (692541) 1000000), (mkRat (55729) 62500)), ((mkRat (112813) 250000), (mkRat (163841) 250000)), ((mkRat (55563) 125000), (mkRat (163841) 250000)), ((mkRat (383693) 500000), (mkRat (55729) 62500))]
theorem mmpm_node_rppmmpStage1Cut9_checked : fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1CutBox8 mmpm_node_rppmmpStage1CutData9 = some mmpm_node_rppmmpStage1CutBox9 := by
  decide +kernel

def mmpm_node_rppmmpStage1CutData10 : List Cut := (mmpm_node_rppmmpStage1.coordinate.updates.drop 45).take 5
def mmpm_node_rppmmpStage1CutBox10 : Box := [((mkRat (471167) 1000000), (mkRat (652933) 1000000)), ((mkRat (485497) 1000000), (mkRat (652933) 1000000)), ((mkRat (141561) 1000000), (mkRat (47889) 250000)), ((mkRat (141561) 1000000), (mkRat (47889) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (291497) 1000000), (mkRat (751433) 1000000)), ((mkRat (141561) 1000000), (mkRat (425443) 1000000)), ((mkRat (190001) 200000), 1), ((mkRat (190001) 200000), 1), ((mkRat (696961) 1000000), (mkRat (55729) 62500)), ((mkRat (227303) 500000), (mkRat (163841) 250000)), ((mkRat (55563) 125000), (mkRat (163841) 250000)), ((mkRat (194253) 250000), (mkRat (55729) 62500))]
theorem mmpm_node_rppmmpStage1Cut10_checked : fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1CutBox9 mmpm_node_rppmmpStage1CutData10 = some mmpm_node_rppmmpStage1CutBox10 := by
  decide +kernel

def mmpm_node_rppmmpStage1CutData11 : List Cut := (mmpm_node_rppmmpStage1.coordinate.updates.drop 50).take 5
def mmpm_node_rppmmpStage1CutBox11 : Box := [((mkRat (485497) 1000000), (mkRat (652933) 1000000)), ((mkRat (485497) 1000000), (mkRat (652933) 1000000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (291497) 1000000), (mkRat (751433) 1000000)), ((mkRat (141561) 1000000), (mkRat (425443) 1000000)), ((mkRat (190001) 200000), 1), ((mkRat (190001) 200000), 1), ((mkRat (696961) 1000000), (mkRat (55729) 62500)), ((mkRat (227303) 500000), (mkRat (163841) 250000)), ((mkRat (55563) 125000), (mkRat (163841) 250000)), ((mkRat (194253) 250000), (mkRat (55729) 62500))]
theorem mmpm_node_rppmmpStage1Cut11_checked : fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1CutBox10 mmpm_node_rppmmpStage1CutData11 = some mmpm_node_rppmmpStage1CutBox11 := by
  decide +kernel

def mmpm_node_rppmmpStage1CutData12 : List Cut := (mmpm_node_rppmmpStage1.coordinate.updates.drop 55).take 5
def mmpm_node_rppmmpStage1CutBox12 : Box := [((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (485497) 1000000), (mkRat (652933) 1000000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (291497) 1000000), (mkRat (37559) 50000)), ((mkRat (71217) 500000), (mkRat (425443) 1000000)), ((mkRat (951701) 1000000), 1), ((mkRat (951701) 1000000), 1), ((mkRat (696961) 1000000), (mkRat (55729) 62500)), ((mkRat (227303) 500000), (mkRat (163841) 250000)), ((mkRat (55563) 125000), (mkRat (163841) 250000)), ((mkRat (194253) 250000), (mkRat (55729) 62500))]
theorem mmpm_node_rppmmpStage1Cut12_checked : fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1CutBox11 mmpm_node_rppmmpStage1CutData12 = some mmpm_node_rppmmpStage1CutBox12 := by
  decide +kernel

def mmpm_node_rppmmpStage1CutData13 : List Cut := (mmpm_node_rppmmpStage1.coordinate.updates.drop 60).take 5
def mmpm_node_rppmmpStage1CutBox13 : Box := [((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (485497) 1000000), (mkRat (652933) 1000000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (291497) 1000000), (mkRat (37559) 50000)), ((mkRat (71217) 500000), (mkRat (425443) 1000000)), ((mkRat (951701) 1000000), 1), ((mkRat (951701) 1000000), 1), ((mkRat (696961) 1000000), (mkRat (445777) 500000)), ((mkRat (227303) 500000), (mkRat (327507) 500000)), ((mkRat (89137) 200000), (mkRat (327507) 500000)), ((mkRat (194253) 250000), (mkRat (445777) 500000))]
theorem mmpm_node_rppmmpStage1Cut13_checked : fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1CutBox12 mmpm_node_rppmmpStage1CutData13 = some mmpm_node_rppmmpStage1CutBox13 := by
  decide +kernel

def mmpm_node_rppmmpStage1CutData14 : List Cut := (mmpm_node_rppmmpStage1.coordinate.updates.drop 65).take 5
def mmpm_node_rppmmpStage1CutBox14 : Box := [((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146969) 500000), (mkRat (37559) 50000)), ((mkRat (71217) 500000), (mkRat (211831) 500000)), ((mkRat (951701) 1000000), 1), ((mkRat (951701) 1000000), 1), ((mkRat (349403) 500000), (mkRat (445777) 500000)), ((mkRat (227303) 500000), (mkRat (327507) 500000)), ((mkRat (89137) 200000), (mkRat (327507) 500000)), ((mkRat (786277) 1000000), (mkRat (445777) 500000))]
theorem mmpm_node_rppmmpStage1Cut14_checked : fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1CutBox13 mmpm_node_rppmmpStage1CutData14 = some mmpm_node_rppmmpStage1CutBox14 := by
  decide +kernel

def mmpm_node_rppmmpStage1CutData15 : List Cut := (mmpm_node_rppmmpStage1.coordinate.updates.drop 70).take 1
def mmpm_node_rppmmpStage1CutBox15 : Box := [((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146969) 500000), (mkRat (37559) 50000)), ((mkRat (71217) 500000), (mkRat (211831) 500000)), ((mkRat (951701) 1000000), 1), ((mkRat (951701) 1000000), 1), ((mkRat (349403) 500000), (mkRat (445777) 500000)), ((mkRat (455617) 1000000), (mkRat (327507) 500000)), ((mkRat (89137) 200000), (mkRat (327507) 500000)), ((mkRat (786277) 1000000), (mkRat (445777) 500000))]
theorem mmpm_node_rppmmpStage1Cut15_checked : fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1CutBox14 mmpm_node_rppmmpStage1CutData15 = some mmpm_node_rppmmpStage1CutBox15 := by
  decide +kernel

theorem mmpm_node_rppmmpStage1Cuts_checked :
    fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1.coordinate.updates = some mmpm_node_rppmmpStage1.coordinate.final := by
  let chunks := mmpm_node_rppmmpStage1CutData1 ++ (mmpm_node_rppmmpStage1CutData2 ++ (mmpm_node_rppmmpStage1CutData3 ++ (mmpm_node_rppmmpStage1CutData4 ++ (mmpm_node_rppmmpStage1CutData5 ++ (mmpm_node_rppmmpStage1CutData6 ++ (mmpm_node_rppmmpStage1CutData7 ++ (mmpm_node_rppmmpStage1CutData8 ++ (mmpm_node_rppmmpStage1CutData9 ++ (mmpm_node_rppmmpStage1CutData10 ++ (mmpm_node_rppmmpStage1CutData11 ++ (mmpm_node_rppmmpStage1CutData12 ++ (mmpm_node_rppmmpStage1CutData13 ++ (mmpm_node_rppmmpStage1CutData14 ++ (mmpm_node_rppmmpStage1CutData15))))))))))))))
  have hUpdates : chunks = mmpm_node_rppmmpStage1.coordinate.updates := by rfl
  have hFinal : mmpm_node_rppmmpStage1CutBox15 = mmpm_node_rppmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1Input updates = some mmpm_node_rppmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rppmmpStage1Cut1_checked (fastRefineBox_compose mmpm_node_rppmmpStage1Cut2_checked (fastRefineBox_compose mmpm_node_rppmmpStage1Cut3_checked (fastRefineBox_compose mmpm_node_rppmmpStage1Cut4_checked (fastRefineBox_compose mmpm_node_rppmmpStage1Cut5_checked (fastRefineBox_compose mmpm_node_rppmmpStage1Cut6_checked (fastRefineBox_compose mmpm_node_rppmmpStage1Cut7_checked (fastRefineBox_compose mmpm_node_rppmmpStage1Cut8_checked (fastRefineBox_compose mmpm_node_rppmmpStage1Cut9_checked (fastRefineBox_compose mmpm_node_rppmmpStage1Cut10_checked (fastRefineBox_compose mmpm_node_rppmmpStage1Cut11_checked (fastRefineBox_compose mmpm_node_rppmmpStage1Cut12_checked (fastRefineBox_compose mmpm_node_rppmmpStage1Cut13_checked (fastRefineBox_compose mmpm_node_rppmmpStage1Cut14_checked (mmpm_node_rppmmpStage1Cut15_checked))))))))))))))))

theorem mmpm_node_rppmmpStage1Coordinate_checked :
    mmpm_node_rppmmpStage1.coordinate.check .mmpm mmpm_node_rppmmpStage1Input mmpm_node_rppmmpStage1Facts4 mmpm_node_rppmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rppmmpStage1Factors_checked mmpm_node_rppmmpStage1Cuts_checked

theorem mmpm_node_rppmmpStage1_checked : mmpm_node_rppmmpStage1.check .mmpm mmpm_node_rppmmpStage1Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rppmmpStage1Signs_checked mmpm_node_rppmmpStage1Area_checked (mmpm_node_rppmmpStage1Records_eq ▸ mmpm_node_rppmmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
