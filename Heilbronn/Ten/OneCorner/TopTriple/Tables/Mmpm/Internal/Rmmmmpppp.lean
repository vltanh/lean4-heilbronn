module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmmmpppp in the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmmmppppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-21637402417) 200000000000)),
    .box (0, 3, 8) true ((mkRat (-16159692657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2636931043) 6250000000)),
    .box (0, 4, 6) false ((mkRat (7712386031) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-2836556043) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-16797792657) 100000000000)),
    .box (1, 2, 8) true ((mkRat (-27374462469) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-31316663769) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (1273512347) 15625000000)),
    .box (1, 7, 8) false ((mkRat (-1601950839) 500000000000)),
    .box (2, 4, 8) false ((mkRat (3372635439) 62500000000)),
    .box (2, 6, 7) false ((mkRat (30474751349) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (5828427031) 500000000000)),
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(1, 3, 8), [6], 9, ((1, 8, 9), true)⟩ true ((mkRat (139071420861) 250000000000)),
    .plucker ⟨1, 0, 6, 8, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 2, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.floor (0, 3, 7) true, ((mkRat (40383) 62500))),
    (.floor (0, 3, 9) true, ((mkRat (2636931043) 6250000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 8) false, ((mkRat (2836556043) 6250000000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (410954316123) 500000000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (19754095677) 31250000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (156885960929) 250000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (53672735029) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (429705518171) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (157695943359) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 3, 8) true .box, ((mkRat (139071420861) 250000000000))),
    (.cap (1, 3, 9) true .box, ((mkRat (10933167989) 15625000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (272145920151) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (35264514971) 62500000000)))], #[⟨.relation (.fan (1, 3, 8) 6), [48, 15, 20], ⟨areaIndex (3, 6, 8), false, ((mkRat (185143) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [51, 26, 30], ⟨areaIndex (3, 4, 8), false, ((mkRat (217707) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [51, 27, 31], ⟨areaIndex (3, 4, 9), false, ((mkRat (217707) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [4, 11, 6, 7, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (100999) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [15, 2, 20, 0, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (57469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [16, 20, 15, 22, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (13157) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [26, 0, 17, 5, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (2429) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [24, 28, 25, 26, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (129717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [60, 10, 32, 4, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (36179) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [28, 10, 32, 6, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (149707) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [15, 9, 20, 4, 53, 36, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (95463) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 62, 20, 6, 17, 11, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (125143) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [33, 0, 62, 15, 11, 17, 49], ⟨areaIndex (0, 6, 8), true, ((mkRat (55637) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [0, 30, 14, 12, 1, 26, 40], ⟨areaIndex (1, 7, 8), true, ((mkRat (30023) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 34, 8, 28, 5, 32, 51], ⟨areaIndex (0, 8, 9), true, ((mkRat (65893) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 57, 65], ⟨areaIndex (0, 1, 8), true, ((mkRat (79803) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [24, 4, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [24, 4, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [29, 63, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (281463) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [64, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (311143) 1000000))⟩⟩,
    ⟨.relation (.quad (1, 3, 7, 4) [6, 8, 9] false), [47], ⟨areaIndex (1, 4, 7), true, ((mkRat (15427) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [38, 20, 65, 57, 71, 19, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (28581) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [39, 21, 11, 57, 59, 72, 28], ⟨areaIndex (3, 6, 8), true, ((mkRat (73573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [40, 23, 63, 56, 67, 28, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (27257) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, false⟩, [46, 74, 11, 63, 69, 13], ⟨areaIndex (0, 6, 7), true, ((mkRat (121821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [46, 74, 11, 63, 70, 24, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (52759) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [47, 78, 58, 15, 0, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (267523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [47, 26, 66, 72, 35, 37], ⟨areaIndex (0, 1, 8), false, ((mkRat (164381) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [47, 26, 66, 72, 0, 70], ⟨areaIndex (0, 3, 8), true, ((mkRat (59067) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [47, 26, 66, 72, 50, 51], ⟨areaIndex (4, 7, 8), false, ((mkRat (2503) 5000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [48, 75, 20, 15, 0, 68], ⟨areaIndex (0, 1, 6), true, ((mkRat (121661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 7, true⟩, [48, 75, 20, 15, 16, 66], ⟨areaIndex (1, 6, 7), true, ((mkRat (141119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [48, 75, 20, 15, 73, 24, 30], ⟨areaIndex (4, 6, 7), true, ((mkRat (15301) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 6, true⟩, [52, 34, 28, 26, 79, 77, 11], ⟨areaIndex (0, 6, 8), true, ((mkRat (31629) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [52, 34, 28, 26, 24, 61], ⟨areaIndex (3, 4, 8), true, ((mkRat (138241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [82, 34, 32, 31, 4, 70, 81], ⟨areaIndex (0, 3, 9), true, ((mkRat (248759) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [82, 34, 32, 31, 18, 84, 20], ⟨areaIndex (1, 6, 9), true, ((mkRat (101939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [82, 34, 32, 31, 24, 87], ⟨areaIndex (3, 4, 9), true, ((mkRat (154611) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 8, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 7, 8) false .box), ((mkRat (312848683877) 500000000000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 4, 8) false .box), ((mkRat (540020955683) 1000000000000))⟩⟩) ⟨areaIndex (4, 7, 8), areaIndex (1, 4, 7), areaIndex (1, 7, 8), (mkRat (20164) 15625)⟩, [30, 50], ⟨areaIndex (1, 7, 8), true, ((mkRat (80663) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 9, 8, 3), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 9) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (37926928039) 40000000000))⟩, ⟨.seed (.cap (0, 4, 8) false .box), ((mkRat (429705518171) 500000000000))⟩, ⟨.seed (.floor (0, 3, 8) true), ((mkRat (16159692657) 100000000000))⟩, ⟨.seed (.cap (3, 4, 8) false .box), ((mkRat (54427248183) 125000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 8), areaIndex (0, 4, 8), (mkRat (1379258164633) 1000000000000)⟩, [4, 42], ⟨areaIndex (0, 4, 8), true, ((mkRat (516767) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [20, 83, 86], ⟨areaIndex (0, 1, 8), true, ((mkRat (341177) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [75, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (166573) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [15, 93, 20, 0, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (125333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [16, 20, 15, 91, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (142993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [26, 0, 94, 70, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (31323) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [90, 97, 28, 4, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (39769) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [15, 92, 20, 4, 53, 36, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (52991) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 67, 20, 88, 94, 11, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (32197) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [76, 0, 67, 15, 11, 94, 49], ⟨areaIndex (0, 6, 8), true, ((mkRat (71481) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 34, 69, 28, 70, 32, 51], ⟨areaIndex (0, 8, 9), true, ((mkRat (55513) 200000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [14, 34, 73, 28, 16, 32, 51], ⟨areaIndex (1, 8, 9), true, ((mkRat (7893) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 95, 101], ⟨areaIndex (0, 1, 8), true, ((mkRat (72259) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [74, 99, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (156653) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [100, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (69397) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [80, 20, 101, 95, 105, 19, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (14741) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [39, 89, 11, 95, 97, 106, 28], ⟨areaIndex (3, 6, 8), true, ((mkRat (165881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [40, 23, 99, 79, 102, 28, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (55171) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [47, 26, 91, 106, 0, 70], ⟨areaIndex (0, 3, 8), true, ((mkRat (162243) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [47, 26, 91, 106, 50, 51], ⟨areaIndex (4, 7, 8), false, ((mkRat (234197) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [48, 108, 20, 15, 0, 104], ⟨areaIndex (0, 1, 6), true, ((mkRat (16087) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [111, 34, 32, 31, 4, 70, 110], ⟨areaIndex (0, 3, 9), true, ((mkRat (105799) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [111, 34, 32, 31, 24, 98], ⟨areaIndex (3, 4, 9), true, ((mkRat (84689) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [20, 112, 101], ⟨areaIndex (0, 1, 8), true, ((mkRat (182329) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [107, 99, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (31691) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [108, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (351881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [15, 115, 20, 0, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (64629) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [26, 0, 117, 70, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (82117) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [114, 119, 28, 4, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (167467) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 102, 20, 113, 117, 11, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (170431) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [109, 0, 102, 15, 11, 117, 49], ⟨areaIndex (0, 6, 8), true, ((mkRat (148079) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 118, 122], ⟨areaIndex (0, 1, 8), true, ((mkRat (370337) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [121, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (356431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [80, 20, 122, 118, 116, 19, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (23667) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [47, 26, 91, 124, 0, 70], ⟨areaIndex (0, 3, 8), true, ((mkRat (41521) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [47, 26, 91, 124, 50, 51], ⟨areaIndex (4, 7, 8), false, ((mkRat (229953) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [48, 121, 20, 15, 0, 123], ⟨areaIndex (0, 1, 6), true, ((mkRat (4069) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [127, 34, 32, 31, 4, 70, 126], ⟨areaIndex (0, 3, 9), true, ((mkRat (8396) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [127, 34, 32, 31, 24, 120], ⟨areaIndex (3, 4, 9), true, ((mkRat (174201) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [20, 128, 122], ⟨areaIndex (0, 1, 8), true, ((mkRat (371287) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [125, 99, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (317317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [15, 131, 20, 0, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (130367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [130, 126, 28, 4, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (170063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [24, 32, 134, 31, 127], ⟨areaIndex (3, 4, 9), true, ((mkRat (87363) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 102, 20, 129, 124, 11, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (172329) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [109, 0, 102, 15, 11, 124, 49], ⟨areaIndex (0, 6, 8), true, ((mkRat (37171) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 133, 137], ⟨areaIndex (0, 1, 8), true, ((mkRat (372051) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [136, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (358329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [80, 20, 137, 133, 132, 19, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (118381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [47, 26, 91, 139, 0, 70], ⟨areaIndex (0, 3, 8), true, ((mkRat (20857) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [47, 26, 91, 139, 50, 51], ⟨areaIndex (4, 7, 8), false, ((mkRat (458201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [48, 136, 20, 15, 0, 138], ⟨areaIndex (0, 1, 6), true, ((mkRat (65247) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [51, 31, 27, 135, 40, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (858759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [142, 34, 32, 31, 4, 70, 141], ⟨areaIndex (0, 3, 9), true, ((mkRat (21561) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [142, 34, 32, 31, 24, 134], ⟨areaIndex (3, 4, 9), true, ((mkRat (10961) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [20, 143, 137], ⟨areaIndex (0, 1, 8), true, ((mkRat (186089) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [140, 99, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (317363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [15, 147, 20, 0, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (26103) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [146, 141, 28, 4, 144], ⟨areaIndex (3, 4, 8), true, ((mkRat (170833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [24, 32, 150, 31, 142], ⟨areaIndex (3, 4, 9), true, ((mkRat (175533) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 102, 20, 145, 139, 11, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (34571) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [109, 0, 102, 15, 11, 139, 49], ⟨areaIndex (0, 6, 8), true, ((mkRat (18617) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 149, 153], ⟨areaIndex (0, 1, 8), true, ((mkRat (372451) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [152, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (71771) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [80, 20, 153, 149, 148, 19, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (118387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [47, 26, 91, 155, 0, 70], ⟨areaIndex (0, 3, 8), true, ((mkRat (16707) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [47, 26, 91, 155, 50, 51], ⟨areaIndex (4, 7, 8), false, ((mkRat (7152) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [48, 152, 20, 15, 0, 154], ⟨areaIndex (0, 1, 6), true, ((mkRat (130561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [51, 31, 27, 151, 40, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (858681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [158, 34, 32, 31, 4, 70, 157], ⟨areaIndex (0, 3, 9), true, ((mkRat (539491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [158, 34, 32, 31, 24, 150], ⟨areaIndex (3, 4, 9), true, ((mkRat (87857) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [20, 159, 153], ⟨areaIndex (0, 1, 8), true, ((mkRat (372497) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [156, 99, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (317369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [15, 163, 20, 0, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (130569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [162, 157, 28, 4, 160], ⟨areaIndex (3, 4, 8), true, ((mkRat (42767) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [24, 32, 166, 31, 158], ⟨areaIndex (3, 4, 9), true, ((mkRat (87881) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 102, 20, 161, 155, 11, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (173001) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [109, 0, 102, 15, 11, 155, 49], ⟨areaIndex (0, 6, 8), true, ((mkRat (74503) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 165, 169], ⟨areaIndex (0, 1, 8), true, ((mkRat (14903) 40000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [168, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (359001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [47, 26, 91, 171, 0, 70], ⟨areaIndex (0, 3, 8), true, ((mkRat (167129) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [47, 26, 91, 171, 50, 51], ⟨areaIndex (4, 7, 8), false, ((mkRat (457597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [48, 168, 20, 15, 0, 170], ⟨areaIndex (0, 1, 6), true, ((mkRat (65291) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [51, 31, 27, 167, 40, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (858659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [173, 34, 32, 31, 4, 70, 172], ⟨areaIndex (0, 3, 9), true, ((mkRat (26981) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [173, 34, 32, 31, 24, 166], ⟨areaIndex (3, 4, 9), true, ((mkRat (43953) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [20, 174, 169], ⟨areaIndex (0, 1, 8), true, ((mkRat (93147) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [15, 178, 20, 0, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (16323) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [177, 172, 28, 4, 175], ⟨areaIndex (3, 4, 8), true, ((mkRat (34227) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [24, 32, 180, 31, 173], ⟨areaIndex (3, 4, 9), true, ((mkRat (87913) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 102, 20, 176, 171, 11, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (86521) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [109, 0, 102, 15, 11, 171, 49], ⟨areaIndex (0, 6, 8), true, ((mkRat (5961) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 179, 183], ⟨areaIndex (0, 1, 8), true, ((mkRat (372609) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [182, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (179521) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [47, 26, 91, 185, 0, 70], ⟨areaIndex (0, 3, 8), true, ((mkRat (83573) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [47, 26, 91, 185, 50, 51], ⟨areaIndex (4, 7, 8), false, ((mkRat (11439) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [48, 182, 20, 15, 0, 184], ⟨areaIndex (0, 1, 6), true, ((mkRat (32647) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [51, 31, 27, 181, 40, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (858653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [51, 31, 27, 181, 40, 44], ⟨areaIndex (0, 4, 9), false, ((mkRat (315329) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [187, 34, 32, 31, 4, 70, 186], ⟨areaIndex (0, 3, 9), true, ((mkRat (539657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [187, 34, 32, 31, 18, 96, 20], ⟨areaIndex (1, 6, 9), true, ((mkRat (103161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [187, 34, 32, 31, 24, 180], ⟨areaIndex (3, 4, 9), true, ((mkRat (1099) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [69, 11, 99, 13, 190], ⟨areaIndex (0, 6, 7), true, ((mkRat (123397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [193, 186, 28, 4, 189], ⟨areaIndex (3, 4, 8), true, ((mkRat (85577) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [24, 32, 195, 31, 187], ⟨areaIndex (3, 4, 9), true, ((mkRat (43961) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 102, 20, 191, 185, 11, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (173053) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [109, 0, 102, 15, 11, 185, 49], ⟨areaIndex (0, 6, 8), true, ((mkRat (149031) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 188, 198], ⟨areaIndex (0, 1, 8), true, ((mkRat (372619) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [197, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (359053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [190, 156, 11, 99, 70, 24, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (425011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [47, 26, 91, 200, 0, 70], ⟨areaIndex (0, 3, 8), true, ((mkRat (334301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, false⟩, [47, 26, 91, 200, 1, 40, 44], ⟨areaIndex (0, 4, 8), false, ((mkRat (423173) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [47, 26, 91, 200, 50, 51], ⟨areaIndex (4, 7, 8), false, ((mkRat (9151) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [48, 197, 20, 15, 0, 199], ⟨areaIndex (0, 1, 6), true, ((mkRat (130589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [51, 31, 27, 196, 40, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (858651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [204, 34, 32, 31, 4, 70, 202], ⟨areaIndex (0, 3, 9), true, ((mkRat (539667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [204, 34, 32, 31, 24, 195], ⟨areaIndex (3, 4, 9), true, ((mkRat (21981) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [208, 202, 28, 4, 206], ⟨areaIndex (3, 4, 8), true, ((mkRat (171159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [24, 32, 209, 31, 204], ⟨areaIndex (3, 4, 9), true, ((mkRat (175849) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 102, 20, 207, 200, 11, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (2704) 15625))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [109, 0, 102, 15, 11, 200, 49], ⟨areaIndex (0, 6, 8), true, ((mkRat (18629) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 205, 212], ⟨areaIndex (0, 1, 8), true, ((mkRat (372621) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [211, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (22441) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [47, 26, 91, 214, 0, 70], ⟨areaIndex (0, 3, 8), true, ((mkRat (334303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [47, 26, 91, 214, 50, 51], ⟨areaIndex (4, 7, 8), false, ((mkRat (457547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [48, 211, 20, 15, 0, 213], ⟨areaIndex (0, 1, 6), true, ((mkRat (13059) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [51, 31, 27, 210, 40, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (17173) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [216, 34, 32, 31, 4, 70, 215], ⟨areaIndex (0, 3, 9), true, ((mkRat (539669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [216, 34, 32, 31, 24, 209], ⟨areaIndex (3, 4, 9), true, ((mkRat (3517) 20000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [192, 217, 11], ⟨areaIndex (0, 1, 9), true, ((mkRat (326751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [220, 215, 28, 4, 218], ⟨areaIndex (3, 4, 8), true, ((mkRat (4279) 25000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 102, 20, 219, 214, 11, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (173057) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [109, 0, 102, 15, 11, 214, 49], ⟨areaIndex (0, 6, 8), true, ((mkRat (149033) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 217, 224], ⟨areaIndex (0, 1, 8), true, ((mkRat (372623) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [223, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (359057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [47, 26, 91, 226, 0, 70], ⟨areaIndex (0, 3, 8), true, ((mkRat (10447) 31250))⟩⟩]⟩,
   ⟨[⟨.endpoint 14 (1, 3, 4) true, [((mkRat (721) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 73 (1, 4, 7) false, [((mkRat (-15427) 125000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 201 (3, 6, 7) false, [((mkRat (-425011) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 85 (4, 6, 7) true, [((mkRat (-15301) 62500), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 217 (0, 1, 6) false, [((mkRat (-13059) 100000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 222 (3, 4, 8) false, [((mkRat (-29279) 25000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 225 (0, 1, 8) false, [((mkRat (-372623) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 220 (3, 4, 9) false, [((mkRat (-23517) 20000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 221 (0, 1, 9) false, [((mkRat (-326751) 1000000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 194 (0, 6, 7) false, [((mkRat (-123397) 1000000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 11 (0, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 15 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 227 (0, 3, 8) true, [((mkRat (-10447) 31250), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 226 (1, 3, 8) true, [((mkRat (-359057) 1000000), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 103 (1, 8, 9) true, [((mkRat (-7893) 62500), []), (-1, [0, 10]), (1, [0, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (1, 3, 7, 4) [6, 8, 9] false), [((mkRat (-93) 91), []), (-1, [0]), (1, [0, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.relation (.contact 0), [(1, [0]), (-1, [1])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (5781) 10000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 227, (mkRat (10447) 31250)⟩, ⟨.record 28, (mkRat (93) 1000)⟩, ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 4, (mkRat (37926928039) 40000000000)⟩, ⟨.record 218, (mkRat (17173) 20000)⟩, ⟨.record 164, (mkRat (317369) 1000000)⟩, ⟨.record 55, (mkRat (217707) 500000)⟩⟩, true, ⟨.record 40, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-60025184439) 40000000000), []), ((mkRat (60025184439) 40000000000), [2, 3]), ((mkRat (-60025184439) 40000000000), [2, 12]), ((mkRat (-247427583039) 250000000000), [3, 13]), ((mkRat (247427583039) 250000000000), [12]), ((mkRat (60025184439) 40000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (5633) 10000)), ⟨.record 28, (mkRat (93) 1000)⟩, ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 164, (mkRat (317369) 1000000)⟩, ⟨.record 227, (mkRat (10447) 31250)⟩, ⟨.record 54, (mkRat (217707) 500000)⟩, ⟨.record 4, (mkRat (37926928039) 40000000000)⟩, ⟨.record 203, (mkRat (423173) 500000)⟩⟩, true, ⟨.record 42, (mkRat (156885960929) 250000000000)⟩⟩, [((mkRat (-850446967259) 1000000000000), []), ((mkRat (850446967259) 1000000000000), [2, 3]), ((mkRat (-59119632439) 40000000000), [3, 11]), ((mkRat (59119632439) 40000000000), [10])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (5633) 10000)), ⟨.record 28, (mkRat (93) 1000)⟩, ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 164, (mkRat (317369) 1000000)⟩, ⟨.record 227, (mkRat (10447) 31250)⟩, ⟨.record 54, (mkRat (217707) 500000)⟩, ⟨.record 4, (mkRat (37926928039) 40000000000)⟩, ⟨.record 203, (mkRat (423173) 500000)⟩⟩, false, ⟨.record 40, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-59119632439) 40000000000), []), ((mkRat (59119632439) 40000000000), [2, 3]), ((mkRat (-247427583039) 250000000000), [2, 10]), ((mkRat (-59119632439) 40000000000), [3, 11]), ((mkRat (59119632439) 40000000000), [10]), ((mkRat (247427583039) 250000000000), [11])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 24 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 26 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 30 (4, 7, 8) false, [((mkRat (-279) 1000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 27 (3, 7, 9) true, [((mkRat (-279) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 31 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 32 (4, 8, 9) true, [((mkRat (-93) 1000), []), (1, [3, 11]), (-1, [3, 13]), (-1, [10]), (1, [10, 13]), (-1, [11, 12]), (1, [12])]⟩,
    ⟨.endpoint 20 (1, 6, 8) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 10]), (1, [6, 11]), (-1, [7, 10])]⟩],
    [⟨0, 0, false, ((mkRat (903621) 1000000))⟩,
    ⟨1, 0, false, ((mkRat (87741) 100000))⟩,
    ⟨2, 6, false, ((mkRat (52701) 100000))⟩,
    ⟨3, 7, false, ((mkRat (727547) 1000000))⟩,
    ⟨4, 6, true, ((mkRat (29767) 200000))⟩,
    ⟨5, 11, true, ((mkRat (197707) 500000))⟩,
    ⟨6, 0, true, ((mkRat (415639) 1000000))⟩,
    ⟨7, 12, true, ((mkRat (400633) 1000000))⟩,
    ⟨7, 13, true, ((mkRat (121527) 200000))⟩,
    ⟨8, 0, true, ((mkRat (118473) 250000))⟩,
    ⟨9, 7, true, ((mkRat (126723) 500000))⟩,
    ⟨10, 7, true, ((mkRat (133021) 500000))⟩,
    ⟨11, 7, true, ((mkRat (74121) 200000))⟩,
    ⟨12, 11, true, ((mkRat (49533) 125000))⟩,
    ⟨13, 11, true, ((mkRat (499041) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (625997) 1000000))⟩,
    ⟨15, 1, false, ((mkRat (87741) 100000))⟩,
    ⟨16, 0, false, ((mkRat (215663) 250000))⟩,
    ⟨17, 1, false, ((mkRat (215663) 250000))⟩,
    ⟨18, 13, true, ((mkRat (324137) 500000))⟩,
    ⟨19, 10, true, ((mkRat (612741) 1000000))⟩,
    ⟨20, 10, true, ((mkRat (641513) 1000000))⟩,
    ⟨21, 2, true, ((mkRat (107807) 1000000))⟩,
    ⟨22, 3, true, ((mkRat (107807) 1000000))⟩,
    ⟨23, 2, false, ((mkRat (111071) 500000))⟩,
    ⟨23, 3, false, ((mkRat (111071) 500000))⟩,
    ⟨23, 8, true, ((mkRat (177133) 200000))⟩,
    ⟨23, 9, true, ((mkRat (177133) 200000))⟩,
    ⟨2, 6, false, ((mkRat (261817) 500000))⟩,
    ⟨3, 7, false, ((mkRat (362801) 500000))⟩,
    ⟨4, 6, true, ((mkRat (75691) 500000))⟩,
    ⟨24, 10, false, ((mkRat (895763) 1000000))⟩,
    ⟨25, 11, false, ((mkRat (85911) 125000))⟩,
    ⟨26, 12, false, ((mkRat (85911) 125000))⟩,
    ⟨27, 13, false, ((mkRat (895763) 1000000))⟩,
    ⟨7, 12, true, ((mkRat (204571) 500000))⟩,
    ⟨8, 0, true, ((mkRat (23771) 50000))⟩,
    ⟨11, 7, true, ((mkRat (15037) 40000))⟩,
    ⟨13, 11, true, ((mkRat (252591) 500000))⟩,
    ⟨16, 0, false, ((mkRat (854533) 1000000))⟩,
    ⟨17, 1, false, ((mkRat (854533) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (327907) 500000))⟩,
    ⟨20, 10, true, ((mkRat (649101) 1000000))⟩,
    ⟨21, 1, true, ((mkRat (418651) 1000000))⟩,
    ⟨21, 2, true, ((mkRat (108831) 1000000))⟩,
    ⟨22, 3, true, ((mkRat (108831) 1000000))⟩,
    ⟨23, 2, false, ((mkRat (3457) 15625))⟩,
    ⟨23, 3, false, ((mkRat (3457) 15625))⟩,
    ⟨23, 8, true, ((mkRat (887583) 1000000))⟩,
    ⟨23, 9, true, ((mkRat (887583) 1000000))⟩,
    ⟨2, 6, false, ((mkRat (261543) 500000))⟩,
    ⟨3, 7, false, ((mkRat (725287) 1000000))⟩,
    ⟨4, 6, true, ((mkRat (7641) 50000))⟩,
    ⟨24, 10, false, ((mkRat (895643) 1000000))⟩,
    ⟨25, 11, false, ((mkRat (686929) 1000000))⟩,
    ⟨26, 12, false, ((mkRat (686929) 1000000))⟩,
    ⟨27, 13, false, ((mkRat (895643) 1000000))⟩,
    ⟨7, 12, true, ((mkRat (410513) 1000000))⟩,
    ⟨8, 0, true, ((mkRat (475669) 1000000))⟩,
    ⟨28, 12, true, ((mkRat (410721) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (376781) 1000000))⟩,
    ⟨29, 7, false, ((mkRat (7221) 10000))⟩,
    ⟨13, 11, true, ((mkRat (50617) 100000))⟩,
    ⟨16, 0, false, ((mkRat (853217) 1000000))⟩,
    ⟨17, 1, false, ((mkRat (853217) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (10266) 15625))⟩,
    ⟨20, 10, true, ((mkRat (325159) 500000))⟩],
    [((mkRat (475669) 1000000), (mkRat (853217) 1000000)), ((mkRat (418651) 1000000), (mkRat (853217) 1000000)), ((mkRat (108831) 1000000), (mkRat (3457) 15625)), ((mkRat (108831) 1000000), (mkRat (3457) 15625)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (7641) 50000), (mkRat (261543) 500000)), ((mkRat (376781) 1000000), (mkRat (7221) 10000)), ((mkRat (887583) 1000000), 1), ((mkRat (887583) 1000000), 1), ((mkRat (325159) 500000), (mkRat (895643) 1000000)), ((mkRat (50617) 100000), (mkRat (686929) 1000000)), ((mkRat (410721) 1000000), (mkRat (686929) 1000000)), ((mkRat (10266) 15625), (mkRat (895643) 1000000))]⟩⟩

def mmpm_node_rmmmmppppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-4078894823) 15625000000)),
    .box (0, 3, 8) true ((mkRat (-4812668399) 15625000000)),
    .box (0, 3, 9) true ((mkRat (-7891286447) 15625000000)),
    .box (0, 4, 6) false ((mkRat (135609) 19531250)),
    .box (0, 4, 8) false ((mkRat (-7786505197) 15625000000)),
    .box (0, 4, 9) false ((mkRat (-1660638887) 7812500000)),
    .box (0, 8, 9) true ((mkRat (44596917409) 1000000000000)),
    .box (1, 2, 8) true ((mkRat (-258755972807) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-357497923) 1953125000)),
    .box (1, 3, 8) true ((mkRat (-31966908071) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-63369939649) 1000000000000)),
    .box (1, 7, 8) false ((mkRat (-14153772163) 250000000000)),
    .box (2, 4, 8) false ((mkRat (-11698474873) 100000000000)),
    .box (2, 4, 9) false ((mkRat (213103123) 7812500000)),
    .box (2, 6, 7) false ((mkRat (-18062416973) 250000000000)),
    .box (2, 6, 8) false ((mkRat (-3887073453) 250000000000)),
    .box (2, 7, 9) true ((mkRat (-311106081) 7812500000)),
    .box (3, 6, 8) false ((mkRat (9813909589) 250000000000)),
    .box (4, 6, 8) true ((mkRat (1081846187) 20000000000)),
    .box (4, 6, 9) true ((mkRat (1454607297) 25000000000)),
    .box (6, 7, 8) false ((mkRat (10365445401) 125000000000)),
    .box (6, 8, 9) true ((mkRat (24253746891) 500000000000)),
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .capacity ⟨(1, 3, 8), [6], 9, ((1, 8, 9), true)⟩ true ((mkRat (269907943417) 500000000000)),
    .plucker ⟨1, 0, 6, 8, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (475669) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (154668056371) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (232189776) 244140625))),
    (.floor (0, 3, 6) true, ((mkRat (4078894823) 15625000000))),
    (.floor (0, 3, 7) true, ((mkRat (133267) 200000))),
    (.floor (0, 3, 8) true, ((mkRat (4812668399) 15625000000))),
    (.floor (0, 3, 9) true, ((mkRat (7891286447) 15625000000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 8) false, ((mkRat (7786505197) 15625000000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (2949571169) 15625000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (764177833531) 1000000000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (586099500593) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (988155813439) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (903403454527) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (308077120871) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (850943822849) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (903403454527) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (9616006579) 15625000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (891169) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (269907943417) 500000000000))),
    (.cap (1, 3, 9) true .box, ((mkRat (335982830251) 500000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (239750993733) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (794182186561) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (525147177151) 1000000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (44008598727) 100000000000)))], #[⟨.relation (.fan (1, 3, 8) 6), [45, 15, 20], ⟨areaIndex (3, 6, 8), false, ((mkRat (44227) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [48, 26, 30], ⟨areaIndex (3, 4, 8), false, ((mkRat (422183) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [48, 27, 31], ⟨areaIndex (3, 4, 9), false, ((mkRat (422183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [15, 2, 20, 0, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (135241) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [16, 20, 15, 22, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (27117) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [24, 28, 25, 26, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (34843) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [24, 32, 56, 31, 50], ⟨areaIndex (3, 4, 9), true, ((mkRat (17611) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [28, 10, 32, 7, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (1421) 8000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [15, 10, 20, 4, 51, 35, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (31493) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 58, 20, 8, 17, 11, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (152593) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [33, 0, 58, 15, 11, 17, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (129029) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [0, 30, 14, 12, 1, 26, 38], ⟨areaIndex (1, 7, 8), true, ((mkRat (169313) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 34, 9, 28, 6, 32, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (135333) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 54, 61], ⟨areaIndex (0, 1, 8), true, ((mkRat (35727) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [24, 4, 39], ⟨areaIndex (0, 4, 7), true, ((mkRat (148329) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [24, 4, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (148329) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [29, 59, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (77993) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [60, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (338593) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [48, 57, 31], ⟨areaIndex (3, 7, 9), false, ((mkRat (525073) 1000000))⟩⟩,
    ⟨.relation (.quad (1, 3, 7, 4) [6, 8, 9] false), [44], ⟨areaIndex (1, 4, 7), true, ((mkRat (130809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [36, 20, 61, 54, 67, 19, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (3739) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [37, 21, 11, 54, 7, 68, 28], ⟨areaIndex (3, 6, 8), true, ((mkRat (83043) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [38, 23, 59, 5, 63, 28, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (2743) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, false⟩, [43, 71, 11, 59, 65, 13], ⟨areaIndex (0, 6, 7), true, ((mkRat (13111) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [43, 71, 11, 59, 66, 24, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (215829) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [44, 75, 55, 15, 0, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (307797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [44, 26, 62, 68, 0, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (165711) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [45, 72, 20, 15, 0, 64], ⟨areaIndex (0, 1, 6), true, ((mkRat (143499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [45, 72, 20, 15, 70, 24, 30], ⟨areaIndex (4, 6, 7), true, ((mkRat (126683) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 6, true⟩, [69, 34, 28, 26, 76, 74, 11], ⟨areaIndex (0, 6, 8), true, ((mkRat (68897) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [69, 34, 28, 26, 24, 57], ⟨areaIndex (3, 4, 8), true, ((mkRat (2408) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [50, 34, 32, 31, 4, 66, 77], ⟨areaIndex (0, 3, 9), true, ((mkRat (137263) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [50, 34, 32, 31, 24, 81], ⟨areaIndex (3, 4, 9), true, ((mkRat (7169) 40000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 8, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (139) 250), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 1, 8) false), ((mkRat (154668056371) 500000000000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 7, 8) false .box), ((mkRat (478512166469) 1000000000000))⟩, ⟨.seed (.floor (1, 4, 7) false), ((mkRat (19561330061) 200000000000))⟩, ⟨.seed (.cap (1, 4, 8) false .box), ((mkRat (233146967751) 500000000000))⟩⟩) ⟨areaIndex (4, 7, 8), areaIndex (1, 4, 7), areaIndex (1, 7, 8), (mkRat (84681) 62500)⟩, [30, 47], ⟨areaIndex (1, 7, 8), true, ((mkRat (180261) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 9, 8, 3), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 9) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (232189776) 244140625))⟩, ⟨.seed (.cap (0, 4, 8) false .box), ((mkRat (84055601273) 100000000000))⟩, ⟨.seed (.floor (0, 3, 8) true), ((mkRat (4812668399) 15625000000))⟩, ⟨.seed (.cap (3, 4, 8) false .box), ((mkRat (422183293229) 1000000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 8), areaIndex (0, 4, 8), (mkRat (700494654883) 500000000000)⟩, [4, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (266389) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [20, 78, 80], ⟨areaIndex (0, 1, 8), true, ((mkRat (374293) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [72, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (176043) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [15, 86, 20, 0, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (2288) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [16, 20, 15, 84, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (75309) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [26, 0, 87, 66, 44], ⟨areaIndex (0, 3, 8), true, ((mkRat (342651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [83, 90, 28, 4, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (176109) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [15, 85, 20, 4, 51, 35, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (65953) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 63, 20, 82, 87, 11, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (185937) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [73, 0, 63, 15, 11, 87, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (163857) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 34, 65, 28, 66, 32, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (57013) 200000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [14, 34, 70, 28, 16, 32, 48], ⟨areaIndex (1, 8, 9), true, ((mkRat (129257) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 88, 94], ⟨areaIndex (0, 1, 8), true, ((mkRat (403289) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [71, 92, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (172277) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [93, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (371937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [36, 20, 94, 88, 98, 19, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (123613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [38, 23, 92, 76, 95, 28, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (27769) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [44, 26, 84, 99, 0, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (359171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [44, 26, 84, 99, 47, 48], ⟨areaIndex (4, 7, 8), false, ((mkRat (85977) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [45, 93, 20, 15, 0, 97], ⟨areaIndex (0, 1, 6), true, ((mkRat (151427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [103, 34, 32, 31, 4, 66, 102], ⟨areaIndex (0, 3, 9), true, ((mkRat (569959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [103, 34, 32, 31, 24, 91], ⟨areaIndex (3, 4, 9), true, ((mkRat (47059) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [20, 104, 94], ⟨areaIndex (0, 1, 8), true, ((mkRat (102071) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [100, 92, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (348519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [15, 107, 20, 0, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (4759) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [106, 102, 28, 4, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (5731) 31250))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 95, 20, 105, 99, 11, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (194689) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [101, 0, 95, 15, 11, 99, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (169557) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 109, 112], ⟨areaIndex (0, 1, 8), true, ((mkRat (82969) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [111, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (380689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [36, 20, 112, 109, 108, 19, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (1939) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [44, 26, 84, 114, 0, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (183227) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [44, 26, 84, 114, 47, 48], ⟨areaIndex (4, 7, 8), false, ((mkRat (84417) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [45, 111, 20, 15, 0, 113], ⟨areaIndex (0, 1, 6), true, ((mkRat (76709) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [117, 34, 32, 31, 4, 66, 116], ⟨areaIndex (0, 3, 9), true, ((mkRat (72241) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [117, 34, 32, 31, 24, 110], ⟨areaIndex (3, 4, 9), true, ((mkRat (193319) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [20, 118, 112], ⟨areaIndex (0, 1, 8), true, ((mkRat (16639) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [115, 92, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (174501) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [15, 121, 20, 0, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (153613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [120, 116, 28, 4, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (23399) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 95, 20, 119, 114, 11, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (98671) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [101, 0, 95, 15, 11, 114, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (10673) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 123, 126], ⟨areaIndex (0, 1, 8), true, ((mkRat (417381) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [125, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (191671) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [36, 20, 126, 123, 122, 19, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (24831) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [44, 26, 84, 128, 0, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (184331) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [44, 26, 84, 128, 47, 48], ⟨areaIndex (4, 7, 8), false, ((mkRat (419721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [45, 125, 20, 15, 0, 127], ⟨areaIndex (0, 1, 6), true, ((mkRat (30771) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [131, 34, 32, 31, 4, 66, 130], ⟨areaIndex (0, 3, 9), true, ((mkRat (145087) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [131, 34, 32, 31, 24, 124], ⟨areaIndex (3, 4, 9), true, ((mkRat (781) 4000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [20, 132, 126], ⟨areaIndex (0, 1, 8), true, ((mkRat (417623) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [129, 92, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (349061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [15, 135, 20, 0, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (153897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [134, 130, 28, 4, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (18853) 100000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 95, 20, 133, 128, 11, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (198147) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [101, 0, 95, 15, 11, 128, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (34227) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 137, 140], ⟨areaIndex (0, 1, 8), true, ((mkRat (26127) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [139, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (384147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [36, 20, 140, 137, 136, 19, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (62081) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [44, 26, 84, 142, 0, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (92333) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [44, 26, 84, 142, 47, 48], ⟨areaIndex (4, 7, 8), false, ((mkRat (104751) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [45, 139, 20, 15, 0, 141], ⟨areaIndex (0, 1, 6), true, ((mkRat (153967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [145, 34, 32, 31, 4, 66, 144], ⟨areaIndex (0, 3, 9), true, ((mkRat (581083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [145, 34, 32, 31, 24, 138], ⟨areaIndex (3, 4, 9), true, ((mkRat (195881) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [20, 146, 140], ⟨areaIndex (0, 1, 8), true, ((mkRat (209051) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [143, 92, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (87267) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [15, 149, 20, 0, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (153979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [148, 144, 28, 4, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (94479) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 95, 20, 147, 142, 11, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (198391) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [101, 0, 95, 15, 11, 142, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (171247) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 151, 154], ⟨areaIndex (0, 1, 8), true, ((mkRat (209113) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [153, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (384391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [36, 20, 154, 151, 150, 19, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (124163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [43, 157, 11, 92, 66, 24, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (108763) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [44, 26, 84, 156, 0, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (73907) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [44, 26, 84, 156, 47, 48], ⟨areaIndex (4, 7, 8), false, ((mkRat (209393) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [45, 153, 20, 15, 0, 155], ⟨areaIndex (0, 1, 6), true, ((mkRat (154001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [160, 34, 32, 31, 4, 66, 159], ⟨areaIndex (0, 3, 9), true, ((mkRat (290653) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [160, 34, 32, 31, 24, 152], ⟨areaIndex (3, 4, 9), true, ((mkRat (98039) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [20, 161, 154], ⟨areaIndex (0, 1, 8), true, ((mkRat (52281) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [157, 92, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (349069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [15, 164, 20, 0, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (38501) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [163, 159, 28, 4, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (18909) 100000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 95, 20, 162, 156, 11, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (99233) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [101, 0, 95, 15, 11, 156, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (2141) 12500))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 166, 169], ⟨areaIndex (0, 1, 8), true, ((mkRat (104571) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [168, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (192233) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [44, 26, 84, 171, 0, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (184799) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [44, 26, 84, 171, 47, 48], ⟨areaIndex (4, 7, 8), false, ((mkRat (418719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [45, 168, 20, 15, 0, 170], ⟨areaIndex (0, 1, 6), true, ((mkRat (154011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [173, 34, 32, 31, 4, 66, 172], ⟨areaIndex (0, 3, 9), true, ((mkRat (4651) 8000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [173, 34, 32, 31, 24, 167], ⟨areaIndex (3, 4, 9), true, ((mkRat (196139) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [20, 174, 169], ⟨areaIndex (0, 1, 8), true, ((mkRat (418291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [15, 177, 20, 0, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (38503) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [176, 172, 28, 4, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (189131) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 95, 20, 175, 171, 11, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (24811) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [101, 0, 95, 15, 11, 171, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (171291) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 178, 181], ⟨areaIndex (0, 1, 8), true, ((mkRat (418303) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [180, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (48061) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [44, 26, 84, 183, 0, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (23101) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [44, 26, 84, 183, 47, 48], ⟨areaIndex (4, 7, 8), false, ((mkRat (4187) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [45, 180, 20, 15, 0, 182], ⟨areaIndex (0, 1, 6), true, ((mkRat (77007) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [185, 34, 32, 31, 4, 66, 184], ⟨areaIndex (0, 3, 9), true, ((mkRat (116279) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [185, 34, 32, 31, 24, 179], ⟨areaIndex (3, 4, 9), true, ((mkRat (196157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [188, 184, 28, 4, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (189143) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 95, 20, 187, 183, 11, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (39699) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [101, 0, 95, 15, 11, 183, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (85647) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [20, 186, 191], ⟨areaIndex (0, 1, 8), true, ((mkRat (104577) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [190, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (76899) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [44, 26, 84, 193, 0, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (184811) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, false⟩, [44, 26, 84, 193, 1, 38, 42], ⟨areaIndex (0, 4, 8), false, ((mkRat (838763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [44, 26, 84, 193, 47, 48], ⟨areaIndex (4, 7, 8), false, ((mkRat (418693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [45, 190, 20, 15, 0, 192], ⟨areaIndex (0, 1, 6), true, ((mkRat (30803) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [196, 34, 32, 31, 4, 66, 194], ⟨areaIndex (0, 3, 9), true, ((mkRat (290701) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [196, 34, 32, 31, 18, 89, 20], ⟨areaIndex (1, 6, 9), true, ((mkRat (52899) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [196, 34, 32, 31, 24, 189], ⟨areaIndex (3, 4, 9), true, ((mkRat (196163) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [199, 197, 11], ⟨areaIndex (0, 1, 9), true, ((mkRat (352813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [200, 194, 28, 4, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (189147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [24, 32, 202, 31, 196], ⟨areaIndex (3, 4, 9), true, ((mkRat (49041) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [15, 95, 20, 198, 193, 11, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (198497) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [204, 15, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (384497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [44, 26, 84, 205, 0, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (46203) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 24 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 158 (3, 6, 7) false, [((mkRat (-108763) 250000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 79 (4, 6, 7) true, [((mkRat (-126683) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 197 (0, 1, 6) false, [((mkRat (-30803) 200000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 26 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 30 (4, 7, 8) false, [((mkRat (-279) 1000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 27 (3, 7, 9) true, [((mkRat (-279) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 31 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 203 (3, 4, 9) false, [((mkRat (-299041) 250000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 201 (0, 1, 9) false, [((mkRat (-352813) 1000000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 15 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 205 (1, 3, 8) true, [((mkRat (-384497) 1000000), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 96 (1, 8, 9) true, [((mkRat (-129257) 1000000), []), (-1, [0, 10]), (1, [0, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.relation (.quad (1, 3, 7, 4) [6, 8, 9] false), [((mkRat (-93) 91), []), (-1, [0]), (1, [0, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.relation (.contact 0), [(1, [0]), (-1, [1])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (6079) 10000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 206, (mkRat (46203) 125000)⟩, ⟨.record 28, (mkRat (93) 1000)⟩, ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 4, (mkRat (232189776) 244140625)⟩, ⟨.record 41, (mkRat (850943822849) 1000000000000)⟩, ⟨.record 165, (mkRat (349069) 1000000)⟩, ⟨.record 53, (mkRat (422183) 1000000)⟩⟩, true, ⟨.record 38, (mkRat (988155813439) 1000000000000)⟩⟩, [((mkRat (-1582898789647) 1000000000000), []), ((mkRat (1582898789647) 1000000000000), [2, 3]), ((mkRat (-1582898789647) 1000000000000), [2, 12]), ((mkRat (-988155813439) 1000000000000), [3, 13]), ((mkRat (988155813439) 1000000000000), [12]), ((mkRat (1582898789647) 1000000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (1477) 2500)), ⟨.record 28, (mkRat (93) 1000)⟩, ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 165, (mkRat (349069) 1000000)⟩, ⟨.record 206, (mkRat (46203) 125000)⟩, ⟨.record 52, (mkRat (422183) 1000000)⟩, ⟨.record 4, (mkRat (232189776) 244140625)⟩, ⟨.record 195, (mkRat (838763) 1000000)⟩⟩, false, ⟨.record 38, (mkRat (988155813439) 1000000000000)⟩⟩, [((mkRat (-12138489707) 7812500000), []), ((mkRat (12138489707) 7812500000), [2, 3]), ((mkRat (-988155813439) 1000000000000), [2, 10]), ((mkRat (-12138489707) 7812500000), [3, 11]), ((mkRat (12138489707) 7812500000), [10]), ((mkRat (988155813439) 1000000000000), [11])]⟩,
    ⟨.endpoint 32 (4, 8, 9) true, [((mkRat (-93) 1000), []), (1, [3, 11]), (-1, [3, 13]), (-1, [10]), (1, [10, 13]), (-1, [11, 12]), (1, [12])]⟩],
    [⟨0, 1, true, ((mkRat (210171) 500000))⟩,
    ⟨0, 2, true, ((mkRat (108999) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (108999) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (221101) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (221101) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (443949) 500000))⟩,
    ⟨2, 9, true, ((mkRat (443949) 500000))⟩,
    ⟨3, 6, false, ((mkRat (511727) 1000000))⟩,
    ⟨4, 7, false, ((mkRat (715639) 1000000))⟩,
    ⟨5, 6, true, ((mkRat (18051) 100000))⟩,
    ⟨6, 10, false, ((mkRat (111953) 125000))⟩,
    ⟨7, 11, false, ((mkRat (68687) 100000))⟩,
    ⟨8, 12, false, ((mkRat (68687) 100000))⟩,
    ⟨9, 13, false, ((mkRat (111953) 125000))⟩,
    ⟨10, 12, true, ((mkRat (6774) 15625))⟩,
    ⟨11, 0, true, ((mkRat (513653) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (19979) 50000))⟩,
    ⟨13, 11, true, ((mkRat (133933) 250000))⟩,
    ⟨14, 13, true, ((mkRat (668661) 1000000))⟩,
    ⟨15, 0, false, ((mkRat (853001) 1000000))⟩,
    ⟨16, 1, false, ((mkRat (853001) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (680499) 1000000))⟩,
    ⟨18, 10, true, ((mkRat (672783) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (210311) 500000))⟩,
    ⟨0, 2, true, ((mkRat (54513) 500000))⟩,
    ⟨1, 3, true, ((mkRat (54513) 500000))⟩,
    ⟨2, 2, false, ((mkRat (110539) 500000))⟩,
    ⟨2, 3, false, ((mkRat (110539) 500000))⟩,
    ⟨2, 8, true, ((mkRat (221987) 250000))⟩,
    ⟨2, 9, true, ((mkRat (221987) 250000))⟩,
    ⟨3, 6, false, ((mkRat (15991) 31250))⟩,
    ⟨5, 6, true, ((mkRat (45139) 250000))⟩,
    ⟨7, 11, false, ((mkRat (34343) 50000))⟩,
    ⟨8, 12, false, ((mkRat (34343) 50000))⟩,
    ⟨10, 12, true, ((mkRat (43357) 100000))⟩,
    ⟨19, 12, true, ((mkRat (109021) 250000))⟩,
    ⟨19, 13, true, ((mkRat (689103) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (999) 2500))⟩,
    ⟨13, 11, true, ((mkRat (133939) 250000))⟩,
    ⟨15, 0, false, ((mkRat (426483) 500000))⟩,
    ⟨16, 1, false, ((mkRat (426483) 500000))⟩,
    ⟨18, 10, true, ((mkRat (336407) 500000))⟩,
    ⟨0, 1, true, ((mkRat (210333) 500000))⟩,
    ⟨19, 12, true, ((mkRat (109027) 250000))⟩,
    ⟨19, 13, true, ((mkRat (137829) 200000))⟩],
    [((mkRat (513653) 1000000), (mkRat (426483) 500000)), ((mkRat (210333) 500000), (mkRat (426483) 500000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (45139) 250000), (mkRat (15991) 31250)), ((mkRat (999) 2500), (mkRat (715639) 1000000)), ((mkRat (221987) 250000), 1), ((mkRat (221987) 250000), 1), ((mkRat (336407) 500000), (mkRat (111953) 125000)), ((mkRat (133939) 250000), (mkRat (34343) 50000)), ((mkRat (109027) 250000), (mkRat (34343) 50000)), ((mkRat (137829) 200000), (mkRat (111953) 125000))]⟩⟩

def mmpm_node_rmmmmppppStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]

def mmpm_node_rmmmmppppStage0Facts0 : List SFact := (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))

def mmpm_node_rmmmmppppStage0SignData1 : List SignStep := (mmpm_node_rmmmmppppStage0.signs.drop 0).take 8
def mmpm_node_rmmmmppppStage0Facts1 : List SFact := mmpm_node_rmmmmppppStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmppppStage0Facts0
theorem mmpm_node_rmmmmppppStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts0 mmpm_node_rmmmmppppStage0SignData1 = some mmpm_node_rmmmmppppStage0Facts1 := by
  decide +kernel

def mmpm_node_rmmmmppppStage0SignData2 : List SignStep := (mmpm_node_rmmmmppppStage0.signs.drop 8).take 8
def mmpm_node_rmmmmppppStage0Facts2 : List SFact := mmpm_node_rmmmmppppStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmppppStage0Facts1
theorem mmpm_node_rmmmmppppStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts1 mmpm_node_rmmmmppppStage0SignData2 = some mmpm_node_rmmmmppppStage0Facts2 := by
  decide +kernel

def mmpm_node_rmmmmppppStage0SignData3 : List SignStep := (mmpm_node_rmmmmppppStage0.signs.drop 16).take 8
def mmpm_node_rmmmmppppStage0Facts3 : List SFact := mmpm_node_rmmmmppppStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmppppStage0Facts2
theorem mmpm_node_rmmmmppppStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts2 mmpm_node_rmmmmppppStage0SignData3 = some mmpm_node_rmmmmppppStage0Facts3 := by
  decide +kernel

def mmpm_node_rmmmmppppStage0SignData4 : List SignStep := (mmpm_node_rmmmmppppStage0.signs.drop 24).take 3
def mmpm_node_rmmmmppppStage0Facts4 : List SFact := mmpm_node_rmmmmppppStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmppppStage0Facts3
theorem mmpm_node_rmmmmppppStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts3 mmpm_node_rmmmmppppStage0SignData4 = some mmpm_node_rmmmmppppStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts0 mmpm_node_rmmmmppppStage0.signs = some mmpm_node_rmmmmppppStage0Facts4 := by
  let chunks := mmpm_node_rmmmmppppStage0SignData1 ++ (mmpm_node_rmmmmppppStage0SignData2 ++ (mmpm_node_rmmmmppppStage0SignData3 ++ (mmpm_node_rmmmmppppStage0SignData4)))
  have hSteps : chunks = mmpm_node_rmmmmppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts0 steps = some mmpm_node_rmmmmppppStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmppppStage0Signs1_checked (replaySigns_compose mmpm_node_rmmmmppppStage0Signs2_checked (replaySigns_compose mmpm_node_rmmmmppppStage0Signs3_checked (mmpm_node_rmmmmppppStage0Signs4_checked))))

theorem mmpm_node_rmmmmppppStage0Seeds0_checked :
    (listSlice mmpm_node_rmmmmppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Seeds1_checked :
    (listSlice mmpm_node_rmmmmppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Seeds2_checked :
    (listSlice mmpm_node_rmmmmppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Seeds3_checked :
    (listSlice mmpm_node_rmmmmppppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Seeds4_checked :
    (listSlice mmpm_node_rmmmmppppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Seeds5_checked :
    (listSlice mmpm_node_rmmmmppppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Seeds6_checked :
    (listSlice mmpm_node_rmmmmppppStage0.area.seeds (48,5)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Seeds_checked : mmpm_node_rmmmmppppStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmppppStage0Seeds0_checked, mmpm_node_rmmmmppppStage0Seeds1_checked, mmpm_node_rmmmmppppStage0Seeds2_checked, mmpm_node_rmmmmppppStage0Seeds3_checked, mmpm_node_rmmmmppppStage0Seeds4_checked, mmpm_node_rmmmmppppStage0Seeds5_checked, mmpm_node_rmmmmppppStage0Seeds6_checked]

def mmpm_node_rmmmmppppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (40383) 62500))⟩,
    ⟨39, true, ((mkRat (2636931043) 6250000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (2836556043) 6250000000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (916791) 1000000))⟩,
    ⟨14, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨17, false, ((mkRat (916791) 1000000))⟩,
    ⟨18, false, ((mkRat (410954316123) 500000000000))⟩,
    ⟨19, false, ((mkRat (19754095677) 31250000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨38, false, ((mkRat (156885960929) 250000000000))⟩,
    ⟨39, false, ((mkRat (53672735029) 62500000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (429705518171) 500000000000))⟩,
    ⟨49, false, ((mkRat (157695943359) 250000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨138, false, ((mkRat (139071420861) 250000000000))⟩,
    ⟨139, false, ((mkRat (10933167989) 15625000000))⟩,
    ⟨147, false, ((mkRat (272145920151) 500000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (35264514971) 62500000000))⟩,
    ⟨368, false, ((mkRat (185143) 500000))⟩,
    ⟨348, false, ((mkRat (217707) 500000))⟩,
    ⟨349, false, ((mkRat (217707) 500000))⟩,
    ⟨36, true, ((mkRat (100999) 500000))⟩,
    ⟨16, true, ((mkRat (57469) 500000))⟩,
    ⟨167, true, ((mkRat (13157) 100000))⟩,
    ⟨38, true, ((mkRat (2429) 10000))⟩,
    ⟨348, true, ((mkRat (129717) 1000000))⟩,
    ⟨349, true, ((mkRat (36179) 250000))⟩,
    ⟨89, true, ((mkRat (149707) 1000000))⟩,
    ⟨46, true, ((mkRat (95463) 1000000))⟩,
    ⟨368, true, ((mkRat (125143) 1000000))⟩,
    ⟨68, true, ((mkRat (55637) 500000))⟩,
    ⟨178, true, ((mkRat (30023) 200000))⟩,
    ⟨89, true, ((mkRat (65893) 250000))⟩,
    ⟨18, true, ((mkRat (79803) 250000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨49, true, ((mkRat (281463) 1000000))⟩,
    ⟨138, true, ((mkRat (311143) 1000000))⟩,
    ⟨147, true, ((mkRat (15427) 125000))⟩,
    ⟨469, true, ((mkRat (28581) 250000))⟩,
    ⟨368, true, ((mkRat (73573) 500000))⟩,
    ⟨689, true, ((mkRat (27257) 250000))⟩,
    ⟨67, true, ((mkRat (121821) 1000000))⟩,
    ⟨367, true, ((mkRat (52759) 125000))⟩,
    ⟨36, true, ((mkRat (267523) 1000000))⟩,
    ⟨18, false, ((mkRat (164381) 200000))⟩,
    ⟨38, true, ((mkRat (59067) 200000))⟩,
    ⟨478, false, ((mkRat (2503) 5000))⟩,
    ⟨16, true, ((mkRat (121661) 1000000))⟩,
    ⟨167, true, ((mkRat (141119) 1000000))⟩,
    ⟨467, true, ((mkRat (15301) 62500))⟩,
    ⟨68, true, ((mkRat (31629) 250000))⟩,
    ⟨348, true, ((mkRat (138241) 1000000))⟩,
    ⟨39, true, ((mkRat (248759) 500000))⟩,
    ⟨169, true, ((mkRat (101939) 1000000))⟩,
    ⟨349, true, ((mkRat (154611) 1000000))⟩,
    ⟨178, true, ((mkRat (80663) 500000))⟩,
    ⟨48, true, ((mkRat (516767) 1000000))⟩,
    ⟨18, true, ((mkRat (341177) 1000000))⟩,
    ⟨138, true, ((mkRat (166573) 500000))⟩,
    ⟨16, true, ((mkRat (125333) 1000000))⟩,
    ⟨167, true, ((mkRat (142993) 1000000))⟩,
    ⟨38, true, ((mkRat (31323) 100000))⟩,
    ⟨348, true, ((mkRat (39769) 250000))⟩,
    ⟨46, true, ((mkRat (52991) 500000))⟩,
    ⟨368, true, ((mkRat (32197) 200000))⟩,
    ⟨68, true, ((mkRat (71481) 500000))⟩,
    ⟨89, true, ((mkRat (55513) 200000))⟩,
    ⟨189, true, ((mkRat (7893) 62500))⟩,
    ⟨18, true, ((mkRat (72259) 200000))⟩,
    ⟨49, true, ((mkRat (156653) 500000))⟩,
    ⟨138, true, ((mkRat (69397) 200000))⟩,
    ⟨469, true, ((mkRat (14741) 125000))⟩,
    ⟨368, true, ((mkRat (165881) 1000000))⟩,
    ⟨689, true, ((mkRat (55171) 500000))⟩,
    ⟨38, true, ((mkRat (162243) 500000))⟩,
    ⟨478, false, ((mkRat (234197) 500000))⟩,
    ⟨16, true, ((mkRat (16087) 125000))⟩,
    ⟨39, true, ((mkRat (105799) 200000))⟩,
    ⟨349, true, ((mkRat (84689) 500000))⟩,
    ⟨18, true, ((mkRat (182329) 500000))⟩,
    ⟨49, true, ((mkRat (31691) 100000))⟩,
    ⟨138, true, ((mkRat (351881) 1000000))⟩,
    ⟨16, true, ((mkRat (64629) 500000))⟩,
    ⟨38, true, ((mkRat (82117) 250000))⟩,
    ⟨348, true, ((mkRat (167467) 1000000))⟩,
    ⟨368, true, ((mkRat (170431) 1000000))⟩,
    ⟨68, true, ((mkRat (148079) 1000000))⟩,
    ⟨18, true, ((mkRat (370337) 1000000))⟩,
    ⟨138, true, ((mkRat (356431) 1000000))⟩,
    ⟨469, true, ((mkRat (23667) 200000))⟩,
    ⟨38, true, ((mkRat (41521) 125000))⟩,
    ⟨478, false, ((mkRat (229953) 500000))⟩,
    ⟨16, true, ((mkRat (4069) 31250))⟩,
    ⟨39, true, ((mkRat (8396) 15625))⟩,
    ⟨349, true, ((mkRat (174201) 1000000))⟩,
    ⟨18, true, ((mkRat (371287) 1000000))⟩,
    ⟨49, true, ((mkRat (317317) 1000000))⟩,
    ⟨16, true, ((mkRat (130367) 1000000))⟩,
    ⟨348, true, ((mkRat (170063) 1000000))⟩,
    ⟨349, true, ((mkRat (87363) 500000))⟩,
    ⟨368, true, ((mkRat (172329) 1000000))⟩,
    ⟨68, true, ((mkRat (37171) 250000))⟩,
    ⟨18, true, ((mkRat (372051) 1000000))⟩,
    ⟨138, true, ((mkRat (358329) 1000000))⟩,
    ⟨469, true, ((mkRat (118381) 1000000))⟩,
    ⟨38, true, ((mkRat (20857) 62500))⟩,
    ⟨478, false, ((mkRat (458201) 1000000))⟩,
    ⟨16, true, ((mkRat (65247) 500000))⟩,
    ⟨39, false, ((mkRat (858759) 1000000))⟩,
    ⟨39, true, ((mkRat (21561) 40000))⟩,
    ⟨349, true, ((mkRat (10961) 62500))⟩,
    ⟨18, true, ((mkRat (186089) 500000))⟩,
    ⟨49, true, ((mkRat (317363) 1000000))⟩,
    ⟨16, true, ((mkRat (26103) 200000))⟩,
    ⟨348, true, ((mkRat (170833) 1000000))⟩,
    ⟨349, true, ((mkRat (175533) 1000000))⟩,
    ⟨368, true, ((mkRat (34571) 200000))⟩,
    ⟨68, true, ((mkRat (18617) 125000))⟩,
    ⟨18, true, ((mkRat (372451) 1000000))⟩,
    ⟨138, true, ((mkRat (71771) 200000))⟩,
    ⟨469, true, ((mkRat (118387) 1000000))⟩,
    ⟨38, true, ((mkRat (16707) 50000))⟩,
    ⟨478, false, ((mkRat (7152) 15625))⟩,
    ⟨16, true, ((mkRat (130561) 1000000))⟩,
    ⟨39, false, ((mkRat (858681) 1000000))⟩,
    ⟨39, true, ((mkRat (539491) 1000000))⟩,
    ⟨349, true, ((mkRat (87857) 500000))⟩,
    ⟨18, true, ((mkRat (372497) 1000000))⟩,
    ⟨49, true, ((mkRat (317369) 1000000))⟩,
    ⟨16, true, ((mkRat (130569) 1000000))⟩,
    ⟨348, true, ((mkRat (42767) 250000))⟩,
    ⟨349, true, ((mkRat (87881) 500000))⟩,
    ⟨368, true, ((mkRat (173001) 1000000))⟩,
    ⟨68, true, ((mkRat (74503) 500000))⟩,
    ⟨18, true, ((mkRat (14903) 40000))⟩,
    ⟨138, true, ((mkRat (359001) 1000000))⟩,
    ⟨38, true, ((mkRat (167129) 500000))⟩,
    ⟨478, false, ((mkRat (457597) 1000000))⟩,
    ⟨16, true, ((mkRat (65291) 500000))⟩,
    ⟨39, false, ((mkRat (858659) 1000000))⟩,
    ⟨39, true, ((mkRat (26981) 50000))⟩,
    ⟨349, true, ((mkRat (43953) 250000))⟩,
    ⟨18, true, ((mkRat (93147) 250000))⟩,
    ⟨16, true, ((mkRat (16323) 125000))⟩,
    ⟨348, true, ((mkRat (34227) 200000))⟩,
    ⟨349, true, ((mkRat (87913) 500000))⟩,
    ⟨368, true, ((mkRat (86521) 500000))⟩,
    ⟨68, true, ((mkRat (5961) 40000))⟩,
    ⟨18, true, ((mkRat (372609) 1000000))⟩,
    ⟨138, true, ((mkRat (179521) 500000))⟩,
    ⟨38, true, ((mkRat (83573) 250000))⟩,
    ⟨478, false, ((mkRat (11439) 25000))⟩,
    ⟨16, true, ((mkRat (32647) 250000))⟩,
    ⟨39, false, ((mkRat (858653) 1000000))⟩,
    ⟨49, false, ((mkRat (315329) 500000))⟩,
    ⟨39, true, ((mkRat (539657) 1000000))⟩,
    ⟨169, true, ((mkRat (103161) 1000000))⟩,
    ⟨349, true, ((mkRat (1099) 6250))⟩,
    ⟨67, true, ((mkRat (123397) 1000000))⟩,
    ⟨348, true, ((mkRat (85577) 500000))⟩,
    ⟨349, true, ((mkRat (43961) 250000))⟩,
    ⟨368, true, ((mkRat (173053) 1000000))⟩,
    ⟨68, true, ((mkRat (149031) 1000000))⟩,
    ⟨18, true, ((mkRat (372619) 1000000))⟩,
    ⟨138, true, ((mkRat (359053) 1000000))⟩,
    ⟨367, true, ((mkRat (425011) 1000000))⟩,
    ⟨38, true, ((mkRat (334301) 1000000))⟩,
    ⟨48, false, ((mkRat (423173) 500000))⟩,
    ⟨478, false, ((mkRat (9151) 20000))⟩,
    ⟨16, true, ((mkRat (130589) 1000000))⟩,
    ⟨39, false, ((mkRat (858651) 1000000))⟩,
    ⟨39, true, ((mkRat (539667) 1000000))⟩,
    ⟨349, true, ((mkRat (21981) 125000))⟩,
    ⟨348, true, ((mkRat (171159) 1000000))⟩,
    ⟨349, true, ((mkRat (175849) 1000000))⟩,
    ⟨368, true, ((mkRat (2704) 15625))⟩,
    ⟨68, true, ((mkRat (18629) 125000))⟩,
    ⟨18, true, ((mkRat (372621) 1000000))⟩,
    ⟨138, true, ((mkRat (22441) 62500))⟩,
    ⟨38, true, ((mkRat (334303) 1000000))⟩,
    ⟨478, false, ((mkRat (457547) 1000000))⟩,
    ⟨16, true, ((mkRat (13059) 100000))⟩,
    ⟨39, false, ((mkRat (17173) 20000))⟩,
    ⟨39, true, ((mkRat (539669) 1000000))⟩,
    ⟨349, true, ((mkRat (3517) 20000))⟩,
    ⟨19, true, ((mkRat (326751) 1000000))⟩,
    ⟨348, true, ((mkRat (4279) 25000))⟩,
    ⟨368, true, ((mkRat (173057) 1000000))⟩,
    ⟨68, true, ((mkRat (149033) 1000000))⟩,
    ⟨18, true, ((mkRat (372623) 1000000))⟩,
    ⟨138, true, ((mkRat (359057) 1000000))⟩,
    ⟨38, true, ((mkRat (10447) 31250))⟩]
theorem mmpm_node_rmmmmppppStage0Records_eq : mmpm_node_rmmmmppppStage0Records = mmpm_node_rmmmmppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmppppStage0Area0_checked :
    mmpm_node_rmmmmppppStage0.area.checkSlice .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Area1_checked :
    mmpm_node_rmmmmppppStage0.area.checkSlice .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Area2_checked :
    mmpm_node_rmmmmppppStage0.area.checkSlice .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Area3_checked :
    mmpm_node_rmmmmppppStage0.area.checkSlice .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Area4_checked :
    mmpm_node_rmmmmppppStage0.area.checkSlice .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Area5_checked :
    mmpm_node_rmmmmppppStage0.area.checkSlice .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Area6_checked :
    mmpm_node_rmmmmppppStage0.area.checkSlice .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Area7_checked :
    mmpm_node_rmmmmppppStage0.area.checkSlice .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Area8_checked :
    mmpm_node_rmmmmppppStage0.area.checkSlice .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Area9_checked :
    mmpm_node_rmmmmppppStage0.area.checkSlice .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Area10_checked :
    mmpm_node_rmmmmppppStage0.area.checkSlice .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Area11_checked :
    mmpm_node_rmmmmppppStage0.area.checkSlice .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Area12_checked :
    mmpm_node_rmmmmppppStage0.area.checkSlice .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Area13_checked :
    mmpm_node_rmmmmppppStage0.area.checkSlice .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Area14_checked :
    mmpm_node_rmmmmppppStage0.area.checkSlice .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records (168,7) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Area_checked :
    mmpm_node_rmmmmppppStage0.area.check .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 7)] mmpm_node_rmmmmppppStage0Records_eq (by decide +kernel) mmpm_node_rmmmmppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmppppStage0Area0_checked, mmpm_node_rmmmmppppStage0Area1_checked, mmpm_node_rmmmmppppStage0Area2_checked, mmpm_node_rmmmmppppStage0Area3_checked, mmpm_node_rmmmmppppStage0Area4_checked, mmpm_node_rmmmmppppStage0Area5_checked, mmpm_node_rmmmmppppStage0Area6_checked, mmpm_node_rmmmmppppStage0Area7_checked, mmpm_node_rmmmmppppStage0Area8_checked, mmpm_node_rmmmmppppStage0Area9_checked, mmpm_node_rmmmmppppStage0Area10_checked, mmpm_node_rmmmmppppStage0Area11_checked, mmpm_node_rmmmmppppStage0Area12_checked, mmpm_node_rmmmmppppStage0Area13_checked, mmpm_node_rmmmmppppStage0Area14_checked]

theorem mmpm_node_rmmmmppppStage0Factors0_checked :
    (listSlice mmpm_node_rmmmmppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Factors1_checked :
    (listSlice mmpm_node_rmmmmppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Factors2_checked :
    (listSlice mmpm_node_rmmmmppppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Factors3_checked :
    (listSlice mmpm_node_rmmmmppppStage0.coordinate.factors (24,6)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Factors_checked : mmpm_node_rmmmmppppStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmppppStage0Factors0_checked, mmpm_node_rmmmmppppStage0Factors1_checked, mmpm_node_rmmmmppppStage0Factors2_checked, mmpm_node_rmmmmppppStage0Factors3_checked]

def mmpm_node_rmmmmppppStage0CutData1 : List Cut := (mmpm_node_rmmmmppppStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rmmmmppppStage0CutBox1 : Box := [((mkRat (6383) 15625), (mkRat (87741) 100000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (29767) 200000), (mkRat (52701) 100000)), ((mkRat (232781) 1000000), (mkRat (727547) 1000000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmppppStage0Cut1_checked : fastRefineBox (mmpm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0CutData1 = some mmpm_node_rmmmmppppStage0CutBox1 := by
  decide +kernel

def mmpm_node_rmmmmppppStage0CutData2 : List Cut := (mmpm_node_rmmmmppppStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rmmmmppppStage0CutBox2 : Box := [((mkRat (118473) 250000), (mkRat (87741) 100000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (29767) 200000), (mkRat (52701) 100000)), ((mkRat (232781) 1000000), (mkRat (727547) 1000000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (197707) 500000), (mkRat (21547) 31250)), ((mkRat (400633) 1000000), (mkRat (21547) 31250)), ((mkRat (121527) 200000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmppppStage0Cut2_checked : fastRefineBox (mmpm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage0CutBox1 mmpm_node_rmmmmppppStage0CutData2 = some mmpm_node_rmmmmppppStage0CutBox2 := by
  decide +kernel

def mmpm_node_rmmmmppppStage0CutData3 : List Cut := (mmpm_node_rmmmmppppStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rmmmmppppStage0CutBox3 : Box := [((mkRat (118473) 250000), (mkRat (87741) 100000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (29767) 200000), (mkRat (52701) 100000)), ((mkRat (74121) 200000), (mkRat (727547) 1000000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (499041) 1000000), (mkRat (21547) 31250)), ((mkRat (400633) 1000000), (mkRat (21547) 31250)), ((mkRat (121527) 200000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmppppStage0Cut3_checked : fastRefineBox (mmpm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage0CutBox2 mmpm_node_rmmmmppppStage0CutData3 = some mmpm_node_rmmmmppppStage0CutBox3 := by
  decide +kernel

def mmpm_node_rmmmmppppStage0CutData4 : List Cut := (mmpm_node_rmmmmppppStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rmmmmppppStage0CutBox4 : Box := [((mkRat (118473) 250000), (mkRat (215663) 250000)), ((mkRat (6383) 15625), (mkRat (215663) 250000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (29767) 200000), (mkRat (52701) 100000)), ((mkRat (74121) 200000), (mkRat (727547) 1000000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (499041) 1000000), (mkRat (21547) 31250)), ((mkRat (400633) 1000000), (mkRat (21547) 31250)), ((mkRat (324137) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmppppStage0Cut4_checked : fastRefineBox (mmpm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage0CutBox3 mmpm_node_rmmmmppppStage0CutData4 = some mmpm_node_rmmmmppppStage0CutBox4 := by
  decide +kernel

def mmpm_node_rmmmmppppStage0CutData5 : List Cut := (mmpm_node_rmmmmppppStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rmmmmppppStage0CutBox5 : Box := [((mkRat (118473) 250000), (mkRat (215663) 250000)), ((mkRat (6383) 15625), (mkRat (215663) 250000)), ((mkRat (107807) 1000000), (mkRat (111071) 500000)), ((mkRat (107807) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (29767) 200000), (mkRat (52701) 100000)), ((mkRat (74121) 200000), (mkRat (727547) 1000000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (641513) 1000000), (mkRat (448253) 500000)), ((mkRat (499041) 1000000), (mkRat (21547) 31250)), ((mkRat (400633) 1000000), (mkRat (21547) 31250)), ((mkRat (324137) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmppppStage0Cut5_checked : fastRefineBox (mmpm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage0CutBox4 mmpm_node_rmmmmppppStage0CutData5 = some mmpm_node_rmmmmppppStage0CutBox5 := by
  decide +kernel

def mmpm_node_rmmmmppppStage0CutData6 : List Cut := (mmpm_node_rmmmmppppStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rmmmmppppStage0CutBox6 : Box := [((mkRat (118473) 250000), (mkRat (215663) 250000)), ((mkRat (6383) 15625), (mkRat (215663) 250000)), ((mkRat (107807) 1000000), (mkRat (111071) 500000)), ((mkRat (107807) 1000000), (mkRat (111071) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (29767) 200000), (mkRat (261817) 500000)), ((mkRat (74121) 200000), (mkRat (362801) 500000)), ((mkRat (177133) 200000), 1), ((mkRat (177133) 200000), 1), ((mkRat (641513) 1000000), (mkRat (448253) 500000)), ((mkRat (499041) 1000000), (mkRat (21547) 31250)), ((mkRat (400633) 1000000), (mkRat (21547) 31250)), ((mkRat (324137) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmppppStage0Cut6_checked : fastRefineBox (mmpm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage0CutBox5 mmpm_node_rmmmmppppStage0CutData6 = some mmpm_node_rmmmmppppStage0CutBox6 := by
  decide +kernel

def mmpm_node_rmmmmppppStage0CutData7 : List Cut := (mmpm_node_rmmmmppppStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rmmmmppppStage0CutBox7 : Box := [((mkRat (118473) 250000), (mkRat (215663) 250000)), ((mkRat (6383) 15625), (mkRat (215663) 250000)), ((mkRat (107807) 1000000), (mkRat (111071) 500000)), ((mkRat (107807) 1000000), (mkRat (111071) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (75691) 500000), (mkRat (261817) 500000)), ((mkRat (74121) 200000), (mkRat (362801) 500000)), ((mkRat (177133) 200000), 1), ((mkRat (177133) 200000), 1), ((mkRat (641513) 1000000), (mkRat (895763) 1000000)), ((mkRat (499041) 1000000), (mkRat (85911) 125000)), ((mkRat (400633) 1000000), (mkRat (85911) 125000)), ((mkRat (324137) 500000), (mkRat (895763) 1000000))]
theorem mmpm_node_rmmmmppppStage0Cut7_checked : fastRefineBox (mmpm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage0CutBox6 mmpm_node_rmmmmppppStage0CutData7 = some mmpm_node_rmmmmppppStage0CutBox7 := by
  decide +kernel

def mmpm_node_rmmmmppppStage0CutData8 : List Cut := (mmpm_node_rmmmmppppStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rmmmmppppStage0CutBox8 : Box := [((mkRat (23771) 50000), (mkRat (854533) 1000000)), ((mkRat (6383) 15625), (mkRat (215663) 250000)), ((mkRat (107807) 1000000), (mkRat (111071) 500000)), ((mkRat (107807) 1000000), (mkRat (111071) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (75691) 500000), (mkRat (261817) 500000)), ((mkRat (15037) 40000), (mkRat (362801) 500000)), ((mkRat (177133) 200000), 1), ((mkRat (177133) 200000), 1), ((mkRat (641513) 1000000), (mkRat (895763) 1000000)), ((mkRat (252591) 500000), (mkRat (85911) 125000)), ((mkRat (204571) 500000), (mkRat (85911) 125000)), ((mkRat (324137) 500000), (mkRat (895763) 1000000))]
theorem mmpm_node_rmmmmppppStage0Cut8_checked : fastRefineBox (mmpm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage0CutBox7 mmpm_node_rmmmmppppStage0CutData8 = some mmpm_node_rmmmmppppStage0CutBox8 := by
  decide +kernel

def mmpm_node_rmmmmppppStage0CutData9 : List Cut := (mmpm_node_rmmmmppppStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rmmmmppppStage0CutBox9 : Box := [((mkRat (23771) 50000), (mkRat (854533) 1000000)), ((mkRat (418651) 1000000), (mkRat (854533) 1000000)), ((mkRat (108831) 1000000), (mkRat (111071) 500000)), ((mkRat (107807) 1000000), (mkRat (111071) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (75691) 500000), (mkRat (261817) 500000)), ((mkRat (15037) 40000), (mkRat (362801) 500000)), ((mkRat (177133) 200000), 1), ((mkRat (177133) 200000), 1), ((mkRat (649101) 1000000), (mkRat (895763) 1000000)), ((mkRat (252591) 500000), (mkRat (85911) 125000)), ((mkRat (204571) 500000), (mkRat (85911) 125000)), ((mkRat (327907) 500000), (mkRat (895763) 1000000))]
theorem mmpm_node_rmmmmppppStage0Cut9_checked : fastRefineBox (mmpm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage0CutBox8 mmpm_node_rmmmmppppStage0CutData9 = some mmpm_node_rmmmmppppStage0CutBox9 := by
  decide +kernel

def mmpm_node_rmmmmppppStage0CutData10 : List Cut := (mmpm_node_rmmmmppppStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rmmmmppppStage0CutBox10 : Box := [((mkRat (23771) 50000), (mkRat (854533) 1000000)), ((mkRat (418651) 1000000), (mkRat (854533) 1000000)), ((mkRat (108831) 1000000), (mkRat (3457) 15625)), ((mkRat (108831) 1000000), (mkRat (3457) 15625)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (75691) 500000), (mkRat (261817) 500000)), ((mkRat (15037) 40000), (mkRat (362801) 500000)), ((mkRat (887583) 1000000), 1), ((mkRat (887583) 1000000), 1), ((mkRat (649101) 1000000), (mkRat (895763) 1000000)), ((mkRat (252591) 500000), (mkRat (85911) 125000)), ((mkRat (204571) 500000), (mkRat (85911) 125000)), ((mkRat (327907) 500000), (mkRat (895763) 1000000))]
theorem mmpm_node_rmmmmppppStage0Cut10_checked : fastRefineBox (mmpm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage0CutBox9 mmpm_node_rmmmmppppStage0CutData10 = some mmpm_node_rmmmmppppStage0CutBox10 := by
  decide +kernel

def mmpm_node_rmmmmppppStage0CutData11 : List Cut := (mmpm_node_rmmmmppppStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rmmmmppppStage0CutBox11 : Box := [((mkRat (23771) 50000), (mkRat (854533) 1000000)), ((mkRat (418651) 1000000), (mkRat (854533) 1000000)), ((mkRat (108831) 1000000), (mkRat (3457) 15625)), ((mkRat (108831) 1000000), (mkRat (3457) 15625)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (7641) 50000), (mkRat (261543) 500000)), ((mkRat (15037) 40000), (mkRat (725287) 1000000)), ((mkRat (887583) 1000000), 1), ((mkRat (887583) 1000000), 1), ((mkRat (649101) 1000000), (mkRat (895643) 1000000)), ((mkRat (252591) 500000), (mkRat (686929) 1000000)), ((mkRat (204571) 500000), (mkRat (85911) 125000)), ((mkRat (327907) 500000), (mkRat (895763) 1000000))]
theorem mmpm_node_rmmmmppppStage0Cut11_checked : fastRefineBox (mmpm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage0CutBox10 mmpm_node_rmmmmppppStage0CutData11 = some mmpm_node_rmmmmppppStage0CutBox11 := by
  decide +kernel

def mmpm_node_rmmmmppppStage0CutData12 : List Cut := (mmpm_node_rmmmmppppStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rmmmmppppStage0CutBox12 : Box := [((mkRat (475669) 1000000), (mkRat (854533) 1000000)), ((mkRat (418651) 1000000), (mkRat (854533) 1000000)), ((mkRat (108831) 1000000), (mkRat (3457) 15625)), ((mkRat (108831) 1000000), (mkRat (3457) 15625)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (7641) 50000), (mkRat (261543) 500000)), ((mkRat (15037) 40000), (mkRat (725287) 1000000)), ((mkRat (887583) 1000000), 1), ((mkRat (887583) 1000000), 1), ((mkRat (649101) 1000000), (mkRat (895643) 1000000)), ((mkRat (252591) 500000), (mkRat (686929) 1000000)), ((mkRat (410721) 1000000), (mkRat (686929) 1000000)), ((mkRat (327907) 500000), (mkRat (895643) 1000000))]
theorem mmpm_node_rmmmmppppStage0Cut12_checked : fastRefineBox (mmpm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage0CutBox11 mmpm_node_rmmmmppppStage0CutData12 = some mmpm_node_rmmmmppppStage0CutBox12 := by
  decide +kernel

def mmpm_node_rmmmmppppStage0CutData13 : List Cut := (mmpm_node_rmmmmppppStage0.coordinate.updates.drop 60).take 5
def mmpm_node_rmmmmppppStage0CutBox13 : Box := [((mkRat (475669) 1000000), (mkRat (853217) 1000000)), ((mkRat (418651) 1000000), (mkRat (853217) 1000000)), ((mkRat (108831) 1000000), (mkRat (3457) 15625)), ((mkRat (108831) 1000000), (mkRat (3457) 15625)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (7641) 50000), (mkRat (261543) 500000)), ((mkRat (376781) 1000000), (mkRat (7221) 10000)), ((mkRat (887583) 1000000), 1), ((mkRat (887583) 1000000), 1), ((mkRat (649101) 1000000), (mkRat (895643) 1000000)), ((mkRat (50617) 100000), (mkRat (686929) 1000000)), ((mkRat (410721) 1000000), (mkRat (686929) 1000000)), ((mkRat (327907) 500000), (mkRat (895643) 1000000))]
theorem mmpm_node_rmmmmppppStage0Cut13_checked : fastRefineBox (mmpm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage0CutBox12 mmpm_node_rmmmmppppStage0CutData13 = some mmpm_node_rmmmmppppStage0CutBox13 := by
  decide +kernel

def mmpm_node_rmmmmppppStage0CutData14 : List Cut := (mmpm_node_rmmmmppppStage0.coordinate.updates.drop 65).take 2
def mmpm_node_rmmmmppppStage0CutBox14 : Box := [((mkRat (475669) 1000000), (mkRat (853217) 1000000)), ((mkRat (418651) 1000000), (mkRat (853217) 1000000)), ((mkRat (108831) 1000000), (mkRat (3457) 15625)), ((mkRat (108831) 1000000), (mkRat (3457) 15625)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (7641) 50000), (mkRat (261543) 500000)), ((mkRat (376781) 1000000), (mkRat (7221) 10000)), ((mkRat (887583) 1000000), 1), ((mkRat (887583) 1000000), 1), ((mkRat (325159) 500000), (mkRat (895643) 1000000)), ((mkRat (50617) 100000), (mkRat (686929) 1000000)), ((mkRat (410721) 1000000), (mkRat (686929) 1000000)), ((mkRat (10266) 15625), (mkRat (895643) 1000000))]
theorem mmpm_node_rmmmmppppStage0Cut14_checked : fastRefineBox (mmpm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage0CutBox13 mmpm_node_rmmmmppppStage0CutData14 = some mmpm_node_rmmmmppppStage0CutBox14 := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage0Cuts_checked :
    fastRefineBox (mmpm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0.coordinate.updates = some mmpm_node_rmmmmppppStage0.coordinate.final := by
  let chunks := mmpm_node_rmmmmppppStage0CutData1 ++ (mmpm_node_rmmmmppppStage0CutData2 ++ (mmpm_node_rmmmmppppStage0CutData3 ++ (mmpm_node_rmmmmppppStage0CutData4 ++ (mmpm_node_rmmmmppppStage0CutData5 ++ (mmpm_node_rmmmmppppStage0CutData6 ++ (mmpm_node_rmmmmppppStage0CutData7 ++ (mmpm_node_rmmmmppppStage0CutData8 ++ (mmpm_node_rmmmmppppStage0CutData9 ++ (mmpm_node_rmmmmppppStage0CutData10 ++ (mmpm_node_rmmmmppppStage0CutData11 ++ (mmpm_node_rmmmmppppStage0CutData12 ++ (mmpm_node_rmmmmppppStage0CutData13 ++ (mmpm_node_rmmmmppppStage0CutData14)))))))))))))
  have hUpdates : chunks = mmpm_node_rmmmmppppStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmmmppppStage0CutBox14 = mmpm_node_rmmmmppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage0Input updates = some mmpm_node_rmmmmppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmmmppppStage0Cut1_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage0Cut2_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage0Cut3_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage0Cut4_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage0Cut5_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage0Cut6_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage0Cut7_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage0Cut8_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage0Cut9_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage0Cut10_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage0Cut11_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage0Cut12_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage0Cut13_checked (mmpm_node_rmmmmppppStage0Cut14_checked)))))))))))))))

theorem mmpm_node_rmmmmppppStage0Coordinate_checked :
    mmpm_node_rmmmmppppStage0.coordinate.check .mmpm mmpm_node_rmmmmppppStage0Input mmpm_node_rmmmmppppStage0Facts4 mmpm_node_rmmmmppppStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmmmppppStage0Factors_checked mmpm_node_rmmmmppppStage0Cuts_checked

theorem mmpm_node_rmmmmppppStage0_checked : mmpm_node_rmmmmppppStage0.check .mmpm mmpm_node_rmmmmppppStage0Input (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmmmppppStage0Signs_checked mmpm_node_rmmmmppppStage0Area_checked (mmpm_node_rmmmmppppStage0Records_eq ▸ mmpm_node_rmmmmppppStage0Coordinate_checked)

def mmpm_node_rmmmmppppStage1Input : Box := [((mkRat (475669) 1000000), (mkRat (853217) 1000000)), ((mkRat (418651) 1000000), (mkRat (853217) 1000000)), ((mkRat (108831) 1000000), (mkRat (3457) 15625)), ((mkRat (108831) 1000000), (mkRat (3457) 15625)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (7641) 50000), (mkRat (261543) 500000)), ((mkRat (376781) 1000000), (mkRat (7221) 10000)), ((mkRat (887583) 1000000), 1), ((mkRat (887583) 1000000), 1), ((mkRat (325159) 500000), (mkRat (895643) 1000000)), ((mkRat (50617) 100000), (mkRat (686929) 1000000)), ((mkRat (410721) 1000000), (mkRat (686929) 1000000)), ((mkRat (10266) 15625), (mkRat (895643) 1000000))]

def mmpm_node_rmmmmppppStage1Facts0 : List SFact := (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))

def mmpm_node_rmmmmppppStage1SignData1 : List SignStep := (mmpm_node_rmmmmppppStage1.signs.drop 0).take 8
def mmpm_node_rmmmmppppStage1Facts1 : List SFact := mmpm_node_rmmmmppppStage1SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmppppStage1Facts0
theorem mmpm_node_rmmmmppppStage1Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts0 mmpm_node_rmmmmppppStage1SignData1 = some mmpm_node_rmmmmppppStage1Facts1 := by
  decide +kernel

def mmpm_node_rmmmmppppStage1SignData2 : List SignStep := (mmpm_node_rmmmmppppStage1.signs.drop 8).take 8
def mmpm_node_rmmmmppppStage1Facts2 : List SFact := mmpm_node_rmmmmppppStage1SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmppppStage1Facts1
theorem mmpm_node_rmmmmppppStage1Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts1 mmpm_node_rmmmmppppStage1SignData2 = some mmpm_node_rmmmmppppStage1Facts2 := by
  decide +kernel

def mmpm_node_rmmmmppppStage1SignData3 : List SignStep := (mmpm_node_rmmmmppppStage1.signs.drop 16).take 8
def mmpm_node_rmmmmppppStage1Facts3 : List SFact := mmpm_node_rmmmmppppStage1SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmppppStage1Facts2
theorem mmpm_node_rmmmmppppStage1Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts2 mmpm_node_rmmmmppppStage1SignData3 = some mmpm_node_rmmmmppppStage1Facts3 := by
  decide +kernel

def mmpm_node_rmmmmppppStage1SignData4 : List SignStep := (mmpm_node_rmmmmppppStage1.signs.drop 24).take 3
def mmpm_node_rmmmmppppStage1Facts4 : List SFact := mmpm_node_rmmmmppppStage1SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmppppStage1Facts3
theorem mmpm_node_rmmmmppppStage1Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts3 mmpm_node_rmmmmppppStage1SignData4 = some mmpm_node_rmmmmppppStage1Facts4 := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Signs_checked :
    replaySigns .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts0 mmpm_node_rmmmmppppStage1.signs = some mmpm_node_rmmmmppppStage1Facts4 := by
  let chunks := mmpm_node_rmmmmppppStage1SignData1 ++ (mmpm_node_rmmmmppppStage1SignData2 ++ (mmpm_node_rmmmmppppStage1SignData3 ++ (mmpm_node_rmmmmppppStage1SignData4)))
  have hSteps : chunks = mmpm_node_rmmmmppppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts0 steps = some mmpm_node_rmmmmppppStage1Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmppppStage1Signs1_checked (replaySigns_compose mmpm_node_rmmmmppppStage1Signs2_checked (replaySigns_compose mmpm_node_rmmmmppppStage1Signs3_checked (mmpm_node_rmmmmppppStage1Signs4_checked))))

theorem mmpm_node_rmmmmppppStage1Seeds0_checked :
    (listSlice mmpm_node_rmmmmppppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Seeds1_checked :
    (listSlice mmpm_node_rmmmmppppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Seeds2_checked :
    (listSlice mmpm_node_rmmmmppppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Seeds3_checked :
    (listSlice mmpm_node_rmmmmppppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Seeds4_checked :
    (listSlice mmpm_node_rmmmmppppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Seeds5_checked :
    (listSlice mmpm_node_rmmmmppppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Seeds6_checked :
    (listSlice mmpm_node_rmmmmppppStage1.area.seeds (48,3)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Seeds_checked : mmpm_node_rmmmmppppStage1.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmppppStage1Seeds0_checked, mmpm_node_rmmmmppppStage1Seeds1_checked, mmpm_node_rmmmmppppStage1Seeds2_checked, mmpm_node_rmmmmppppStage1Seeds3_checked, mmpm_node_rmmmmppppStage1Seeds4_checked, mmpm_node_rmmmmppppStage1Seeds5_checked, mmpm_node_rmmmmppppStage1Seeds6_checked]

def mmpm_node_rmmmmppppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (475669) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (154668056371) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (232189776) 244140625))⟩,
    ⟨36, true, ((mkRat (4078894823) 15625000000))⟩,
    ⟨37, true, ((mkRat (133267) 200000))⟩,
    ⟨38, true, ((mkRat (4812668399) 15625000000))⟩,
    ⟨39, true, ((mkRat (7891286447) 15625000000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (7786505197) 15625000000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (2949571169) 15625000000))⟩,
    ⟨18, false, ((mkRat (764177833531) 1000000000000))⟩,
    ⟨19, false, ((mkRat (586099500593) 1000000000000))⟩,
    ⟨34, false, ((mkRat (988155813439) 1000000000000))⟩,
    ⟨37, false, ((mkRat (903403454527) 1000000000000))⟩,
    ⟨38, false, ((mkRat (308077120871) 500000000000))⟩,
    ⟨39, false, ((mkRat (850943822849) 1000000000000))⟩,
    ⟨47, false, ((mkRat (903403454527) 1000000000000))⟩,
    ⟨49, false, ((mkRat (9616006579) 15625000000))⟩,
    ⟨137, false, ((mkRat (891169) 1000000))⟩,
    ⟨138, false, ((mkRat (269907943417) 500000000000))⟩,
    ⟨139, false, ((mkRat (335982830251) 500000000000))⟩,
    ⟨147, false, ((mkRat (239750993733) 500000000000))⟩,
    ⟨347, false, ((mkRat (794182186561) 1000000000000))⟩,
    ⟨379, false, ((mkRat (525147177151) 1000000000000))⟩,
    ⟨478, false, ((mkRat (44008598727) 100000000000))⟩,
    ⟨368, false, ((mkRat (44227) 125000))⟩,
    ⟨348, false, ((mkRat (422183) 1000000))⟩,
    ⟨349, false, ((mkRat (422183) 1000000))⟩,
    ⟨16, true, ((mkRat (135241) 1000000))⟩,
    ⟨167, true, ((mkRat (27117) 200000))⟩,
    ⟨348, true, ((mkRat (34843) 250000))⟩,
    ⟨349, true, ((mkRat (17611) 100000))⟩,
    ⟨89, true, ((mkRat (1421) 8000))⟩,
    ⟨46, true, ((mkRat (31493) 250000))⟩,
    ⟨368, true, ((mkRat (152593) 1000000))⟩,
    ⟨68, true, ((mkRat (129029) 1000000))⟩,
    ⟨178, true, ((mkRat (169313) 1000000))⟩,
    ⟨89, true, ((mkRat (135333) 500000))⟩,
    ⟨18, true, ((mkRat (35727) 100000))⟩,
    ⟨47, true, ((mkRat (148329) 200000))⟩,
    ⟨37, true, ((mkRat (148329) 200000))⟩,
    ⟨49, true, ((mkRat (77993) 250000))⟩,
    ⟨138, true, ((mkRat (338593) 1000000))⟩,
    ⟨379, false, ((mkRat (525073) 1000000))⟩,
    ⟨147, true, ((mkRat (130809) 1000000))⟩,
    ⟨469, true, ((mkRat (3739) 31250))⟩,
    ⟨368, true, ((mkRat (83043) 500000))⟩,
    ⟨689, true, ((mkRat (2743) 25000))⟩,
    ⟨67, true, ((mkRat (13111) 100000))⟩,
    ⟨367, true, ((mkRat (215829) 500000))⟩,
    ⟨36, true, ((mkRat (307797) 1000000))⟩,
    ⟨38, true, ((mkRat (165711) 500000))⟩,
    ⟨16, true, ((mkRat (143499) 1000000))⟩,
    ⟨467, true, ((mkRat (126683) 500000))⟩,
    ⟨68, true, ((mkRat (68897) 500000))⟩,
    ⟨348, true, ((mkRat (2408) 15625))⟩,
    ⟨39, true, ((mkRat (137263) 250000))⟩,
    ⟨349, true, ((mkRat (7169) 40000))⟩,
    ⟨178, true, ((mkRat (180261) 1000000))⟩,
    ⟨48, true, ((mkRat (266389) 500000))⟩,
    ⟨18, true, ((mkRat (374293) 1000000))⟩,
    ⟨138, true, ((mkRat (176043) 500000))⟩,
    ⟨16, true, ((mkRat (2288) 15625))⟩,
    ⟨167, true, ((mkRat (75309) 500000))⟩,
    ⟨38, true, ((mkRat (342651) 1000000))⟩,
    ⟨348, true, ((mkRat (176109) 1000000))⟩,
    ⟨46, true, ((mkRat (65953) 500000))⟩,
    ⟨368, true, ((mkRat (185937) 1000000))⟩,
    ⟨68, true, ((mkRat (163857) 1000000))⟩,
    ⟨89, true, ((mkRat (57013) 200000))⟩,
    ⟨189, true, ((mkRat (129257) 1000000))⟩,
    ⟨18, true, ((mkRat (403289) 1000000))⟩,
    ⟨49, true, ((mkRat (172277) 500000))⟩,
    ⟨138, true, ((mkRat (371937) 1000000))⟩,
    ⟨469, true, ((mkRat (123613) 1000000))⟩,
    ⟨689, true, ((mkRat (27769) 250000))⟩,
    ⟨38, true, ((mkRat (359171) 1000000))⟩,
    ⟨478, false, ((mkRat (85977) 200000))⟩,
    ⟨16, true, ((mkRat (151427) 1000000))⟩,
    ⟨39, true, ((mkRat (569959) 1000000))⟩,
    ⟨349, true, ((mkRat (47059) 250000))⟩,
    ⟨18, true, ((mkRat (102071) 250000))⟩,
    ⟨49, true, ((mkRat (348519) 1000000))⟩,
    ⟨16, true, ((mkRat (4759) 31250))⟩,
    ⟨348, true, ((mkRat (5731) 31250))⟩,
    ⟨368, true, ((mkRat (194689) 1000000))⟩,
    ⟨68, true, ((mkRat (169557) 1000000))⟩,
    ⟨18, true, ((mkRat (82969) 200000))⟩,
    ⟨138, true, ((mkRat (380689) 1000000))⟩,
    ⟨469, true, ((mkRat (1939) 15625))⟩,
    ⟨38, true, ((mkRat (183227) 500000))⟩,
    ⟨478, false, ((mkRat (84417) 200000))⟩,
    ⟨16, true, ((mkRat (76709) 500000))⟩,
    ⟨39, true, ((mkRat (72241) 125000))⟩,
    ⟨349, true, ((mkRat (193319) 1000000))⟩,
    ⟨18, true, ((mkRat (16639) 40000))⟩,
    ⟨49, true, ((mkRat (174501) 500000))⟩,
    ⟨16, true, ((mkRat (153613) 1000000))⟩,
    ⟨348, true, ((mkRat (23399) 125000))⟩,
    ⟨368, true, ((mkRat (98671) 500000))⟩,
    ⟨68, true, ((mkRat (10673) 62500))⟩,
    ⟨18, true, ((mkRat (417381) 1000000))⟩,
    ⟨138, true, ((mkRat (191671) 500000))⟩,
    ⟨469, true, ((mkRat (24831) 200000))⟩,
    ⟨38, true, ((mkRat (184331) 500000))⟩,
    ⟨478, false, ((mkRat (419721) 1000000))⟩,
    ⟨16, true, ((mkRat (30771) 200000))⟩,
    ⟨39, true, ((mkRat (145087) 250000))⟩,
    ⟨349, true, ((mkRat (781) 4000))⟩,
    ⟨18, true, ((mkRat (417623) 1000000))⟩,
    ⟨49, true, ((mkRat (349061) 1000000))⟩,
    ⟨16, true, ((mkRat (153897) 1000000))⟩,
    ⟨348, true, ((mkRat (18853) 100000))⟩,
    ⟨368, true, ((mkRat (198147) 1000000))⟩,
    ⟨68, true, ((mkRat (34227) 200000))⟩,
    ⟨18, true, ((mkRat (26127) 62500))⟩,
    ⟨138, true, ((mkRat (384147) 1000000))⟩,
    ⟨469, true, ((mkRat (62081) 500000))⟩,
    ⟨38, true, ((mkRat (92333) 250000))⟩,
    ⟨478, false, ((mkRat (104751) 250000))⟩,
    ⟨16, true, ((mkRat (153967) 1000000))⟩,
    ⟨39, true, ((mkRat (581083) 1000000))⟩,
    ⟨349, true, ((mkRat (195881) 1000000))⟩,
    ⟨18, true, ((mkRat (209051) 500000))⟩,
    ⟨49, true, ((mkRat (87267) 250000))⟩,
    ⟨16, true, ((mkRat (153979) 1000000))⟩,
    ⟨348, true, ((mkRat (94479) 500000))⟩,
    ⟨368, true, ((mkRat (198391) 1000000))⟩,
    ⟨68, true, ((mkRat (171247) 1000000))⟩,
    ⟨18, true, ((mkRat (209113) 500000))⟩,
    ⟨138, true, ((mkRat (384391) 1000000))⟩,
    ⟨469, true, ((mkRat (124163) 1000000))⟩,
    ⟨367, true, ((mkRat (108763) 250000))⟩,
    ⟨38, true, ((mkRat (73907) 200000))⟩,
    ⟨478, false, ((mkRat (209393) 500000))⟩,
    ⟨16, true, ((mkRat (154001) 1000000))⟩,
    ⟨39, true, ((mkRat (290653) 500000))⟩,
    ⟨349, true, ((mkRat (98039) 500000))⟩,
    ⟨18, true, ((mkRat (52281) 125000))⟩,
    ⟨49, true, ((mkRat (349069) 1000000))⟩,
    ⟨16, true, ((mkRat (38501) 250000))⟩,
    ⟨348, true, ((mkRat (18909) 100000))⟩,
    ⟨368, true, ((mkRat (99233) 500000))⟩,
    ⟨68, true, ((mkRat (2141) 12500))⟩,
    ⟨18, true, ((mkRat (104571) 250000))⟩,
    ⟨138, true, ((mkRat (192233) 500000))⟩,
    ⟨38, true, ((mkRat (184799) 500000))⟩,
    ⟨478, false, ((mkRat (418719) 1000000))⟩,
    ⟨16, true, ((mkRat (154011) 1000000))⟩,
    ⟨39, true, ((mkRat (4651) 8000))⟩,
    ⟨349, true, ((mkRat (196139) 1000000))⟩,
    ⟨18, true, ((mkRat (418291) 1000000))⟩,
    ⟨16, true, ((mkRat (38503) 250000))⟩,
    ⟨348, true, ((mkRat (189131) 1000000))⟩,
    ⟨368, true, ((mkRat (24811) 125000))⟩,
    ⟨68, true, ((mkRat (171291) 1000000))⟩,
    ⟨18, true, ((mkRat (418303) 1000000))⟩,
    ⟨138, true, ((mkRat (48061) 125000))⟩,
    ⟨38, true, ((mkRat (23101) 62500))⟩,
    ⟨478, false, ((mkRat (4187) 10000))⟩,
    ⟨16, true, ((mkRat (77007) 500000))⟩,
    ⟨39, true, ((mkRat (116279) 200000))⟩,
    ⟨349, true, ((mkRat (196157) 1000000))⟩,
    ⟨348, true, ((mkRat (189143) 1000000))⟩,
    ⟨368, true, ((mkRat (39699) 200000))⟩,
    ⟨68, true, ((mkRat (85647) 500000))⟩,
    ⟨18, true, ((mkRat (104577) 250000))⟩,
    ⟨138, true, ((mkRat (76899) 200000))⟩,
    ⟨38, true, ((mkRat (184811) 500000))⟩,
    ⟨48, false, ((mkRat (838763) 1000000))⟩,
    ⟨478, false, ((mkRat (418693) 1000000))⟩,
    ⟨16, true, ((mkRat (30803) 200000))⟩,
    ⟨39, true, ((mkRat (290701) 500000))⟩,
    ⟨169, true, ((mkRat (52899) 500000))⟩,
    ⟨349, true, ((mkRat (196163) 1000000))⟩,
    ⟨19, true, ((mkRat (352813) 1000000))⟩,
    ⟨348, true, ((mkRat (189147) 1000000))⟩,
    ⟨349, true, ((mkRat (49041) 250000))⟩,
    ⟨368, true, ((mkRat (198497) 1000000))⟩,
    ⟨138, true, ((mkRat (384497) 1000000))⟩,
    ⟨38, true, ((mkRat (46203) 125000))⟩]
theorem mmpm_node_rmmmmppppStage1Records_eq : mmpm_node_rmmmmppppStage1Records = mmpm_node_rmmmmppppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmppppStage1Area0_checked :
    mmpm_node_rmmmmppppStage1.area.checkSlice .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Area1_checked :
    mmpm_node_rmmmmppppStage1.area.checkSlice .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Area2_checked :
    mmpm_node_rmmmmppppStage1.area.checkSlice .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Area3_checked :
    mmpm_node_rmmmmppppStage1.area.checkSlice .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Area4_checked :
    mmpm_node_rmmmmppppStage1.area.checkSlice .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Area5_checked :
    mmpm_node_rmmmmppppStage1.area.checkSlice .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Area6_checked :
    mmpm_node_rmmmmppppStage1.area.checkSlice .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Area7_checked :
    mmpm_node_rmmmmppppStage1.area.checkSlice .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Area8_checked :
    mmpm_node_rmmmmppppStage1.area.checkSlice .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Area9_checked :
    mmpm_node_rmmmmppppStage1.area.checkSlice .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Area10_checked :
    mmpm_node_rmmmmppppStage1.area.checkSlice .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Area11_checked :
    mmpm_node_rmmmmppppStage1.area.checkSlice .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Area12_checked :
    mmpm_node_rmmmmppppStage1.area.checkSlice .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Area_checked :
    mmpm_node_rmmmmppppStage1.area.check .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmppppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12)] mmpm_node_rmmmmppppStage1Records_eq (by decide +kernel) mmpm_node_rmmmmppppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmppppStage1Area0_checked, mmpm_node_rmmmmppppStage1Area1_checked, mmpm_node_rmmmmppppStage1Area2_checked, mmpm_node_rmmmmppppStage1Area3_checked, mmpm_node_rmmmmppppStage1Area4_checked, mmpm_node_rmmmmppppStage1Area5_checked, mmpm_node_rmmmmppppStage1Area6_checked, mmpm_node_rmmmmppppStage1Area7_checked, mmpm_node_rmmmmppppStage1Area8_checked, mmpm_node_rmmmmppppStage1Area9_checked, mmpm_node_rmmmmppppStage1Area10_checked, mmpm_node_rmmmmppppStage1Area11_checked, mmpm_node_rmmmmppppStage1Area12_checked]

theorem mmpm_node_rmmmmppppStage1Factors0_checked :
    (listSlice mmpm_node_rmmmmppppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Factors1_checked :
    (listSlice mmpm_node_rmmmmppppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Factors2_checked :
    (listSlice mmpm_node_rmmmmppppStage1.coordinate.factors (16,4)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Factors_checked : mmpm_node_rmmmmppppStage1.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmppppStage1Factors0_checked, mmpm_node_rmmmmppppStage1Factors1_checked, mmpm_node_rmmmmppppStage1Factors2_checked]

def mmpm_node_rmmmmppppStage1CutData1 : List Cut := (mmpm_node_rmmmmppppStage1.coordinate.updates.drop 0).take 5
def mmpm_node_rmmmmppppStage1CutBox1 : Box := [((mkRat (475669) 1000000), (mkRat (853217) 1000000)), ((mkRat (210171) 500000), (mkRat (853217) 1000000)), ((mkRat (108999) 1000000), (mkRat (221101) 1000000)), ((mkRat (108999) 1000000), (mkRat (221101) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (7641) 50000), (mkRat (261543) 500000)), ((mkRat (376781) 1000000), (mkRat (7221) 10000)), ((mkRat (887583) 1000000), 1), ((mkRat (887583) 1000000), 1), ((mkRat (325159) 500000), (mkRat (895643) 1000000)), ((mkRat (50617) 100000), (mkRat (686929) 1000000)), ((mkRat (410721) 1000000), (mkRat (686929) 1000000)), ((mkRat (10266) 15625), (mkRat (895643) 1000000))]
theorem mmpm_node_rmmmmppppStage1Cut1_checked : fastRefineBox (mmpm_node_rmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1CutData1 = some mmpm_node_rmmmmppppStage1CutBox1 := by
  decide +kernel

def mmpm_node_rmmmmppppStage1CutData2 : List Cut := (mmpm_node_rmmmmppppStage1.coordinate.updates.drop 5).take 5
def mmpm_node_rmmmmppppStage1CutBox2 : Box := [((mkRat (475669) 1000000), (mkRat (853217) 1000000)), ((mkRat (210171) 500000), (mkRat (853217) 1000000)), ((mkRat (108999) 1000000), (mkRat (221101) 1000000)), ((mkRat (108999) 1000000), (mkRat (221101) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (18051) 100000), (mkRat (511727) 1000000)), ((mkRat (376781) 1000000), (mkRat (715639) 1000000)), ((mkRat (443949) 500000), 1), ((mkRat (443949) 500000), 1), ((mkRat (325159) 500000), (mkRat (895643) 1000000)), ((mkRat (50617) 100000), (mkRat (686929) 1000000)), ((mkRat (410721) 1000000), (mkRat (686929) 1000000)), ((mkRat (10266) 15625), (mkRat (895643) 1000000))]
theorem mmpm_node_rmmmmppppStage1Cut2_checked : fastRefineBox (mmpm_node_rmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage1CutBox1 mmpm_node_rmmmmppppStage1CutData2 = some mmpm_node_rmmmmppppStage1CutBox2 := by
  decide +kernel

def mmpm_node_rmmmmppppStage1CutData3 : List Cut := (mmpm_node_rmmmmppppStage1.coordinate.updates.drop 10).take 5
def mmpm_node_rmmmmppppStage1CutBox3 : Box := [((mkRat (475669) 1000000), (mkRat (853217) 1000000)), ((mkRat (210171) 500000), (mkRat (853217) 1000000)), ((mkRat (108999) 1000000), (mkRat (221101) 1000000)), ((mkRat (108999) 1000000), (mkRat (221101) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (18051) 100000), (mkRat (511727) 1000000)), ((mkRat (376781) 1000000), (mkRat (715639) 1000000)), ((mkRat (443949) 500000), 1), ((mkRat (443949) 500000), 1), ((mkRat (325159) 500000), (mkRat (111953) 125000)), ((mkRat (50617) 100000), (mkRat (68687) 100000)), ((mkRat (6774) 15625), (mkRat (68687) 100000)), ((mkRat (10266) 15625), (mkRat (111953) 125000))]
theorem mmpm_node_rmmmmppppStage1Cut3_checked : fastRefineBox (mmpm_node_rmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage1CutBox2 mmpm_node_rmmmmppppStage1CutData3 = some mmpm_node_rmmmmppppStage1CutBox3 := by
  decide +kernel

def mmpm_node_rmmmmppppStage1CutData4 : List Cut := (mmpm_node_rmmmmppppStage1.coordinate.updates.drop 15).take 5
def mmpm_node_rmmmmppppStage1CutBox4 : Box := [((mkRat (513653) 1000000), (mkRat (853001) 1000000)), ((mkRat (210171) 500000), (mkRat (853217) 1000000)), ((mkRat (108999) 1000000), (mkRat (221101) 1000000)), ((mkRat (108999) 1000000), (mkRat (221101) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (18051) 100000), (mkRat (511727) 1000000)), ((mkRat (19979) 50000), (mkRat (715639) 1000000)), ((mkRat (443949) 500000), 1), ((mkRat (443949) 500000), 1), ((mkRat (325159) 500000), (mkRat (111953) 125000)), ((mkRat (133933) 250000), (mkRat (68687) 100000)), ((mkRat (6774) 15625), (mkRat (68687) 100000)), ((mkRat (668661) 1000000), (mkRat (111953) 125000))]
theorem mmpm_node_rmmmmppppStage1Cut4_checked : fastRefineBox (mmpm_node_rmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage1CutBox3 mmpm_node_rmmmmppppStage1CutData4 = some mmpm_node_rmmmmppppStage1CutBox4 := by
  decide +kernel

def mmpm_node_rmmmmppppStage1CutData5 : List Cut := (mmpm_node_rmmmmppppStage1.coordinate.updates.drop 20).take 5
def mmpm_node_rmmmmppppStage1CutBox5 : Box := [((mkRat (513653) 1000000), (mkRat (853001) 1000000)), ((mkRat (210311) 500000), (mkRat (853001) 1000000)), ((mkRat (54513) 500000), (mkRat (221101) 1000000)), ((mkRat (108999) 1000000), (mkRat (221101) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (18051) 100000), (mkRat (511727) 1000000)), ((mkRat (19979) 50000), (mkRat (715639) 1000000)), ((mkRat (443949) 500000), 1), ((mkRat (443949) 500000), 1), ((mkRat (672783) 1000000), (mkRat (111953) 125000)), ((mkRat (133933) 250000), (mkRat (68687) 100000)), ((mkRat (6774) 15625), (mkRat (68687) 100000)), ((mkRat (680499) 1000000), (mkRat (111953) 125000))]
theorem mmpm_node_rmmmmppppStage1Cut5_checked : fastRefineBox (mmpm_node_rmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage1CutBox4 mmpm_node_rmmmmppppStage1CutData5 = some mmpm_node_rmmmmppppStage1CutBox5 := by
  decide +kernel

def mmpm_node_rmmmmppppStage1CutData6 : List Cut := (mmpm_node_rmmmmppppStage1.coordinate.updates.drop 25).take 5
def mmpm_node_rmmmmppppStage1CutBox6 : Box := [((mkRat (513653) 1000000), (mkRat (853001) 1000000)), ((mkRat (210311) 500000), (mkRat (853001) 1000000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (18051) 100000), (mkRat (511727) 1000000)), ((mkRat (19979) 50000), (mkRat (715639) 1000000)), ((mkRat (221987) 250000), 1), ((mkRat (221987) 250000), 1), ((mkRat (672783) 1000000), (mkRat (111953) 125000)), ((mkRat (133933) 250000), (mkRat (68687) 100000)), ((mkRat (6774) 15625), (mkRat (68687) 100000)), ((mkRat (680499) 1000000), (mkRat (111953) 125000))]
theorem mmpm_node_rmmmmppppStage1Cut6_checked : fastRefineBox (mmpm_node_rmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage1CutBox5 mmpm_node_rmmmmppppStage1CutData6 = some mmpm_node_rmmmmppppStage1CutBox6 := by
  decide +kernel

def mmpm_node_rmmmmppppStage1CutData7 : List Cut := (mmpm_node_rmmmmppppStage1.coordinate.updates.drop 30).take 5
def mmpm_node_rmmmmppppStage1CutBox7 : Box := [((mkRat (513653) 1000000), (mkRat (853001) 1000000)), ((mkRat (210311) 500000), (mkRat (853001) 1000000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (45139) 250000), (mkRat (15991) 31250)), ((mkRat (19979) 50000), (mkRat (715639) 1000000)), ((mkRat (221987) 250000), 1), ((mkRat (221987) 250000), 1), ((mkRat (672783) 1000000), (mkRat (111953) 125000)), ((mkRat (133933) 250000), (mkRat (34343) 50000)), ((mkRat (43357) 100000), (mkRat (34343) 50000)), ((mkRat (680499) 1000000), (mkRat (111953) 125000))]
theorem mmpm_node_rmmmmppppStage1Cut7_checked : fastRefineBox (mmpm_node_rmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage1CutBox6 mmpm_node_rmmmmppppStage1CutData7 = some mmpm_node_rmmmmppppStage1CutBox7 := by
  decide +kernel

def mmpm_node_rmmmmppppStage1CutData8 : List Cut := (mmpm_node_rmmmmppppStage1.coordinate.updates.drop 35).take 5
def mmpm_node_rmmmmppppStage1CutBox8 : Box := [((mkRat (513653) 1000000), (mkRat (426483) 500000)), ((mkRat (210311) 500000), (mkRat (853001) 1000000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (45139) 250000), (mkRat (15991) 31250)), ((mkRat (999) 2500), (mkRat (715639) 1000000)), ((mkRat (221987) 250000), 1), ((mkRat (221987) 250000), 1), ((mkRat (672783) 1000000), (mkRat (111953) 125000)), ((mkRat (133939) 250000), (mkRat (34343) 50000)), ((mkRat (109021) 250000), (mkRat (34343) 50000)), ((mkRat (689103) 1000000), (mkRat (111953) 125000))]
theorem mmpm_node_rmmmmppppStage1Cut8_checked : fastRefineBox (mmpm_node_rmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage1CutBox7 mmpm_node_rmmmmppppStage1CutData8 = some mmpm_node_rmmmmppppStage1CutBox8 := by
  decide +kernel

def mmpm_node_rmmmmppppStage1CutData9 : List Cut := (mmpm_node_rmmmmppppStage1.coordinate.updates.drop 40).take 5
def mmpm_node_rmmmmppppStage1CutBox9 : Box := [((mkRat (513653) 1000000), (mkRat (426483) 500000)), ((mkRat (210333) 500000), (mkRat (426483) 500000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (45139) 250000), (mkRat (15991) 31250)), ((mkRat (999) 2500), (mkRat (715639) 1000000)), ((mkRat (221987) 250000), 1), ((mkRat (221987) 250000), 1), ((mkRat (336407) 500000), (mkRat (111953) 125000)), ((mkRat (133939) 250000), (mkRat (34343) 50000)), ((mkRat (109027) 250000), (mkRat (34343) 50000)), ((mkRat (137829) 200000), (mkRat (111953) 125000))]
theorem mmpm_node_rmmmmppppStage1Cut9_checked : fastRefineBox (mmpm_node_rmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage1CutBox8 mmpm_node_rmmmmppppStage1CutData9 = some mmpm_node_rmmmmppppStage1CutBox9 := by
  decide +kernel

theorem mmpm_node_rmmmmppppStage1Cuts_checked :
    fastRefineBox (mmpm_node_rmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1.coordinate.updates = some mmpm_node_rmmmmppppStage1.coordinate.final := by
  let chunks := mmpm_node_rmmmmppppStage1CutData1 ++ (mmpm_node_rmmmmppppStage1CutData2 ++ (mmpm_node_rmmmmppppStage1CutData3 ++ (mmpm_node_rmmmmppppStage1CutData4 ++ (mmpm_node_rmmmmppppStage1CutData5 ++ (mmpm_node_rmmmmppppStage1CutData6 ++ (mmpm_node_rmmmmppppStage1CutData7 ++ (mmpm_node_rmmmmppppStage1CutData8 ++ (mmpm_node_rmmmmppppStage1CutData9))))))))
  have hUpdates : chunks = mmpm_node_rmmmmppppStage1.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmmmppppStage1CutBox9 = mmpm_node_rmmmmppppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage1Input updates = some mmpm_node_rmmmmppppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmppppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmmmppppStage1Cut1_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage1Cut2_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage1Cut3_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage1Cut4_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage1Cut5_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage1Cut6_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage1Cut7_checked (fastRefineBox_compose mmpm_node_rmmmmppppStage1Cut8_checked (mmpm_node_rmmmmppppStage1Cut9_checked))))))))))

theorem mmpm_node_rmmmmppppStage1Coordinate_checked :
    mmpm_node_rmmmmppppStage1.coordinate.check .mmpm mmpm_node_rmmmmppppStage1Input mmpm_node_rmmmmppppStage1Facts4 mmpm_node_rmmmmppppStage1Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmmmppppStage1Factors_checked mmpm_node_rmmmmppppStage1Cuts_checked

theorem mmpm_node_rmmmmppppStage1_checked : mmpm_node_rmmmmppppStage1.check .mmpm mmpm_node_rmmmmppppStage1Input (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmmmppppStage1Signs_checked mmpm_node_rmmmmppppStage1Area_checked (mmpm_node_rmmmmppppStage1Records_eq ▸ mmpm_node_rmmmmppppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
