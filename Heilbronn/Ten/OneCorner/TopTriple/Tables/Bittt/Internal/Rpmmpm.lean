module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmmpm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (16795979453) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3360340687) 45350000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 3, 5, 6⟩ ((0, 3, 6), true),
    .plucker ⟨4, 1, 2, 5, 6⟩ ((2, 4, 6), true),
    .plucker ⟨5, 1, 4, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 1, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 1, 4, 6, 9⟩ ((5, 6, 9), false),
    .plucker ⟨6, 2, 3, 4, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 4, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 2, 3, 4, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (22557383) 28343750))),
    (.cap (1, 4, 7) false .box, ((mkRat (709690549) 1000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 5, 18, 2, 29], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [19, 0, 13, 5, 31], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [9, 6, 11, 2, 10, 5, 25], ⟨areaIndex (2, 4, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [2, 22, 35, 8, 5, 17, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [18, 5, 30], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 6, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (71071) 250000))⟩⟩,
    ⟨.relation (.quad (0, 2, 4, 1) [5, 6] false), [26], ⟨areaIndex (0, 2, 4), true, ((mkRat (170789) 500000))⟩⟩,
    ⟨.relation (.contact 0), [41], ⟨areaIndex (0, 1, 3), true, ((mkRat (170789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [24, 10, 3, 1, 5, 36, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (38401) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [27, 37, 7, 3, 39, 15, 18], ⟨areaIndex (3, 5, 7), true, ((mkRat (59129) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 3, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 3) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 7) true .box), ((mkRat (19729) 25000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (22557383) 28343750))⟩⟩) ⟨areaIndex (3, 4, 7), areaIndex (1, 4, 7), areaIndex (1, 3, 7), (mkRat (20164) 15625)⟩, [18, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (125567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [19, 11, 43, 13, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (133699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [24, 10, 3, 1, 5, 46, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (192743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [19, 11, 47, 13, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (26759) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [24, 10, 3, 1, 5, 48, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (12047) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [28, 49, 7, 6, 26, 32], ⟨areaIndex (1, 4, 5), false, ((mkRat (128939) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [50, 22, 14, 12, 45, 18, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (57) 400))⟩⟩]⟩,
   ⟨[⟨.endpoint 41 (0, 2, 4) true, [((mkRat (-170789) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 42 (0, 1, 3) false, [((mkRat (-170789) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 4 (0, 2, 6) true, [((mkRat (-279) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 51 (3, 6, 7) false, [((mkRat (-57) 400), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 21 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 23 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 20 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 8 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 6 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 37 (2, 4, 5) true, [((mkRat (-129833) 1000000), []), (1, [1]), (-1, [1, 5]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 40 (0, 3, 6) true, [((mkRat (-71071) 250000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 16 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 10 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩],
    [⟨0, 1, true, ((mkRat (170789) 500000))⟩,
    ⟨1, 0, true, ((mkRat (170789) 500000))⟩,
    ⟨2, 7, true, ((mkRat (279) 1000))⟩,
    ⟨3, 6, false, ((mkRat (819429) 1000000))⟩,
    ⟨4, 12, false, ((mkRat (8989) 10000))⟩,
    ⟨5, 13, false, ((mkRat (449457) 500000))⟩,
    ⟨6, 12, true, ((mkRat (296621) 1000000))⟩,
    ⟨6, 13, true, ((mkRat (59327) 200000))⟩,
    ⟨7, 4, true, ((mkRat (112071) 1000000))⟩,
    ⟨8, 5, true, ((mkRat (51711) 500000))⟩,
    ⟨9, 4, false, ((mkRat (161673) 200000))⟩,
    ⟨10, 7, true, ((mkRat (292933) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (14639) 20000))⟩,
    ⟨12, 4, false, ((mkRat (401789) 500000))⟩,
    ⟨12, 5, false, ((mkRat (794929) 1000000))⟩,
    ⟨4, 12, false, ((mkRat (893611) 1000000))⟩,
    ⟨5, 13, false, ((mkRat (893621) 1000000))⟩,
    ⟨6, 12, true, ((mkRat (150957) 500000))⟩,
    ⟨6, 13, true, ((mkRat (75481) 250000))⟩,
    ⟨7, 4, true, ((mkRat (5657) 50000))⟩,
    ⟨8, 5, true, ((mkRat (51761) 500000))⟩,
    ⟨12, 4, false, ((mkRat (401739) 500000))⟩,
    ⟨12, 5, false, ((mkRat (39693) 50000))⟩,
    ⟨4, 12, false, ((mkRat (444619) 500000))⟩,
    ⟨5, 13, false, ((mkRat (177849) 200000))⟩,
    ⟨6, 12, true, ((mkRat (30629) 100000))⟩,
    ⟨6, 13, true, ((mkRat (306297) 1000000))⟩,
    ⟨7, 4, true, ((mkRat (2263) 20000))⟩],
    [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (39693) 50000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (30629) 100000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (177849) 200000))]⟩⟩

def bittt_node_rpmmpmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (1835739) 1133750000)),
    .box (0, 3, 9) true ((mkRat (1461154189) 28343750000)),
    .box (0, 4, 9) false ((mkRat (2338291901) 45350000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨4, 1, 2, 5, 6⟩ ((2, 4, 6), true),
    .plucker ⟨5, 1, 4, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 1, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 1, 4, 6, 9⟩ ((5, 6, 9), false),
    .plucker ⟨6, 2, 3, 4, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 4, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 2, 3, 4, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000)))], #[]⟩,
   ⟨[⟨.endpoint 0 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 2 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 3 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 1 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩],
    [⟨0, 5, false, ((mkRat (15877) 20000))⟩,
    ⟨1, 12, false, ((mkRat (442811) 500000))⟩,
    ⟨2, 13, false, ((mkRat (885627) 1000000))⟩,
    ⟨3, 12, true, ((mkRat (77477) 250000))⟩,
    ⟨3, 13, true, ((mkRat (309913) 1000000))⟩,
    ⟨1, 12, false, ((mkRat (110329) 125000))⟩,
    ⟨2, 13, false, ((mkRat (176527) 200000))⟩,
    ⟨3, 12, true, ((mkRat (3129) 10000))⟩,
    ⟨3, 13, true, ((mkRat (312903) 1000000))⟩,
    ⟨1, 12, false, ((mkRat (441077) 500000))⟩,
    ⟨2, 13, false, ((mkRat (882153) 1000000))⟩,
    ⟨3, 12, true, ((mkRat (156691) 500000))⟩,
    ⟨3, 13, true, ((mkRat (313381) 1000000))⟩],
    [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rpmmpmStage0Input : Box := [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]

def bittt_node_rpmmpmStage0Facts0 : List SFact := (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))

def bittt_node_rpmmpmStage0SignData1 : List SignStep := (bittt_node_rpmmpmStage0.signs.drop 0).take 8
def bittt_node_rpmmpmStage0Facts1 : List SFact := bittt_node_rpmmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmStage0Facts0
theorem bittt_node_rpmmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts0 bittt_node_rpmmpmStage0SignData1 = some bittt_node_rpmmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmStage0SignData2 : List SignStep := (bittt_node_rpmmpmStage0.signs.drop 8).take 8
def bittt_node_rpmmpmStage0Facts2 : List SFact := bittt_node_rpmmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmStage0Facts1
theorem bittt_node_rpmmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts1 bittt_node_rpmmpmStage0SignData2 = some bittt_node_rpmmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmStage0SignData3 : List SignStep := (bittt_node_rpmmpmStage0.signs.drop 16).take 8
def bittt_node_rpmmpmStage0Facts3 : List SFact := bittt_node_rpmmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmStage0Facts2
theorem bittt_node_rpmmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts2 bittt_node_rpmmpmStage0SignData3 = some bittt_node_rpmmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmStage0SignData4 : List SignStep := (bittt_node_rpmmpmStage0.signs.drop 24).take 8
def bittt_node_rpmmpmStage0Facts4 : List SFact := bittt_node_rpmmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmStage0Facts3
theorem bittt_node_rpmmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts3 bittt_node_rpmmpmStage0SignData4 = some bittt_node_rpmmpmStage0Facts4 := by
  decide +kernel

theorem bittt_node_rpmmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts0 bittt_node_rpmmpmStage0.signs = some bittt_node_rpmmpmStage0Facts4 := by
  let chunks := bittt_node_rpmmpmStage0SignData1 ++ (bittt_node_rpmmpmStage0SignData2 ++ (bittt_node_rpmmpmStage0SignData3 ++ (bittt_node_rpmmpmStage0SignData4)))
  have hSteps : chunks = bittt_node_rpmmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts0 steps = some bittt_node_rpmmpmStage0Facts4)
    hSteps (replaySigns_compose bittt_node_rpmmpmStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmStage0Signs3_checked (bittt_node_rpmmpmStage0Signs4_checked))))

theorem bittt_node_rpmmpmStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmStage0.area.seeds (32,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmStage0Seeds_checked : bittt_node_rpmmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmStage0Seeds0_checked, bittt_node_rpmmpmStage0Seeds1_checked, bittt_node_rpmmpmStage0Seeds2_checked, bittt_node_rpmmpmStage0Seeds3_checked, bittt_node_rpmmpmStage0Seeds4_checked]

def bittt_node_rpmmpmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨134, false, ((mkRat (22557383) 28343750))⟩,
    ⟨147, false, ((mkRat (709690549) 1000000000))⟩,
    ⟨458, false, ((mkRat (357881339) 500000000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨245, true, ((mkRat (129833) 1000000))⟩,
    ⟨356, true, ((mkRat (24571) 250000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨36, true, ((mkRat (71071) 250000))⟩,
    ⟨24, true, ((mkRat (170789) 500000))⟩,
    ⟨13, true, ((mkRat (170789) 500000))⟩,
    ⟨345, true, ((mkRat (38401) 200000))⟩,
    ⟨357, true, ((mkRat (59129) 500000))⟩,
    ⟨137, true, ((mkRat (125567) 1000000))⟩,
    ⟨134, true, ((mkRat (133699) 1000000))⟩,
    ⟨345, true, ((mkRat (192743) 1000000))⟩,
    ⟨134, true, ((mkRat (26759) 200000))⟩,
    ⟨345, true, ((mkRat (12047) 62500))⟩,
    ⟨145, false, ((mkRat (128939) 200000))⟩,
    ⟨367, true, ((mkRat (57) 400))⟩]
theorem bittt_node_rpmmpmStage0Records_eq : bittt_node_rpmmpmStage0Records = bittt_node_rpmmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmStage0Area0_checked :
    bittt_node_rpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts4 bittt_node_rpmmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmStage0Area1_checked :
    bittt_node_rpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts4 bittt_node_rpmmpmStage0Records (12,5) = true := by
  decide +kernel

theorem bittt_node_rpmmpmStage0Area_checked :
    bittt_node_rpmmpmStage0.area.check .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmStage0Records [(0, 12), (12, 5)] bittt_node_rpmmpmStage0Records_eq (by decide +kernel) bittt_node_rpmmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmStage0Area0_checked, bittt_node_rpmmpmStage0Area1_checked]

theorem bittt_node_rpmmpmStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts4 bittt_node_rpmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmStage0.coordinate.factors (8,5)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts4 bittt_node_rpmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmStage0Factors_checked : bittt_node_rpmmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts4 bittt_node_rpmmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmStage0Factors0_checked, bittt_node_rpmmpmStage0Factors1_checked]

def bittt_node_rpmmpmStage0CutData1 : List Cut := (bittt_node_rpmmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmStage0CutBox1 : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (819429) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (8989) 10000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rpmmpmStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0CutData1 = some bittt_node_rpmmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmStage0CutData2 : List Cut := (bittt_node_rpmmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmStage0CutBox2 : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (112071) 1000000), (mkRat (407) 500)), ((mkRat (51711) 500000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (819429) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (296621) 1000000), (mkRat (8989) 10000)), ((mkRat (59327) 200000), (mkRat (449457) 500000))]
theorem bittt_node_rpmmpmStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmStage0CutBox1 bittt_node_rpmmpmStage0CutData2 = some bittt_node_rpmmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmStage0CutData3 : List Cut := (bittt_node_rpmmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmStage0CutBox3 : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (112071) 1000000), (mkRat (401789) 500000)), ((mkRat (51711) 500000), (mkRat (794929) 1000000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (296621) 1000000), (mkRat (8989) 10000)), ((mkRat (59327) 200000), (mkRat (449457) 500000))]
theorem bittt_node_rpmmpmStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmStage0CutBox2 bittt_node_rpmmpmStage0CutData3 = some bittt_node_rpmmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmStage0CutData4 : List Cut := (bittt_node_rpmmpmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmStage0CutBox4 : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (5657) 50000), (mkRat (401789) 500000)), ((mkRat (51711) 500000), (mkRat (794929) 1000000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (150957) 500000), (mkRat (893611) 1000000)), ((mkRat (75481) 250000), (mkRat (893621) 1000000))]
theorem bittt_node_rpmmpmStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmStage0CutBox3 bittt_node_rpmmpmStage0CutData4 = some bittt_node_rpmmpmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmStage0CutData5 : List Cut := (bittt_node_rpmmpmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmStage0CutBox5 : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (5657) 50000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (39693) 50000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (150957) 500000), (mkRat (444619) 500000)), ((mkRat (75481) 250000), (mkRat (177849) 200000))]
theorem bittt_node_rpmmpmStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmStage0CutBox4 bittt_node_rpmmpmStage0CutData5 = some bittt_node_rpmmpmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmStage0CutData6 : List Cut := (bittt_node_rpmmpmStage0.coordinate.updates.drop 25).take 3
def bittt_node_rpmmpmStage0CutBox6 : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (39693) 50000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (30629) 100000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (177849) 200000))]
theorem bittt_node_rpmmpmStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmStage0CutBox5 bittt_node_rpmmpmStage0CutData6 = some bittt_node_rpmmpmStage0CutBox6 := by
  decide +kernel

theorem bittt_node_rpmmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0.coordinate.updates = some bittt_node_rpmmpmStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmStage0CutData1 ++ (bittt_node_rpmmpmStage0CutData2 ++ (bittt_node_rpmmpmStage0CutData3 ++ (bittt_node_rpmmpmStage0CutData4 ++ (bittt_node_rpmmpmStage0CutData5 ++ (bittt_node_rpmmpmStage0CutData6)))))
  have hUpdates : chunks = bittt_node_rpmmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmStage0CutBox6 = bittt_node_rpmmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmStage0Input updates = some bittt_node_rpmmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmStage0Cut5_checked (bittt_node_rpmmpmStage0Cut6_checked)))))))

theorem bittt_node_rpmmpmStage0Coordinate_checked :
    bittt_node_rpmmpmStage0.coordinate.check .bittt bittt_node_rpmmpmStage0Input bittt_node_rpmmpmStage0Facts4 bittt_node_rpmmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmStage0Factors_checked bittt_node_rpmmpmStage0Cuts_checked

theorem bittt_node_rpmmpmStage0_checked : bittt_node_rpmmpmStage0.check .bittt bittt_node_rpmmpmStage0Input (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmStage0Signs_checked bittt_node_rpmmpmStage0Area_checked (bittt_node_rpmmpmStage0Records_eq ▸ bittt_node_rpmmpmStage0Coordinate_checked)

def bittt_node_rpmmpmStage1Input : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (39693) 50000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (30629) 100000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (177849) 200000))]

def bittt_node_rpmmpmStage1Facts0 : List SFact := (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))

def bittt_node_rpmmpmStage1SignData1 : List SignStep := (bittt_node_rpmmpmStage1.signs.drop 0).take 8
def bittt_node_rpmmpmStage1Facts1 : List SFact := bittt_node_rpmmpmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmStage1Facts0
theorem bittt_node_rpmmpmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmStage1Input bittt_node_rpmmpmStage1Facts0 bittt_node_rpmmpmStage1SignData1 = some bittt_node_rpmmpmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmmpmStage1SignData2 : List SignStep := (bittt_node_rpmmpmStage1.signs.drop 8).take 8
def bittt_node_rpmmpmStage1Facts2 : List SFact := bittt_node_rpmmpmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmStage1Facts1
theorem bittt_node_rpmmpmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmStage1Input bittt_node_rpmmpmStage1Facts1 bittt_node_rpmmpmStage1SignData2 = some bittt_node_rpmmpmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmmpmStage1SignData3 : List SignStep := (bittt_node_rpmmpmStage1.signs.drop 16).take 8
def bittt_node_rpmmpmStage1Facts3 : List SFact := bittt_node_rpmmpmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmStage1Facts2
theorem bittt_node_rpmmpmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmStage1Input bittt_node_rpmmpmStage1Facts2 bittt_node_rpmmpmStage1SignData3 = some bittt_node_rpmmpmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmmpmStage1SignData4 : List SignStep := (bittt_node_rpmmpmStage1.signs.drop 24).take 8
def bittt_node_rpmmpmStage1Facts4 : List SFact := bittt_node_rpmmpmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmStage1Facts3
theorem bittt_node_rpmmpmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmStage1Input bittt_node_rpmmpmStage1Facts3 bittt_node_rpmmpmStage1SignData4 = some bittt_node_rpmmpmStage1Facts4 := by
  decide +kernel

theorem bittt_node_rpmmpmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmStage1Input bittt_node_rpmmpmStage1Facts0 bittt_node_rpmmpmStage1.signs = some bittt_node_rpmmpmStage1Facts4 := by
  let chunks := bittt_node_rpmmpmStage1SignData1 ++ (bittt_node_rpmmpmStage1SignData2 ++ (bittt_node_rpmmpmStage1SignData3 ++ (bittt_node_rpmmpmStage1SignData4)))
  have hSteps : chunks = bittt_node_rpmmpmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmStage1Input bittt_node_rpmmpmStage1Facts0 steps = some bittt_node_rpmmpmStage1Facts4)
    hSteps (replaySigns_compose bittt_node_rpmmpmStage1Signs1_checked (replaySigns_compose bittt_node_rpmmpmStage1Signs2_checked (replaySigns_compose bittt_node_rpmmpmStage1Signs3_checked (bittt_node_rpmmpmStage1Signs4_checked))))

theorem bittt_node_rpmmpmStage1Area_checked : bittt_node_rpmmpmStage1.area.check .bittt bittt_node_rpmmpmStage1Input bittt_node_rpmmpmStage1Facts4 = true := by
  decide +kernel

theorem bittt_node_rpmmpmStage1Factors0_checked :
    (listSlice bittt_node_rpmmpmStage1.coordinate.factors (0,4)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmStage1Input bittt_node_rpmmpmStage1Facts4 bittt_node_rpmmpmStage1.area.records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmStage1Factors_checked : bittt_node_rpmmpmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmStage1Input bittt_node_rpmmpmStage1Facts4 bittt_node_rpmmpmStage1.area.records) = true := by
  apply list_all_of_slices [(0, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmStage1Factors0_checked]

def bittt_node_rpmmpmStage1CutData1 : List Cut := (bittt_node_rpmmpmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmStage1CutBox1 : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (77477) 250000), (mkRat (442811) 500000)), ((mkRat (309913) 1000000), (mkRat (885627) 1000000))]
theorem bittt_node_rpmmpmStage1Cut1_checked : fastRefineBox (bittt_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmStage1Input bittt_node_rpmmpmStage1CutData1 = some bittt_node_rpmmpmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmStage1CutData2 : List Cut := (bittt_node_rpmmpmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmStage1CutBox2 : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (3129) 10000), (mkRat (441077) 500000)), ((mkRat (312903) 1000000), (mkRat (176527) 200000))]
theorem bittt_node_rpmmpmStage1Cut2_checked : fastRefineBox (bittt_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmStage1CutBox1 bittt_node_rpmmpmStage1CutData2 = some bittt_node_rpmmpmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmStage1CutData3 : List Cut := (bittt_node_rpmmpmStage1.coordinate.updates.drop 10).take 3
def bittt_node_rpmmpmStage1CutBox3 : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmStage1Cut3_checked : fastRefineBox (bittt_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmStage1CutBox2 bittt_node_rpmmpmStage1CutData3 = some bittt_node_rpmmpmStage1CutBox3 := by
  decide +kernel

theorem bittt_node_rpmmpmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmStage1Input bittt_node_rpmmpmStage1.coordinate.updates = some bittt_node_rpmmpmStage1.coordinate.final := by
  let chunks := bittt_node_rpmmpmStage1CutData1 ++ (bittt_node_rpmmpmStage1CutData2 ++ (bittt_node_rpmmpmStage1CutData3))
  have hUpdates : chunks = bittt_node_rpmmpmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmStage1CutBox3 = bittt_node_rpmmpmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmStage1Input updates = some bittt_node_rpmmpmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmStage1Cut2_checked (bittt_node_rpmmpmStage1Cut3_checked))))

theorem bittt_node_rpmmpmStage1Coordinate_checked :
    bittt_node_rpmmpmStage1.coordinate.check .bittt bittt_node_rpmmpmStage1Input bittt_node_rpmmpmStage1Facts4 bittt_node_rpmmpmStage1.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmStage1Factors_checked bittt_node_rpmmpmStage1Cuts_checked

theorem bittt_node_rpmmpmStage1_checked : bittt_node_rpmmpmStage1.check .bittt bittt_node_rpmmpmStage1Input (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmStage1Signs_checked bittt_node_rpmmpmStage1Area_checked (bittt_node_rpmmpmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
