module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmmpmppp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmpppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (1835739) 1133750000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 4, ((2, 4, 6), true)⟩ 8 4 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 7), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 0, ((0, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨0, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨5, 0, 4, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [6], ((mkRat (279) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (5631180741) 22675000000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (652932303) 1000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (652932303) 1000000000)))], #[⟨.relation (.fan (0, 1, 4) 6), [31, 14, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 9, 5, 8, 34], ⟨areaIndex (0, 4, 5), true, ((mkRat (122311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [21, 0, 15, 4, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (94293) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [10, 5, 13, 2, 11, 4, 30], ⟨areaIndex (2, 4, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [20, 4, 34], ⟨areaIndex (0, 4, 7), true, ((mkRat (4547) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 3, true⟩, [31, 14, 7, 1, 30, 33], ⟨areaIndex (0, 3, 6), false, ((mkRat (766901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [31, 14, 7, 1, 4, 40], ⟨areaIndex (3, 4, 6), true, ((mkRat (118629) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [32, 41, 39, 3, 6, 18, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (67223) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [34, 45, 9, 5, 4, 42], ⟨areaIndex (0, 4, 5), true, ((mkRat (63557) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 4, 6, false⟩, [34, 45, 9, 5, 7, 44, 26], ⟨areaIndex (4, 5, 6), true, ((mkRat (109241) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 3, 0, 1, 4), false, ((mkRat (66) 125), (mkRat (73) 125), (mkRat (66) 125)), ⟨.seed (.cost (0, 3, 7) true [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.floor (0, 1, 3) false), ((mkRat (170789) 500000))⟩, ⟨.seed (.cost (0, 1, 4) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 7) true .box), ((mkRat (19729) 25000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (85989841211) 113375000000))⟩⟩) ⟨areaIndex (3, 4, 7), areaIndex (1, 4, 7), areaIndex (1, 3, 7), (mkRat (1681) 625)⟩, [20, 36], ⟨areaIndex (1, 3, 7), true, ((mkRat (211269) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 4, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (73) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (170789) 500000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 4, 8) false .box), ((mkRat (394577) 500000))⟩, ⟨.seed (.cost (2, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (85989841211) 113375000000))⟩⟩) ⟨areaIndex (3, 4, 8), areaIndex (2, 3, 8), areaIndex (2, 4, 8), (mkRat (22201) 15625)⟩, [21, 37], ⟨areaIndex (2, 4, 8), true, ((mkRat (15079) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [45, 5, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (160223) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [47, 14, 16], ⟨areaIndex (1, 4, 5), true, ((mkRat (295241) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [4, 19, 44, 3, 7, 17, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (70839) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [52, 3, 46], ⟨areaIndex (0, 2, 4), true, ((mkRat (5653) 15625))⟩⟩,
    ⟨.relation (.contact 0), [53], ⟨areaIndex (0, 1, 3), true, ((mkRat (5653) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [32, 52, 46, 3, 50, 18, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (71261) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [55, 5, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (164261) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [32, 52, 46, 3, 56, 18, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (71833) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [57, 5, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (164833) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [32, 52, 46, 3, 58, 18, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (35957) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [59, 5, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (82457) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [32, 52, 46, 3, 60, 18, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (143851) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [61, 5, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (329851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [32, 52, 46, 3, 62, 18, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (71927) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [63, 5, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (164927) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [32, 52, 46, 3, 64, 18, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (28771) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [65, 5, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (65971) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 7, false⟩, [31, 14, 7, 1, 66, 48, 20], ⟨areaIndex (3, 6, 7), true, ((mkRat (254327) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 53 (0, 2, 4) true, [((mkRat (-5653) 15625), []), (1, [1])]⟩,
    ⟨.endpoint 54 (0, 1, 3) false, [((mkRat (-5653) 15625), []), (1, [0])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 49 (2, 4, 8) false, [((mkRat (-15079) 100000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 20 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 21 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 27 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 51 (1, 4, 5) false, [((mkRat (-295241) 1000000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 67 (3, 6, 7) false, [((mkRat (-254327) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 38 (0, 1, 6) false, [((mkRat (108211) 500000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 24 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 29 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 22 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 28 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 25 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 46 (0, 4, 5) false, [((mkRat (-63557) 500000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 7 (0, 4, 6) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 9 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 43 (0, 3, 6) true, [((mkRat (766901) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 52 (2, 4, 5) true, [((mkRat (-70839) 500000), []), (1, [1]), (-1, [1, 5]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 18 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 23 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 11 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 14 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 5 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 16 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 19 (2, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 12 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩],
    [⟨0, 1, true, ((mkRat (5653) 15625))⟩,
    ⟨1, 0, true, ((mkRat (5653) 15625))⟩,
    ⟨2, 0, true, ((mkRat (693303) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (279) 1000))⟩,
    ⟨3, 10, true, ((mkRat (42979) 100000))⟩,
    ⟨4, 8, true, ((mkRat (680281) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (239981) 500000))⟩,
    ⟨5, 10, true, ((mkRat (586607) 1000000))⟩,
    ⟨5, 11, true, ((mkRat (628209) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (845811) 1000000))⟩,
    ⟨7, 5, false, ((mkRat (142999) 250000))⟩,
    ⟨8, 6, false, ((mkRat (165541) 250000))⟩,
    ⟨9, 6, false, ((mkRat (312161) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (54779) 62500))⟩,
    ⟨11, 13, false, ((mkRat (218787) 250000))⟩,
    ⟨12, 12, true, ((mkRat (30049) 62500))⟩,
    ⟨12, 13, true, ((mkRat (23587) 62500))⟩,
    ⟨13, 13, false, ((mkRat (827861) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (861687) 1000000))⟩,
    ⟨15, 4, true, ((mkRat (38999) 250000))⟩,
    ⟨16, 6, false, ((mkRat (67999) 250000))⟩,
    ⟨16, 7, true, ((mkRat (231101) 500000))⟩,
    ⟨17, 4, true, ((mkRat (38643) 200000))⟩,
    ⟨18, 7, false, ((mkRat (438179) 500000))⟩,
    ⟨19, 4, false, ((mkRat (39823) 50000))⟩,
    ⟨20, 2, false, ((mkRat (248261) 1000000))⟩,
    ⟨21, 8, true, ((mkRat (99259) 125000))⟩,
    ⟨21, 11, true, ((mkRat (185237) 250000))⟩,
    ⟨22, 1, true, ((mkRat (74921) 200000))⟩,
    ⟨23, 1, false, ((mkRat (929921) 1000000))⟩,
    ⟨24, 10, false, ((mkRat (54779) 62500))⟩,
    ⟨6, 9, false, ((mkRat (844343) 1000000))⟩,
    ⟨25, 4, false, ((mkRat (370327) 500000))⟩,
    ⟨7, 5, false, ((mkRat (131029) 250000))⟩,
    ⟨26, 7, false, ((mkRat (768899) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (259187) 500000))⟩,
    ⟨12, 13, true, ((mkRat (395981) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (409667) 500000))⟩,
    ⟨14, 12, false, ((mkRat (428099) 500000))⟩,
    ⟨27, 5, true, ((mkRat (13871) 125000))⟩,
    ⟨16, 6, false, ((mkRat (108211) 500000))⟩,
    ⟨17, 4, true, ((mkRat (42901) 200000))⟩,
    ⟨19, 4, false, ((mkRat (182427) 250000))⟩,
    ⟨28, 5, false, ((mkRat (259237) 500000))⟩,
    ⟨28, 7, true, ((mkRat (536579) 1000000))⟩,
    ⟨29, 4, false, ((mkRat (705997) 1000000))⟩,
    ⟨21, 8, true, ((mkRat (795239) 1000000))⟩,
    ⟨21, 11, true, ((mkRat (46401) 62500))⟩,
    ⟨22, 2, true, ((mkRat (12501) 125000))⟩,
    ⟨23, 1, false, ((mkRat (464631) 500000))⟩,
    ⟨24, 10, false, ((mkRat (875057) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (48697) 100000))⟩,
    ⟨5, 10, true, ((mkRat (294501) 500000))⟩,
    ⟨6, 9, false, ((mkRat (33759) 40000))⟩,
    ⟨7, 5, false, ((mkRat (497703) 1000000))⟩,
    ⟨30, 7, true, ((mkRat (541019) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (527069) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (408497) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (817331) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (10673) 12500))⟩,
    ⟨27, 5, true, ((mkRat (28613) 250000))⟩,
    ⟨17, 4, true, ((mkRat (43607) 200000))⟩,
    ⟨28, 7, true, ((mkRat (545271) 1000000))⟩,
    ⟨29, 4, false, ((mkRat (702203) 1000000))⟩,
    ⟨20, 3, false, ((mkRat (49721) 125000))⟩,
    ⟨21, 8, true, ((mkRat (799553) 1000000))⟩,
    ⟨21, 11, true, ((mkRat (749791) 1000000))⟩],
    [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (43607) 200000), (mkRat (702203) 1000000)), ((mkRat (28613) 250000), (mkRat (497703) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (545271) 1000000), (mkRat (768899) 1000000)), ((mkRat (799553) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (10673) 12500)), ((mkRat (408497) 1000000), (mkRat (817331) 1000000))]⟩⟩

def bittt_node_rpmmpmpppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-245770928929) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-2456522847) 12500000000)),
    .box (0, 4, 9) false ((mkRat (-25245110349) 125000000000)),
    .box (0, 6, 7) false ((mkRat (-253318306413) 1000000000000)),
    .box (0, 6, 8) false ((mkRat (-52371854771) 500000000000)),
    .box (0, 6, 9) false ((mkRat (-110507031017) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (11296130393) 500000000000)),
    .box (1, 5, 7) true ((mkRat (-11504915201) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-120156427167) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (15224356243) 250000000000)),
    .box (2, 4, 6) true ((mkRat (-16934482221) 200000000000)),
    .box (2, 6, 7) false ((mkRat (-247398574409) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-11775432817) 50000000000)),
    .box (2, 6, 9) false ((mkRat (18052794027) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (585099293) 31250000000)),
    .box (3, 5, 8) false ((mkRat (-30051578441) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-11187918601) 62500000000)),
    .box (4, 5, 7) true ((mkRat (-44356375151) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-24229484987) 200000000000)),
    .box (4, 6, 9) true ((mkRat (-504063063) 8000000000)),
    .box (5, 6, 7) false ((mkRat (1907830999) 1000000000000)),
    .box (5, 6, 8) false ((mkRat (-90263881) 5000000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (252617204729) 1000000000000))],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (693303) 1000000))),
    (.cost (0, 1, 4) false [6], ((mkRat (279) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (30232863921) 200000000000))),
    (.floor (0, 1, 7) false, ((mkRat (554332493559) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (112656214819) 125000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (2319233761) 5000000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (209735181) 1000000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (49721) 125000))),
    (.cap (0, 2, 4) true .box, ((mkRat (464631) 500000))),
    (.cap (0, 2, 6) true .box, ((mkRat (357254311269) 500000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (121512221) 125000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (47474891) 62500000))),
    (.cap (0, 3, 7) true .box, ((mkRat (95501662947) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (86413537) 100000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (665865311) 1000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (280387807659) 500000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [13, 5, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (84291) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [30, 16, 9], ⟨areaIndex (0, 1, 6), false, ((mkRat (26471) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [8, 3, 0, 12, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (151869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 12, 8, 10, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (166167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [14, 1, 16, 39, 38], ⟨areaIndex (0, 1, 6), true, ((mkRat (20437) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 6⟩), [15, 9, 16, 7, 30], ⟨areaIndex (3, 4, 6), true, ((mkRat (259753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [23, 1, 17, 7, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (242777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 4⟩), [14, 9, 16, 6, 40], ⟨areaIndex (2, 4, 6), true, ((mkRat (163367) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [7, 21, 44, 5, 9, 19, 34], ⟨areaIndex (2, 4, 5), true, ((mkRat (153531) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [13, 5, 41], ⟨areaIndex (0, 1, 2), true, ((mkRat (337869) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [14, 32, 40], ⟨areaIndex (0, 1, 2), false, ((mkRat (833277) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [16, 9, 43], ⟨areaIndex (0, 1, 4), true, ((mkRat (57637) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [47, 5, 42], ⟨areaIndex (0, 2, 4), true, ((mkRat (206349) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [22, 7, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (158057) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [46, 14, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (349367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [30, 16, 9, 43, 49, 31], ⟨areaIndex (0, 2, 6), false, ((mkRat (137911) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 3, true⟩, [30, 16, 9, 43, 29, 33], ⟨areaIndex (0, 3, 6), false, ((mkRat (189757) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [30, 16, 9, 43, 51, 53], ⟨areaIndex (2, 4, 6), true, ((mkRat (89087) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [30, 16, 9, 43, 7, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (133739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [31, 47, 42, 5, 52, 20, 22], ⟨areaIndex (3, 5, 7), true, ((mkRat (148477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, true⟩, [38, 56, 16, 14, 48, 50], ⟨areaIndex (0, 1, 6), true, ((mkRat (4153) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [16, 9, 59], ⟨areaIndex (0, 1, 4), true, ((mkRat (11593) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [58, 8, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (334477) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [56, 14, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (182087) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [14, 60, 16, 48, 38], ⟨areaIndex (0, 1, 6), true, ((mkRat (104097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [22, 0, 45, 61, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (282517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [62, 9, 16, 51, 30], ⟨areaIndex (2, 4, 6), true, ((mkRat (45409) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [23, 60, 17, 7, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (247313) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [7, 21, 57, 5, 9, 19, 55], ⟨areaIndex (2, 4, 5), true, ((mkRat (154593) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [14, 54, 40], ⟨areaIndex (0, 1, 2), false, ((mkRat (808323) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [16, 9, 63], ⟨areaIndex (0, 1, 4), true, ((mkRat (290097) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [67, 5, 42], ⟨areaIndex (0, 2, 4), true, ((mkRat (1293) 3125))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [65, 14, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (91909) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [30, 16, 9, 63, 68, 31], ⟨areaIndex (0, 2, 6), false, ((mkRat (683721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 3, true⟩, [30, 16, 9, 63, 29, 33], ⟨areaIndex (0, 3, 6), false, ((mkRat (379447) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [30, 16, 9, 63, 70, 71], ⟨areaIndex (2, 4, 6), true, ((mkRat (91347) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [30, 16, 9, 63, 7, 66], ⟨areaIndex (3, 4, 6), true, ((mkRat (268539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 7, false⟩, [30, 16, 9, 63, 61, 64, 22], ⟨areaIndex (3, 6, 7), true, ((mkRat (292793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 7, false⟩, [72, 21, 11, 5, 61, 20, 76], ⟨areaIndex (3, 5, 7), true, ((mkRat (153021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, true⟩, [38, 74, 16, 14, 48, 69], ⟨areaIndex (0, 1, 6), true, ((mkRat (52071) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [16, 9, 78], ⟨areaIndex (0, 1, 4), true, ((mkRat (145071) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [77, 8, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (339021) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [74, 14, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (184347) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [14, 79, 16, 48, 38], ⟨areaIndex (0, 1, 6), true, ((mkRat (2083) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [22, 0, 66, 80, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (142617) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [81, 9, 16, 70, 30], ⟨areaIndex (2, 4, 6), true, ((mkRat (182941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [23, 79, 17, 7, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (123723) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [27, 79, 17, 10, 37], ⟨areaIndex (1, 4, 7), true, ((mkRat (26327) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [7, 21, 75, 5, 9, 19, 73], ⟨areaIndex (2, 4, 5), true, ((mkRat (619) 4000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [14, 72, 40], ⟨areaIndex (0, 1, 2), false, ((mkRat (802489) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [16, 9, 82], ⟨areaIndex (0, 1, 4), true, ((mkRat (5803) 20000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [87, 5, 42], ⟨areaIndex (0, 2, 4), true, ((mkRat (413917) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [84, 14, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (368941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [30, 16, 9, 82, 88, 31], ⟨areaIndex (0, 2, 6), false, ((mkRat (682357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 3, true⟩, [30, 16, 9, 82, 29, 33], ⟨areaIndex (0, 3, 6), false, ((mkRat (75889) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [30, 16, 9, 82, 90, 91], ⟨areaIndex (2, 4, 6), true, ((mkRat (36607) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [30, 16, 9, 82, 7, 85], ⟨areaIndex (3, 4, 6), true, ((mkRat (26857) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 7, false⟩, [30, 16, 9, 82, 80, 83, 22], ⟨areaIndex (3, 6, 7), true, ((mkRat (29449) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 7, true⟩, [30, 16, 9, 82, 10, 86], ⟨areaIndex (4, 6, 7), true, ((mkRat (133071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 7, false⟩, [92, 21, 11, 5, 80, 20, 96], ⟨areaIndex (3, 5, 7), true, ((mkRat (19249) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 4, 6, false⟩, [35, 98, 12, 8, 9, 95, 97], ⟨areaIndex (4, 5, 6), true, ((mkRat (119249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, true⟩, [38, 94, 16, 14, 48, 89], ⟨areaIndex (0, 1, 6), true, ((mkRat (104151) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [16, 9, 100], ⟨areaIndex (0, 1, 4), true, ((mkRat (290151) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [99, 16, 18], ⟨areaIndex (1, 4, 5), true, ((mkRat (305249) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [7, 21, 95, 5, 9, 19, 93], ⟨areaIndex (2, 4, 5), true, ((mkRat (30951) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [103, 5, 42], ⟨areaIndex (0, 2, 4), true, ((mkRat (206961) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 104 (0, 2, 4) true, [((mkRat (-206961) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 101 (0, 1, 4) false, [((mkRat (-290151) 1000000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 20 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 25 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 22 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 23 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 27 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 102 (1, 4, 5) false, [((mkRat (-305249) 1000000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 14 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 16 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 100 (0, 1, 6) false, [((mkRat (-104151) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 24 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 28 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 26 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 9 (0, 4, 6) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 12 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 18 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 21 (2, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 2, true, ((mkRat (100079) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (206961) 500000))⟩,
    ⟨2, 0, true, ((mkRat (729447) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (290151) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (927421) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (874983) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (1541) 3125))⟩,
    ⟨6, 10, true, ((mkRat (300089) 500000))⟩,
    ⟨7, 9, false, ((mkRat (42049) 50000))⟩,
    ⟨8, 5, false, ((mkRat (219833) 500000))⟩,
    ⟨9, 7, true, ((mkRat (57273) 100000))⟩,
    ⟨10, 7, false, ((mkRat (191549) 250000))⟩,
    ⟨11, 6, true, ((mkRat (104151) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (26879) 50000))⟩,
    ⟨12, 13, true, ((mkRat (416389) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (406779) 500000))⟩,
    ⟨14, 12, false, ((mkRat (213179) 250000))⟩,
    ⟨15, 5, true, ((mkRat (5741) 50000))⟩,
    ⟨16, 6, false, ((mkRat (211769) 1000000))⟩,
    ⟨17, 4, true, ((mkRat (219749) 1000000))⟩,
    ⟨18, 5, false, ((mkRat (82429) 200000))⟩,
    ⟨18, 6, true, ((mkRat (54663) 500000))⟩,
    ⟨19, 4, false, ((mkRat (698797) 1000000))⟩,
    ⟨20, 2, false, ((mkRat (59113) 250000))⟩,
    ⟨20, 3, false, ((mkRat (397721) 1000000))⟩,
    ⟨21, 8, true, ((mkRat (405587) 500000))⟩,
    ⟨21, 11, true, ((mkRat (380307) 500000))⟩,
    ⟨0, 2, true, ((mkRat (50139) 500000))⟩,
    ⟨2, 0, true, ((mkRat (364767) 500000))⟩,
    ⟨3, 1, false, ((mkRat (460009) 500000))⟩,
    ⟨4, 10, false, ((mkRat (218611) 250000))⟩,
    ⟨5, 9, true, ((mkRat (493319) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (300123) 500000))⟩,
    ⟨7, 9, false, ((mkRat (420417) 500000))⟩,
    ⟨9, 7, true, ((mkRat (145243) 250000))⟩,
    ⟨10, 7, false, ((mkRat (95771) 125000))⟩,
    ⟨12, 12, true, ((mkRat (135153) 250000))⟩,
    ⟨12, 13, true, ((mkRat (417971) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (812827) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (852301) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (23007) 200000))⟩,
    ⟨16, 6, false, ((mkRat (105861) 500000))⟩,
    ⟨17, 4, true, ((mkRat (221581) 1000000))⟩,
    ⟨18, 5, false, ((mkRat (411191) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (109683) 1000000))⟩,
    ⟨19, 4, false, ((mkRat (692289) 1000000))⟩,
    ⟨20, 3, false, ((mkRat (99397) 250000))⟩,
    ⟨21, 8, true, ((mkRat (162281) 200000))⟩,
    ⟨21, 11, true, ((mkRat (760959) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (25271) 250000))⟩,
    ⟨2, 0, true, ((mkRat (364889) 500000))⟩,
    ⟨3, 1, false, ((mkRat (229977) 250000))⟩,
    ⟨4, 10, false, ((mkRat (437141) 500000))⟩,
    ⟨5, 9, true, ((mkRat (3953) 8000))⟩,
    ⟨6, 10, true, ((mkRat (150131) 250000))⟩,
    ⟨7, 9, false, ((mkRat (84079) 100000))⟩,
    ⟨9, 7, true, ((mkRat (290587) 500000))⟩,
    ⟨10, 7, false, ((mkRat (76609) 100000))⟩,
    ⟨12, 12, true, ((mkRat (270707) 500000))⟩,
    ⟨12, 13, true, ((mkRat (6549) 15625))⟩,
    ⟨13, 13, false, ((mkRat (101579) 125000))⟩,
    ⟨14, 12, false, ((mkRat (852061) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (57699) 500000))⟩,
    ⟨16, 6, false, ((mkRat (211589) 1000000))⟩,
    ⟨17, 4, true, ((mkRat (8879) 40000))⟩,
    ⟨18, 5, false, ((mkRat (81811) 200000))⟩,
    ⟨18, 6, true, ((mkRat (22091) 200000))⟩,
    ⟨19, 4, false, ((mkRat (691817) 1000000))⟩,
    ⟨20, 3, false, ((mkRat (49631) 125000))⟩,
    ⟨21, 8, true, ((mkRat (811907) 1000000))⟩,
    ⟨21, 11, true, ((mkRat (761809) 1000000))⟩],
    [((mkRat (364889) 500000), 1), ((mkRat (206961) 500000), (mkRat (229977) 250000)), ((mkRat (25271) 250000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (49631) 125000)), ((mkRat (8879) 40000), (mkRat (691817) 1000000)), ((mkRat (57699) 500000), (mkRat (81811) 200000)), ((mkRat (22091) 200000), (mkRat (211589) 1000000)), ((mkRat (290587) 500000), (mkRat (76609) 100000)), ((mkRat (811907) 1000000), 1), ((mkRat (3953) 8000), (mkRat (84079) 100000)), ((mkRat (150131) 250000), (mkRat (437141) 500000)), ((mkRat (761809) 1000000), 1), ((mkRat (270707) 500000), (mkRat (852061) 1000000)), ((mkRat (6549) 15625), (mkRat (101579) 125000))]⟩⟩

def bittt_node_rpmmpmpppStage0Input : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rpmmpmpppStage0Facts0 : List SFact := (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmmpmpppStage0SignData1 : List SignStep := (bittt_node_rpmmpmpppStage0.signs.drop 0).take 8
def bittt_node_rpmmpmpppStage0Facts1 : List SFact := bittt_node_rpmmpmpppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpppStage0Facts0
theorem bittt_node_rpmmpmpppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts0 bittt_node_rpmmpmpppStage0SignData1 = some bittt_node_rpmmpmpppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmpppStage0SignData2 : List SignStep := (bittt_node_rpmmpmpppStage0.signs.drop 8).take 8
def bittt_node_rpmmpmpppStage0Facts2 : List SFact := bittt_node_rpmmpmpppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpppStage0Facts1
theorem bittt_node_rpmmpmpppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts1 bittt_node_rpmmpmpppStage0SignData2 = some bittt_node_rpmmpmpppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmpppStage0SignData3 : List SignStep := (bittt_node_rpmmpmpppStage0.signs.drop 16).take 8
def bittt_node_rpmmpmpppStage0Facts3 : List SFact := bittt_node_rpmmpmpppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpppStage0Facts2
theorem bittt_node_rpmmpmpppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts2 bittt_node_rpmmpmpppStage0SignData3 = some bittt_node_rpmmpmpppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmpppStage0SignData4 : List SignStep := (bittt_node_rpmmpmpppStage0.signs.drop 24).take 8
def bittt_node_rpmmpmpppStage0Facts4 : List SFact := bittt_node_rpmmpmpppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpppStage0Facts3
theorem bittt_node_rpmmpmpppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts3 bittt_node_rpmmpmpppStage0SignData4 = some bittt_node_rpmmpmpppStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmpppStage0SignData5 : List SignStep := (bittt_node_rpmmpmpppStage0.signs.drop 32).take 4
def bittt_node_rpmmpmpppStage0Facts5 : List SFact := bittt_node_rpmmpmpppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpppStage0Facts4
theorem bittt_node_rpmmpmpppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts4 bittt_node_rpmmpmpppStage0SignData5 = some bittt_node_rpmmpmpppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts0 bittt_node_rpmmpmpppStage0.signs = some bittt_node_rpmmpmpppStage0Facts5 := by
  let chunks := bittt_node_rpmmpmpppStage0SignData1 ++ (bittt_node_rpmmpmpppStage0SignData2 ++ (bittt_node_rpmmpmpppStage0SignData3 ++ (bittt_node_rpmmpmpppStage0SignData4 ++ (bittt_node_rpmmpmpppStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmpppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts0 steps = some bittt_node_rpmmpmpppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmpppStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmpppStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmpppStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmpppStage0Signs4_checked (bittt_node_rpmmpmpppStage0Signs5_checked)))))

theorem bittt_node_rpmmpmpppStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmpppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmpppStage0.area.seeds (32,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage0Seeds_checked : bittt_node_rpmmpmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpppStage0Seeds0_checked, bittt_node_rpmmpmpppStage0Seeds1_checked, bittt_node_rpmmpmpppStage0Seeds2_checked, bittt_node_rpmmpmpppStage0Seeds3_checked, bittt_node_rpmmpmpppStage0Seeds4_checked]

def bittt_node_rpmmpmpppStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (5631180741) 22675000000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨147, false, ((mkRat (652932303) 1000000000))⟩,
    ⟨238, false, ((mkRat (652932303) 1000000000))⟩,
    ⟨16, false, ((mkRat (108211) 500000))⟩,
    ⟨45, true, ((mkRat (122311) 1000000))⟩,
    ⟨134, true, ((mkRat (94293) 500000))⟩,
    ⟨245, true, ((mkRat (129833) 1000000))⟩,
    ⟨47, true, ((mkRat (4547) 15625))⟩,
    ⟨36, false, ((mkRat (766901) 1000000))⟩,
    ⟨346, true, ((mkRat (118629) 500000))⟩,
    ⟨357, true, ((mkRat (67223) 500000))⟩,
    ⟨45, true, ((mkRat (63557) 500000))⟩,
    ⟨456, true, ((mkRat (109241) 1000000))⟩,
    ⟨137, true, ((mkRat (211269) 1000000))⟩,
    ⟨248, true, ((mkRat (15079) 100000))⟩,
    ⟨37, true, ((mkRat (160223) 500000))⟩,
    ⟨145, true, ((mkRat (295241) 1000000))⟩,
    ⟨245, true, ((mkRat (70839) 500000))⟩,
    ⟨24, true, ((mkRat (5653) 15625))⟩,
    ⟨13, true, ((mkRat (5653) 15625))⟩,
    ⟨357, true, ((mkRat (71261) 500000))⟩,
    ⟨37, true, ((mkRat (164261) 500000))⟩,
    ⟨357, true, ((mkRat (71833) 500000))⟩,
    ⟨37, true, ((mkRat (164833) 500000))⟩,
    ⟨357, true, ((mkRat (35957) 250000))⟩,
    ⟨37, true, ((mkRat (82457) 250000))⟩,
    ⟨357, true, ((mkRat (143851) 1000000))⟩,
    ⟨37, true, ((mkRat (329851) 1000000))⟩,
    ⟨357, true, ((mkRat (71927) 500000))⟩,
    ⟨37, true, ((mkRat (164927) 500000))⟩,
    ⟨357, true, ((mkRat (28771) 200000))⟩,
    ⟨37, true, ((mkRat (65971) 200000))⟩,
    ⟨367, true, ((mkRat (254327) 1000000))⟩]
theorem bittt_node_rpmmpmpppStage0Records_eq : bittt_node_rpmmpmpppStage0Records = bittt_node_rpmmpmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmpppStage0Area0_checked :
    bittt_node_rpmmpmpppStage0.area.checkSlice .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts5 bittt_node_rpmmpmpppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage0Area1_checked :
    bittt_node_rpmmpmpppStage0.area.checkSlice .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts5 bittt_node_rpmmpmpppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage0Area2_checked :
    bittt_node_rpmmpmpppStage0.area.checkSlice .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts5 bittt_node_rpmmpmpppStage0Records (24,6) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage0Area_checked :
    bittt_node_rpmmpmpppStage0.area.check .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmpppStage0Records [(0, 12), (12, 12), (24, 6)] bittt_node_rpmmpmpppStage0Records_eq (by decide +kernel) bittt_node_rpmmpmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpppStage0Area0_checked, bittt_node_rpmmpmpppStage0Area1_checked, bittt_node_rpmmpmpppStage0Area2_checked]

theorem bittt_node_rpmmpmpppStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts5 bittt_node_rpmmpmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmpppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts5 bittt_node_rpmmpmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage0Factors2_checked :
    (listSlice bittt_node_rpmmpmpppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts5 bittt_node_rpmmpmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage0Factors3_checked :
    (listSlice bittt_node_rpmmpmpppStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts5 bittt_node_rpmmpmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage0Factors_checked : bittt_node_rpmmpmpppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts5 bittt_node_rpmmpmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpppStage0Factors0_checked, bittt_node_rpmmpmpppStage0Factors1_checked, bittt_node_rpmmpmpppStage0Factors2_checked, bittt_node_rpmmpmpppStage0Factors3_checked]

def bittt_node_rpmmpmpppStage0CutData1 : List Cut := (bittt_node_rpmmpmpppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmpppStage0CutBox1 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (5653) 15625), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (42979) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmpppStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0CutData1 = some bittt_node_rpmmpmpppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmpppStage0CutData2 : List Cut := (bittt_node_rpmmpmpppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmpppStage0CutBox2 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (5653) 15625), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmpppStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage0CutBox1 bittt_node_rpmmpmpppStage0CutData2 = some bittt_node_rpmmpmpppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmpppStage0CutData3 : List Cut := (bittt_node_rpmmpmpppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmpppStage0CutBox3 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (5653) 15625), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (142999) 250000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (156691) 500000), (mkRat (54779) 62500)), ((mkRat (313381) 1000000), (mkRat (218787) 250000))]
theorem bittt_node_rpmmpmpppStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage0CutBox2 bittt_node_rpmmpmpppStage0CutData3 = some bittt_node_rpmmpmpppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmpppStage0CutData4 : List Cut := (bittt_node_rpmmpmpppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmpppStage0CutBox4 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (5653) 15625), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (38999) 250000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (142999) 250000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (827861) 1000000))]
theorem bittt_node_rpmmpmpppStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage0CutBox3 bittt_node_rpmmpmpppStage0CutData4 = some bittt_node_rpmmpmpppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmpppStage0CutData5 : List Cut := (bittt_node_rpmmpmpppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmpppStage0CutBox5 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (5653) 15625), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (38643) 200000), (mkRat (39823) 50000)), ((mkRat (51761) 500000), (mkRat (142999) 250000)), ((mkRat (93) 1000), (mkRat (67999) 250000)), ((mkRat (231101) 500000), (mkRat (438179) 500000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (827861) 1000000))]
theorem bittt_node_rpmmpmpppStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage0CutBox4 bittt_node_rpmmpmpppStage0CutData5 = some bittt_node_rpmmpmpppStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmpppStage0CutData6 : List Cut := (bittt_node_rpmmpmpppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmpppStage0CutBox6 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (929921) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (38643) 200000), (mkRat (39823) 50000)), ((mkRat (51761) 500000), (mkRat (142999) 250000)), ((mkRat (93) 1000), (mkRat (67999) 250000)), ((mkRat (231101) 500000), (mkRat (438179) 500000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (185237) 250000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (827861) 1000000))]
theorem bittt_node_rpmmpmpppStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage0CutBox5 bittt_node_rpmmpmpppStage0CutData6 = some bittt_node_rpmmpmpppStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmpppStage0CutData7 : List Cut := (bittt_node_rpmmpmpppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmpppStage0CutBox7 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (929921) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (38643) 200000), (mkRat (370327) 500000)), ((mkRat (51761) 500000), (mkRat (131029) 250000)), ((mkRat (93) 1000), (mkRat (67999) 250000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (827861) 1000000))]
theorem bittt_node_rpmmpmpppStage0Cut7_checked : fastRefineBox (bittt_node_rpmmpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage0CutBox6 bittt_node_rpmmpmpppStage0CutData7 = some bittt_node_rpmmpmpppStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmpppStage0CutData8 : List Cut := (bittt_node_rpmmpmpppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmpppStage0CutBox8 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (929921) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (38643) 200000), (mkRat (370327) 500000)), ((mkRat (13871) 125000), (mkRat (131029) 250000)), ((mkRat (93) 1000), (mkRat (67999) 250000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (259187) 500000), (mkRat (428099) 500000)), ((mkRat (395981) 1000000), (mkRat (409667) 500000))]
theorem bittt_node_rpmmpmpppStage0Cut8_checked : fastRefineBox (bittt_node_rpmmpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage0CutBox7 bittt_node_rpmmpmpppStage0CutData8 = some bittt_node_rpmmpmpppStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmpppStage0CutData9 : List Cut := (bittt_node_rpmmpmpppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmpppStage0CutBox9 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (929921) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (42901) 200000), (mkRat (182427) 250000)), ((mkRat (13871) 125000), (mkRat (259237) 500000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (536579) 1000000), (mkRat (768899) 1000000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (259187) 500000), (mkRat (428099) 500000)), ((mkRat (395981) 1000000), (mkRat (409667) 500000))]
theorem bittt_node_rpmmpmpppStage0Cut9_checked : fastRefineBox (bittt_node_rpmmpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage0CutBox8 bittt_node_rpmmpmpppStage0CutData9 = some bittt_node_rpmmpmpppStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmpppStage0CutData10 : List Cut := (bittt_node_rpmmpmpppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmpppStage0CutBox10 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (42901) 200000), (mkRat (705997) 1000000)), ((mkRat (13871) 125000), (mkRat (259237) 500000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (536579) 1000000), (mkRat (768899) 1000000)), ((mkRat (795239) 1000000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (46401) 62500), 1), ((mkRat (259187) 500000), (mkRat (428099) 500000)), ((mkRat (395981) 1000000), (mkRat (409667) 500000))]
theorem bittt_node_rpmmpmpppStage0Cut10_checked : fastRefineBox (bittt_node_rpmmpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage0CutBox9 bittt_node_rpmmpmpppStage0CutData10 = some bittt_node_rpmmpmpppStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmpppStage0CutData11 : List Cut := (bittt_node_rpmmpmpppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmpppStage0CutBox11 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (42901) 200000), (mkRat (705997) 1000000)), ((mkRat (13871) 125000), (mkRat (497703) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (536579) 1000000), (mkRat (768899) 1000000)), ((mkRat (795239) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (46401) 62500), 1), ((mkRat (259187) 500000), (mkRat (428099) 500000)), ((mkRat (395981) 1000000), (mkRat (409667) 500000))]
theorem bittt_node_rpmmpmpppStage0Cut11_checked : fastRefineBox (bittt_node_rpmmpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage0CutBox10 bittt_node_rpmmpmpppStage0CutData11 = some bittt_node_rpmmpmpppStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmpppStage0CutData12 : List Cut := (bittt_node_rpmmpmpppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmpppStage0CutBox12 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (42901) 200000), (mkRat (705997) 1000000)), ((mkRat (13871) 125000), (mkRat (497703) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (541019) 1000000), (mkRat (768899) 1000000)), ((mkRat (795239) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (46401) 62500), 1), ((mkRat (527069) 1000000), (mkRat (10673) 12500)), ((mkRat (408497) 1000000), (mkRat (817331) 1000000))]
theorem bittt_node_rpmmpmpppStage0Cut12_checked : fastRefineBox (bittt_node_rpmmpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage0CutBox11 bittt_node_rpmmpmpppStage0CutData12 = some bittt_node_rpmmpmpppStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmpppStage0CutData13 : List Cut := (bittt_node_rpmmpmpppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmpppStage0CutBox13 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (43607) 200000), (mkRat (702203) 1000000)), ((mkRat (28613) 250000), (mkRat (497703) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (545271) 1000000), (mkRat (768899) 1000000)), ((mkRat (795239) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (46401) 62500), 1), ((mkRat (527069) 1000000), (mkRat (10673) 12500)), ((mkRat (408497) 1000000), (mkRat (817331) 1000000))]
theorem bittt_node_rpmmpmpppStage0Cut13_checked : fastRefineBox (bittt_node_rpmmpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage0CutBox12 bittt_node_rpmmpmpppStage0CutData13 = some bittt_node_rpmmpmpppStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmpppStage0CutData14 : List Cut := (bittt_node_rpmmpmpppStage0.coordinate.updates.drop 65).take 2
def bittt_node_rpmmpmpppStage0CutBox14 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (43607) 200000), (mkRat (702203) 1000000)), ((mkRat (28613) 250000), (mkRat (497703) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (545271) 1000000), (mkRat (768899) 1000000)), ((mkRat (799553) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (10673) 12500)), ((mkRat (408497) 1000000), (mkRat (817331) 1000000))]
theorem bittt_node_rpmmpmpppStage0Cut14_checked : fastRefineBox (bittt_node_rpmmpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage0CutBox13 bittt_node_rpmmpmpppStage0CutData14 = some bittt_node_rpmmpmpppStage0CutBox14 := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0.coordinate.updates = some bittt_node_rpmmpmpppStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmpppStage0CutData1 ++ (bittt_node_rpmmpmpppStage0CutData2 ++ (bittt_node_rpmmpmpppStage0CutData3 ++ (bittt_node_rpmmpmpppStage0CutData4 ++ (bittt_node_rpmmpmpppStage0CutData5 ++ (bittt_node_rpmmpmpppStage0CutData6 ++ (bittt_node_rpmmpmpppStage0CutData7 ++ (bittt_node_rpmmpmpppStage0CutData8 ++ (bittt_node_rpmmpmpppStage0CutData9 ++ (bittt_node_rpmmpmpppStage0CutData10 ++ (bittt_node_rpmmpmpppStage0CutData11 ++ (bittt_node_rpmmpmpppStage0CutData12 ++ (bittt_node_rpmmpmpppStage0CutData13 ++ (bittt_node_rpmmpmpppStage0CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmpppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmpppStage0CutBox14 = bittt_node_rpmmpmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage0Input updates = some bittt_node_rpmmpmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmpppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage0Cut13_checked (bittt_node_rpmmpmpppStage0Cut14_checked)))))))))))))))

theorem bittt_node_rpmmpmpppStage0Coordinate_checked :
    bittt_node_rpmmpmpppStage0.coordinate.check .bittt bittt_node_rpmmpmpppStage0Input bittt_node_rpmmpmpppStage0Facts5 bittt_node_rpmmpmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmpppStage0Factors_checked bittt_node_rpmmpmpppStage0Cuts_checked

theorem bittt_node_rpmmpmpppStage0_checked : bittt_node_rpmmpmpppStage0.check .bittt bittt_node_rpmmpmpppStage0Input (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmpppStage0Signs_checked bittt_node_rpmmpmpppStage0Area_checked (bittt_node_rpmmpmpppStage0Records_eq ▸ bittt_node_rpmmpmpppStage0Coordinate_checked)

def bittt_node_rpmmpmpppStage1Input : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (43607) 200000), (mkRat (702203) 1000000)), ((mkRat (28613) 250000), (mkRat (497703) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (545271) 1000000), (mkRat (768899) 1000000)), ((mkRat (799553) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (10673) 12500)), ((mkRat (408497) 1000000), (mkRat (817331) 1000000))]

def bittt_node_rpmmpmpppStage1Facts0 : List SFact := (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmmpmpppStage1SignData1 : List SignStep := (bittt_node_rpmmpmpppStage1.signs.drop 0).take 8
def bittt_node_rpmmpmpppStage1Facts1 : List SFact := bittt_node_rpmmpmpppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpppStage1Facts0
theorem bittt_node_rpmmpmpppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts0 bittt_node_rpmmpmpppStage1SignData1 = some bittt_node_rpmmpmpppStage1Facts1 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1SignData2 : List SignStep := (bittt_node_rpmmpmpppStage1.signs.drop 8).take 8
def bittt_node_rpmmpmpppStage1Facts2 : List SFact := bittt_node_rpmmpmpppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpppStage1Facts1
theorem bittt_node_rpmmpmpppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts1 bittt_node_rpmmpmpppStage1SignData2 = some bittt_node_rpmmpmpppStage1Facts2 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1SignData3 : List SignStep := (bittt_node_rpmmpmpppStage1.signs.drop 16).take 8
def bittt_node_rpmmpmpppStage1Facts3 : List SFact := bittt_node_rpmmpmpppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpppStage1Facts2
theorem bittt_node_rpmmpmpppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts2 bittt_node_rpmmpmpppStage1SignData3 = some bittt_node_rpmmpmpppStage1Facts3 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1SignData4 : List SignStep := (bittt_node_rpmmpmpppStage1.signs.drop 24).take 8
def bittt_node_rpmmpmpppStage1Facts4 : List SFact := bittt_node_rpmmpmpppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpppStage1Facts3
theorem bittt_node_rpmmpmpppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts3 bittt_node_rpmmpmpppStage1SignData4 = some bittt_node_rpmmpmpppStage1Facts4 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1SignData5 : List SignStep := (bittt_node_rpmmpmpppStage1.signs.drop 32).take 6
def bittt_node_rpmmpmpppStage1Facts5 : List SFact := bittt_node_rpmmpmpppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpppStage1Facts4
theorem bittt_node_rpmmpmpppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts4 bittt_node_rpmmpmpppStage1SignData5 = some bittt_node_rpmmpmpppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts0 bittt_node_rpmmpmpppStage1.signs = some bittt_node_rpmmpmpppStage1Facts5 := by
  let chunks := bittt_node_rpmmpmpppStage1SignData1 ++ (bittt_node_rpmmpmpppStage1SignData2 ++ (bittt_node_rpmmpmpppStage1SignData3 ++ (bittt_node_rpmmpmpppStage1SignData4 ++ (bittt_node_rpmmpmpppStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmpppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts0 steps = some bittt_node_rpmmpmpppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmpppStage1Signs1_checked (replaySigns_compose bittt_node_rpmmpmpppStage1Signs2_checked (replaySigns_compose bittt_node_rpmmpmpppStage1Signs3_checked (replaySigns_compose bittt_node_rpmmpmpppStage1Signs4_checked (bittt_node_rpmmpmpppStage1Signs5_checked)))))

theorem bittt_node_rpmmpmpppStage1Seeds0_checked :
    (listSlice bittt_node_rpmmpmpppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage1Seeds1_checked :
    (listSlice bittt_node_rpmmpmpppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage1Seeds2_checked :
    (listSlice bittt_node_rpmmpmpppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage1Seeds3_checked :
    (listSlice bittt_node_rpmmpmpppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage1Seeds4_checked :
    (listSlice bittt_node_rpmmpmpppStage1.area.seeds (32,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage1Seeds_checked : bittt_node_rpmmpmpppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpppStage1Seeds0_checked, bittt_node_rpmmpmpppStage1Seeds1_checked, bittt_node_rpmmpmpppStage1Seeds2_checked, bittt_node_rpmmpmpppStage1Seeds3_checked, bittt_node_rpmmpmpppStage1Seeds4_checked]

def bittt_node_rpmmpmpppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (693303) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (30232863921) 200000000000))⟩,
    ⟨17, true, ((mkRat (554332493559) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (112656214819) 125000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (2319233761) 5000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (209735181) 1000000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (49721) 125000))⟩,
    ⟨24, false, ((mkRat (464631) 500000))⟩,
    ⟨26, false, ((mkRat (357254311269) 500000000000))⟩,
    ⟨34, false, ((mkRat (121512221) 125000000))⟩,
    ⟨36, false, ((mkRat (47474891) 62500000))⟩,
    ⟨37, false, ((mkRat (95501662947) 125000000000))⟩,
    ⟨47, false, ((mkRat (86413537) 100000000))⟩,
    ⟨48, false, ((mkRat (665865311) 1000000000))⟩,
    ⟨124, false, ((mkRat (280387807659) 500000000000))⟩,
    ⟨12, true, ((mkRat (84291) 250000))⟩,
    ⟨16, false, ((mkRat (26471) 125000))⟩,
    ⟨15, true, ((mkRat (151869) 1000000))⟩,
    ⟨45, true, ((mkRat (166167) 1000000))⟩,
    ⟨16, true, ((mkRat (20437) 200000))⟩,
    ⟨346, true, ((mkRat (259753) 1000000))⟩,
    ⟨134, true, ((mkRat (242777) 1000000))⟩,
    ⟨246, true, ((mkRat (163367) 1000000))⟩,
    ⟨245, true, ((mkRat (153531) 1000000))⟩,
    ⟨12, true, ((mkRat (337869) 1000000))⟩,
    ⟨12, false, ((mkRat (833277) 1000000))⟩,
    ⟨14, true, ((mkRat (57637) 200000))⟩,
    ⟨24, true, ((mkRat (206349) 500000))⟩,
    ⟨37, true, ((mkRat (158057) 500000))⟩,
    ⟨124, true, ((mkRat (349367) 1000000))⟩,
    ⟨26, false, ((mkRat (137911) 200000))⟩,
    ⟨36, false, ((mkRat (189757) 250000))⟩,
    ⟨246, true, ((mkRat (89087) 500000))⟩,
    ⟨346, true, ((mkRat (133739) 500000))⟩,
    ⟨357, true, ((mkRat (148477) 1000000))⟩,
    ⟨16, true, ((mkRat (4153) 40000))⟩,
    ⟨14, true, ((mkRat (11593) 40000))⟩,
    ⟨37, true, ((mkRat (334477) 1000000))⟩,
    ⟨124, true, ((mkRat (182087) 500000))⟩,
    ⟨16, true, ((mkRat (104097) 1000000))⟩,
    ⟨137, true, ((mkRat (282517) 1000000))⟩,
    ⟨246, true, ((mkRat (45409) 250000))⟩,
    ⟨134, true, ((mkRat (247313) 1000000))⟩,
    ⟨245, true, ((mkRat (154593) 1000000))⟩,
    ⟨12, false, ((mkRat (808323) 1000000))⟩,
    ⟨14, true, ((mkRat (290097) 1000000))⟩,
    ⟨24, true, ((mkRat (1293) 3125))⟩,
    ⟨124, true, ((mkRat (91909) 250000))⟩,
    ⟨26, false, ((mkRat (683721) 1000000))⟩,
    ⟨36, false, ((mkRat (379447) 500000))⟩,
    ⟨246, true, ((mkRat (91347) 500000))⟩,
    ⟨346, true, ((mkRat (268539) 1000000))⟩,
    ⟨367, true, ((mkRat (292793) 1000000))⟩,
    ⟨357, true, ((mkRat (153021) 1000000))⟩,
    ⟨16, true, ((mkRat (52071) 500000))⟩,
    ⟨14, true, ((mkRat (145071) 500000))⟩,
    ⟨37, true, ((mkRat (339021) 1000000))⟩,
    ⟨124, true, ((mkRat (184347) 500000))⟩,
    ⟨16, true, ((mkRat (2083) 20000))⟩,
    ⟨137, true, ((mkRat (142617) 500000))⟩,
    ⟨246, true, ((mkRat (182941) 1000000))⟩,
    ⟨134, true, ((mkRat (123723) 500000))⟩,
    ⟨147, true, ((mkRat (26327) 250000))⟩,
    ⟨245, true, ((mkRat (619) 4000))⟩,
    ⟨12, false, ((mkRat (802489) 1000000))⟩,
    ⟨14, true, ((mkRat (5803) 20000))⟩,
    ⟨24, true, ((mkRat (413917) 1000000))⟩,
    ⟨124, true, ((mkRat (368941) 1000000))⟩,
    ⟨26, false, ((mkRat (682357) 1000000))⟩,
    ⟨36, false, ((mkRat (75889) 100000))⟩,
    ⟨246, true, ((mkRat (36607) 200000))⟩,
    ⟨346, true, ((mkRat (26857) 100000))⟩,
    ⟨367, true, ((mkRat (29449) 100000))⟩,
    ⟨467, true, ((mkRat (133071) 1000000))⟩,
    ⟨357, true, ((mkRat (19249) 125000))⟩,
    ⟨456, true, ((mkRat (119249) 1000000))⟩,
    ⟨16, true, ((mkRat (104151) 1000000))⟩,
    ⟨14, true, ((mkRat (290151) 1000000))⟩,
    ⟨145, true, ((mkRat (305249) 1000000))⟩,
    ⟨245, true, ((mkRat (30951) 200000))⟩,
    ⟨24, true, ((mkRat (206961) 500000))⟩]
theorem bittt_node_rpmmpmpppStage1Records_eq : bittt_node_rpmmpmpppStage1Records = bittt_node_rpmmpmpppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmpppStage1Area0_checked :
    bittt_node_rpmmpmpppStage1.area.checkSlice .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 bittt_node_rpmmpmpppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage1Area1_checked :
    bittt_node_rpmmpmpppStage1.area.checkSlice .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 bittt_node_rpmmpmpppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage1Area2_checked :
    bittt_node_rpmmpmpppStage1.area.checkSlice .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 bittt_node_rpmmpmpppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage1Area3_checked :
    bittt_node_rpmmpmpppStage1.area.checkSlice .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 bittt_node_rpmmpmpppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage1Area4_checked :
    bittt_node_rpmmpmpppStage1.area.checkSlice .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 bittt_node_rpmmpmpppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage1Area5_checked :
    bittt_node_rpmmpmpppStage1.area.checkSlice .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 bittt_node_rpmmpmpppStage1Records (60,6) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage1Area_checked :
    bittt_node_rpmmpmpppStage1.area.check .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmpppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 6)] bittt_node_rpmmpmpppStage1Records_eq (by decide +kernel) bittt_node_rpmmpmpppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpppStage1Area0_checked, bittt_node_rpmmpmpppStage1Area1_checked, bittt_node_rpmmpmpppStage1Area2_checked, bittt_node_rpmmpmpppStage1Area3_checked, bittt_node_rpmmpmpppStage1Area4_checked, bittt_node_rpmmpmpppStage1Area5_checked]

theorem bittt_node_rpmmpmpppStage1Factors0_checked :
    (listSlice bittt_node_rpmmpmpppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 bittt_node_rpmmpmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage1Factors1_checked :
    (listSlice bittt_node_rpmmpmpppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 bittt_node_rpmmpmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage1Factors2_checked :
    (listSlice bittt_node_rpmmpmpppStage1.coordinate.factors (16,6)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 bittt_node_rpmmpmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage1Factors_checked : bittt_node_rpmmpmpppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 bittt_node_rpmmpmpppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpppStage1Factors0_checked, bittt_node_rpmmpmpppStage1Factors1_checked, bittt_node_rpmmpmpppStage1Factors2_checked]

def bittt_node_rpmmpmpppStage1CutData1 : List Cut := (bittt_node_rpmmpmpppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmpppStage1CutBox1 : Box := [((mkRat (729447) 1000000), 1), ((mkRat (206961) 500000), (mkRat (927421) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (290151) 1000000), (mkRat (49721) 125000)), ((mkRat (43607) 200000), (mkRat (702203) 1000000)), ((mkRat (28613) 250000), (mkRat (497703) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (545271) 1000000), (mkRat (768899) 1000000)), ((mkRat (799553) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (10673) 12500)), ((mkRat (408497) 1000000), (mkRat (817331) 1000000))]
theorem bittt_node_rpmmpmpppStage1Cut1_checked : fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1CutData1 = some bittt_node_rpmmpmpppStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1CutData2 : List Cut := (bittt_node_rpmmpmpppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmpppStage1CutBox2 : Box := [((mkRat (729447) 1000000), 1), ((mkRat (206961) 500000), (mkRat (927421) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (290151) 1000000), (mkRat (49721) 125000)), ((mkRat (43607) 200000), (mkRat (702203) 1000000)), ((mkRat (28613) 250000), (mkRat (219833) 500000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (545271) 1000000), (mkRat (768899) 1000000)), ((mkRat (799553) 1000000), 1), ((mkRat (1541) 3125), (mkRat (42049) 50000)), ((mkRat (300089) 500000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (10673) 12500)), ((mkRat (408497) 1000000), (mkRat (817331) 1000000))]
theorem bittt_node_rpmmpmpppStage1Cut2_checked : fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1CutBox1 bittt_node_rpmmpmpppStage1CutData2 = some bittt_node_rpmmpmpppStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1CutData3 : List Cut := (bittt_node_rpmmpmpppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmpppStage1CutBox3 : Box := [((mkRat (729447) 1000000), 1), ((mkRat (206961) 500000), (mkRat (927421) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (290151) 1000000), (mkRat (49721) 125000)), ((mkRat (43607) 200000), (mkRat (702203) 1000000)), ((mkRat (28613) 250000), (mkRat (219833) 500000)), ((mkRat (104151) 1000000), (mkRat (108211) 500000)), ((mkRat (57273) 100000), (mkRat (191549) 250000)), ((mkRat (799553) 1000000), 1), ((mkRat (1541) 3125), (mkRat (42049) 50000)), ((mkRat (300089) 500000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (26879) 50000), (mkRat (10673) 12500)), ((mkRat (416389) 1000000), (mkRat (817331) 1000000))]
theorem bittt_node_rpmmpmpppStage1Cut3_checked : fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1CutBox2 bittt_node_rpmmpmpppStage1CutData3 = some bittt_node_rpmmpmpppStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1CutData4 : List Cut := (bittt_node_rpmmpmpppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmpppStage1CutBox4 : Box := [((mkRat (729447) 1000000), 1), ((mkRat (206961) 500000), (mkRat (927421) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (290151) 1000000), (mkRat (49721) 125000)), ((mkRat (219749) 1000000), (mkRat (702203) 1000000)), ((mkRat (5741) 50000), (mkRat (219833) 500000)), ((mkRat (104151) 1000000), (mkRat (211769) 1000000)), ((mkRat (57273) 100000), (mkRat (191549) 250000)), ((mkRat (799553) 1000000), 1), ((mkRat (1541) 3125), (mkRat (42049) 50000)), ((mkRat (300089) 500000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (26879) 50000), (mkRat (213179) 250000)), ((mkRat (416389) 1000000), (mkRat (406779) 500000))]
theorem bittt_node_rpmmpmpppStage1Cut4_checked : fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1CutBox3 bittt_node_rpmmpmpppStage1CutData4 = some bittt_node_rpmmpmpppStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1CutData5 : List Cut := (bittt_node_rpmmpmpppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmpppStage1CutBox5 : Box := [((mkRat (729447) 1000000), 1), ((mkRat (206961) 500000), (mkRat (927421) 1000000)), ((mkRat (100079) 1000000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (397721) 1000000)), ((mkRat (219749) 1000000), (mkRat (698797) 1000000)), ((mkRat (5741) 50000), (mkRat (82429) 200000)), ((mkRat (54663) 500000), (mkRat (211769) 1000000)), ((mkRat (57273) 100000), (mkRat (191549) 250000)), ((mkRat (799553) 1000000), 1), ((mkRat (1541) 3125), (mkRat (42049) 50000)), ((mkRat (300089) 500000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (26879) 50000), (mkRat (213179) 250000)), ((mkRat (416389) 1000000), (mkRat (406779) 500000))]
theorem bittt_node_rpmmpmpppStage1Cut5_checked : fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1CutBox4 bittt_node_rpmmpmpppStage1CutData5 = some bittt_node_rpmmpmpppStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1CutData6 : List Cut := (bittt_node_rpmmpmpppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmpppStage1CutBox6 : Box := [((mkRat (364767) 500000), 1), ((mkRat (206961) 500000), (mkRat (460009) 500000)), ((mkRat (50139) 500000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (397721) 1000000)), ((mkRat (219749) 1000000), (mkRat (698797) 1000000)), ((mkRat (5741) 50000), (mkRat (82429) 200000)), ((mkRat (54663) 500000), (mkRat (211769) 1000000)), ((mkRat (57273) 100000), (mkRat (191549) 250000)), ((mkRat (405587) 500000), 1), ((mkRat (1541) 3125), (mkRat (42049) 50000)), ((mkRat (300089) 500000), (mkRat (874983) 1000000)), ((mkRat (380307) 500000), 1), ((mkRat (26879) 50000), (mkRat (213179) 250000)), ((mkRat (416389) 1000000), (mkRat (406779) 500000))]
theorem bittt_node_rpmmpmpppStage1Cut6_checked : fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1CutBox5 bittt_node_rpmmpmpppStage1CutData6 = some bittt_node_rpmmpmpppStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1CutData7 : List Cut := (bittt_node_rpmmpmpppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmpppStage1CutBox7 : Box := [((mkRat (364767) 500000), 1), ((mkRat (206961) 500000), (mkRat (460009) 500000)), ((mkRat (50139) 500000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (397721) 1000000)), ((mkRat (219749) 1000000), (mkRat (698797) 1000000)), ((mkRat (5741) 50000), (mkRat (82429) 200000)), ((mkRat (54663) 500000), (mkRat (211769) 1000000)), ((mkRat (145243) 250000), (mkRat (191549) 250000)), ((mkRat (405587) 500000), 1), ((mkRat (493319) 1000000), (mkRat (420417) 500000)), ((mkRat (300123) 500000), (mkRat (218611) 250000)), ((mkRat (380307) 500000), 1), ((mkRat (26879) 50000), (mkRat (213179) 250000)), ((mkRat (416389) 1000000), (mkRat (406779) 500000))]
theorem bittt_node_rpmmpmpppStage1Cut7_checked : fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1CutBox6 bittt_node_rpmmpmpppStage1CutData7 = some bittt_node_rpmmpmpppStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1CutData8 : List Cut := (bittt_node_rpmmpmpppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmpppStage1CutBox8 : Box := [((mkRat (364767) 500000), 1), ((mkRat (206961) 500000), (mkRat (460009) 500000)), ((mkRat (50139) 500000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (397721) 1000000)), ((mkRat (219749) 1000000), (mkRat (698797) 1000000)), ((mkRat (5741) 50000), (mkRat (82429) 200000)), ((mkRat (54663) 500000), (mkRat (211769) 1000000)), ((mkRat (145243) 250000), (mkRat (95771) 125000)), ((mkRat (405587) 500000), 1), ((mkRat (493319) 1000000), (mkRat (420417) 500000)), ((mkRat (300123) 500000), (mkRat (218611) 250000)), ((mkRat (380307) 500000), 1), ((mkRat (135153) 250000), (mkRat (852301) 1000000)), ((mkRat (417971) 1000000), (mkRat (812827) 1000000))]
theorem bittt_node_rpmmpmpppStage1Cut8_checked : fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1CutBox7 bittt_node_rpmmpmpppStage1CutData8 = some bittt_node_rpmmpmpppStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1CutData9 : List Cut := (bittt_node_rpmmpmpppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmpppStage1CutBox9 : Box := [((mkRat (364767) 500000), 1), ((mkRat (206961) 500000), (mkRat (460009) 500000)), ((mkRat (50139) 500000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (397721) 1000000)), ((mkRat (221581) 1000000), (mkRat (698797) 1000000)), ((mkRat (23007) 200000), (mkRat (411191) 1000000)), ((mkRat (109683) 1000000), (mkRat (105861) 500000)), ((mkRat (145243) 250000), (mkRat (95771) 125000)), ((mkRat (405587) 500000), 1), ((mkRat (493319) 1000000), (mkRat (420417) 500000)), ((mkRat (300123) 500000), (mkRat (218611) 250000)), ((mkRat (380307) 500000), 1), ((mkRat (135153) 250000), (mkRat (852301) 1000000)), ((mkRat (417971) 1000000), (mkRat (812827) 1000000))]
theorem bittt_node_rpmmpmpppStage1Cut9_checked : fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1CutBox8 bittt_node_rpmmpmpppStage1CutData9 = some bittt_node_rpmmpmpppStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1CutData10 : List Cut := (bittt_node_rpmmpmpppStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmpppStage1CutBox10 : Box := [((mkRat (364767) 500000), 1), ((mkRat (206961) 500000), (mkRat (460009) 500000)), ((mkRat (25271) 250000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (99397) 250000)), ((mkRat (221581) 1000000), (mkRat (692289) 1000000)), ((mkRat (23007) 200000), (mkRat (411191) 1000000)), ((mkRat (109683) 1000000), (mkRat (105861) 500000)), ((mkRat (145243) 250000), (mkRat (95771) 125000)), ((mkRat (162281) 200000), 1), ((mkRat (493319) 1000000), (mkRat (420417) 500000)), ((mkRat (300123) 500000), (mkRat (218611) 250000)), ((mkRat (760959) 1000000), 1), ((mkRat (135153) 250000), (mkRat (852301) 1000000)), ((mkRat (417971) 1000000), (mkRat (812827) 1000000))]
theorem bittt_node_rpmmpmpppStage1Cut10_checked : fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1CutBox9 bittt_node_rpmmpmpppStage1CutData10 = some bittt_node_rpmmpmpppStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1CutData11 : List Cut := (bittt_node_rpmmpmpppStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmpppStage1CutBox11 : Box := [((mkRat (364889) 500000), 1), ((mkRat (206961) 500000), (mkRat (229977) 250000)), ((mkRat (25271) 250000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (99397) 250000)), ((mkRat (221581) 1000000), (mkRat (692289) 1000000)), ((mkRat (23007) 200000), (mkRat (411191) 1000000)), ((mkRat (109683) 1000000), (mkRat (105861) 500000)), ((mkRat (145243) 250000), (mkRat (95771) 125000)), ((mkRat (162281) 200000), 1), ((mkRat (3953) 8000), (mkRat (420417) 500000)), ((mkRat (150131) 250000), (mkRat (437141) 500000)), ((mkRat (760959) 1000000), 1), ((mkRat (135153) 250000), (mkRat (852301) 1000000)), ((mkRat (417971) 1000000), (mkRat (812827) 1000000))]
theorem bittt_node_rpmmpmpppStage1Cut11_checked : fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1CutBox10 bittt_node_rpmmpmpppStage1CutData11 = some bittt_node_rpmmpmpppStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1CutData12 : List Cut := (bittt_node_rpmmpmpppStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmpppStage1CutBox12 : Box := [((mkRat (364889) 500000), 1), ((mkRat (206961) 500000), (mkRat (229977) 250000)), ((mkRat (25271) 250000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (99397) 250000)), ((mkRat (221581) 1000000), (mkRat (692289) 1000000)), ((mkRat (23007) 200000), (mkRat (411191) 1000000)), ((mkRat (109683) 1000000), (mkRat (105861) 500000)), ((mkRat (290587) 500000), (mkRat (76609) 100000)), ((mkRat (162281) 200000), 1), ((mkRat (3953) 8000), (mkRat (84079) 100000)), ((mkRat (150131) 250000), (mkRat (437141) 500000)), ((mkRat (760959) 1000000), 1), ((mkRat (270707) 500000), (mkRat (852301) 1000000)), ((mkRat (6549) 15625), (mkRat (812827) 1000000))]
theorem bittt_node_rpmmpmpppStage1Cut12_checked : fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1CutBox11 bittt_node_rpmmpmpppStage1CutData12 = some bittt_node_rpmmpmpppStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1CutData13 : List Cut := (bittt_node_rpmmpmpppStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmpppStage1CutBox13 : Box := [((mkRat (364889) 500000), 1), ((mkRat (206961) 500000), (mkRat (229977) 250000)), ((mkRat (25271) 250000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (99397) 250000)), ((mkRat (8879) 40000), (mkRat (692289) 1000000)), ((mkRat (57699) 500000), (mkRat (411191) 1000000)), ((mkRat (109683) 1000000), (mkRat (211589) 1000000)), ((mkRat (290587) 500000), (mkRat (76609) 100000)), ((mkRat (162281) 200000), 1), ((mkRat (3953) 8000), (mkRat (84079) 100000)), ((mkRat (150131) 250000), (mkRat (437141) 500000)), ((mkRat (760959) 1000000), 1), ((mkRat (270707) 500000), (mkRat (852061) 1000000)), ((mkRat (6549) 15625), (mkRat (101579) 125000))]
theorem bittt_node_rpmmpmpppStage1Cut13_checked : fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1CutBox12 bittt_node_rpmmpmpppStage1CutData13 = some bittt_node_rpmmpmpppStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1CutData14 : List Cut := (bittt_node_rpmmpmpppStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmmpmpppStage1CutBox14 : Box := [((mkRat (364889) 500000), 1), ((mkRat (206961) 500000), (mkRat (229977) 250000)), ((mkRat (25271) 250000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (49631) 125000)), ((mkRat (8879) 40000), (mkRat (691817) 1000000)), ((mkRat (57699) 500000), (mkRat (81811) 200000)), ((mkRat (22091) 200000), (mkRat (211589) 1000000)), ((mkRat (290587) 500000), (mkRat (76609) 100000)), ((mkRat (811907) 1000000), 1), ((mkRat (3953) 8000), (mkRat (84079) 100000)), ((mkRat (150131) 250000), (mkRat (437141) 500000)), ((mkRat (760959) 1000000), 1), ((mkRat (270707) 500000), (mkRat (852061) 1000000)), ((mkRat (6549) 15625), (mkRat (101579) 125000))]
theorem bittt_node_rpmmpmpppStage1Cut14_checked : fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1CutBox13 bittt_node_rpmmpmpppStage1CutData14 = some bittt_node_rpmmpmpppStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmmpmpppStage1CutData15 : List Cut := (bittt_node_rpmmpmpppStage1.coordinate.updates.drop 70).take 1
def bittt_node_rpmmpmpppStage1CutBox15 : Box := [((mkRat (364889) 500000), 1), ((mkRat (206961) 500000), (mkRat (229977) 250000)), ((mkRat (25271) 250000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (49631) 125000)), ((mkRat (8879) 40000), (mkRat (691817) 1000000)), ((mkRat (57699) 500000), (mkRat (81811) 200000)), ((mkRat (22091) 200000), (mkRat (211589) 1000000)), ((mkRat (290587) 500000), (mkRat (76609) 100000)), ((mkRat (811907) 1000000), 1), ((mkRat (3953) 8000), (mkRat (84079) 100000)), ((mkRat (150131) 250000), (mkRat (437141) 500000)), ((mkRat (761809) 1000000), 1), ((mkRat (270707) 500000), (mkRat (852061) 1000000)), ((mkRat (6549) 15625), (mkRat (101579) 125000))]
theorem bittt_node_rpmmpmpppStage1Cut15_checked : fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1CutBox14 bittt_node_rpmmpmpppStage1CutData15 = some bittt_node_rpmmpmpppStage1CutBox15 := by
  decide +kernel

theorem bittt_node_rpmmpmpppStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1.coordinate.updates = some bittt_node_rpmmpmpppStage1.coordinate.final := by
  let chunks := bittt_node_rpmmpmpppStage1CutData1 ++ (bittt_node_rpmmpmpppStage1CutData2 ++ (bittt_node_rpmmpmpppStage1CutData3 ++ (bittt_node_rpmmpmpppStage1CutData4 ++ (bittt_node_rpmmpmpppStage1CutData5 ++ (bittt_node_rpmmpmpppStage1CutData6 ++ (bittt_node_rpmmpmpppStage1CutData7 ++ (bittt_node_rpmmpmpppStage1CutData8 ++ (bittt_node_rpmmpmpppStage1CutData9 ++ (bittt_node_rpmmpmpppStage1CutData10 ++ (bittt_node_rpmmpmpppStage1CutData11 ++ (bittt_node_rpmmpmpppStage1CutData12 ++ (bittt_node_rpmmpmpppStage1CutData13 ++ (bittt_node_rpmmpmpppStage1CutData14 ++ (bittt_node_rpmmpmpppStage1CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmpppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmpppStage1CutBox15 = bittt_node_rpmmpmpppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1Input updates = some bittt_node_rpmmpmpppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmpppStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmmpmpppStage1Cut14_checked (bittt_node_rpmmpmpppStage1Cut15_checked))))))))))))))))

theorem bittt_node_rpmmpmpppStage1Coordinate_checked :
    bittt_node_rpmmpmpppStage1.coordinate.check .bittt bittt_node_rpmmpmpppStage1Input bittt_node_rpmmpmpppStage1Facts5 bittt_node_rpmmpmpppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmpppStage1Factors_checked bittt_node_rpmmpmpppStage1Cuts_checked

theorem bittt_node_rpmmpmpppStage1_checked : bittt_node_rpmmpmpppStage1.check .bittt bittt_node_rpmmpmpppStage1Input (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmpppStage1Signs_checked bittt_node_rpmmpmpppStage1Area_checked (bittt_node_rpmmpmpppStage1Records_eq ▸ bittt_node_rpmmpmpppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
