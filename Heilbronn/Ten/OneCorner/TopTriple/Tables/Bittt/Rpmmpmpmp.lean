module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpmpmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmpmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (1835739) 1133750000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 4, ((2, 4, 6), true)⟩ 8 4 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 7), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 0, ((0, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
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
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 1, 4, 6, 9⟩ ((5, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [6], ((mkRat (279) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (85989841211) 113375000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (652932303) 1000000000)))], #[⟨.relation (.fan (0, 1, 4) 6), [35, 16, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 5, 23, 2, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 0, 18, 5, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (94293) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 0, 18, 5, 42], ⟨areaIndex (0, 4, 8), true, ((mkRat (205391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 4⟩), [14, 8, 16, 4, 44], ⟨areaIndex (2, 4, 6), true, ((mkRat (79927) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [12, 6, 15, 2, 13, 5, 34], ⟨areaIndex (2, 4, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [2, 29, 45, 9, 5, 22, 36], ⟨areaIndex (3, 5, 6), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [42, 5, 0], ⟨areaIndex (0, 1, 3), true, ((mkRat (179301) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [23, 5, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [24, 5, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (145507) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [48, 14, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (172927) 500000))⟩⟩,
    ⟨.relation (.quad (0, 7, 4, 1) [5, 6] false), [35], ⟨areaIndex (0, 4, 7), true, ((mkRat (170789) 500000))⟩⟩,
    ⟨.relation (.anchorQuad true), [54], ⟨areaIndex (2, 3, 4), false, ((mkRat (327073) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 3, true⟩, [35, 16, 8, 1, 34, 37], ⟨areaIndex (0, 3, 6), false, ((mkRat (766901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [35, 16, 8, 1, 5, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (118629) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 7, true⟩, [35, 16, 8, 1, 55, 17], ⟨areaIndex (4, 6, 7), true, ((mkRat (100431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [36, 49, 7, 3, 53, 21, 24], ⟨areaIndex (3, 5, 8), true, ((mkRat (68003) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [57, 50, 9, 6, 55, 23, 59], ⟨areaIndex (4, 5, 7), true, ((mkRat (15299) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [39, 60, 11, 6, 5, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (20159) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 4, 6, false⟩, [39, 60, 11, 6, 8, 58, 30], ⟨areaIndex (4, 5, 6), true, ((mkRat (21387) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [40, 61, 10, 62, 5, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (97111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 2, 3, false⟩, [40, 61, 10, 62, 2, 45, 20], ⟨areaIndex (2, 3, 5), true, ((mkRat (24041) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 4, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (73) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (170789) 500000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 4, 8) false .box), ((mkRat (394577) 500000))⟩, ⟨.seed (.cost (2, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (85989841211) 113375000000))⟩⟩) ⟨areaIndex (3, 4, 8), areaIndex (2, 3, 8), areaIndex (2, 4, 8), (mkRat (22201) 15625)⟩, [24, 43], ⟨areaIndex (2, 4, 8), true, ((mkRat (15079) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [63, 16, 19], ⟨areaIndex (1, 4, 5), true, ((mkRat (58587) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 11, 64, 47, 39], ⟨areaIndex (0, 4, 5), true, ((mkRat (101673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 5, 23, 2, 56], ⟨areaIndex (0, 3, 7), true, ((mkRat (39703) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [5, 22, 58, 3, 8, 65, 57], ⟨areaIndex (2, 4, 5), true, ((mkRat (71031) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [2, 63, 45, 9, 5, 22, 36], ⟨areaIndex (3, 5, 6), true, ((mkRat (4979) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [61, 68, 10], ⟨areaIndex (0, 4, 7), true, ((mkRat (347663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 7, true⟩, [35, 16, 8, 1, 72, 17], ⟨areaIndex (4, 6, 7), true, ((mkRat (101837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [57, 71, 9, 64, 72, 23, 73], ⟨areaIndex (4, 5, 7), true, ((mkRat (3881) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [40, 74, 10, 68, 5, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (97727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 11, 75, 47, 39], ⟨areaIndex (0, 4, 5), true, ((mkRat (25451) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [74, 76, 10], ⟨areaIndex (0, 4, 7), true, ((mkRat (87511) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 7, true⟩, [35, 16, 8, 1, 77, 17], ⟨areaIndex (4, 6, 7), true, ((mkRat (102387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [57, 71, 9, 75, 77, 23, 78], ⟨areaIndex (4, 5, 7), true, ((mkRat (155961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [40, 79, 10, 76, 5, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (24437) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 11, 80, 47, 39], ⟨areaIndex (0, 4, 5), true, ((mkRat (6363) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [79, 81, 10], ⟨areaIndex (0, 4, 7), true, ((mkRat (350769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 7, true⟩, [35, 16, 8, 1, 82, 17], ⟨areaIndex (4, 6, 7), true, ((mkRat (20511) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [57, 71, 9, 80, 82, 23, 83], ⟨areaIndex (4, 5, 7), true, ((mkRat (156181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [40, 84, 10, 81, 5, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (97749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 11, 85, 47, 39], ⟨areaIndex (0, 4, 5), true, ((mkRat (101809) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 51 (0, 1, 3) false, [((mkRat (-179301) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 66 (2, 4, 8) false, [((mkRat (-15079) 100000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 23 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 24 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 31 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 67 (1, 4, 5) false, [((mkRat (-58587) 200000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 44 (0, 1, 6) false, [((mkRat (108211) 500000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 27 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 33 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 25 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 32 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 28 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 85 (0, 3, 5) true, [((mkRat (-97749) 1000000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 86 (0, 4, 5) false, [((mkRat (-101809) 1000000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 8 (0, 4, 6) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 10 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 11 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 57 (0, 3, 6) true, [((mkRat (766901) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 70 (2, 4, 5) true, [((mkRat (-71031) 500000), []), (1, [1]), (-1, [1, 5]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 22 (2, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 20 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 26 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 13 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 16 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 19 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩],
    [⟨0, 0, true, ((mkRat (179301) 500000))⟩,
    ⟨1, 0, true, ((mkRat (693303) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (279) 1000))⟩,
    ⟨2, 10, true, ((mkRat (42979) 100000))⟩,
    ⟨3, 8, true, ((mkRat (680281) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (239981) 500000))⟩,
    ⟨4, 10, true, ((mkRat (586607) 1000000))⟩,
    ⟨4, 11, true, ((mkRat (628209) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (845811) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (288863) 500000))⟩,
    ⟨7, 6, false, ((mkRat (312161) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (54779) 62500))⟩,
    ⟨9, 13, false, ((mkRat (218787) 250000))⟩,
    ⟨10, 12, true, ((mkRat (30049) 62500))⟩,
    ⟨10, 13, true, ((mkRat (23587) 62500))⟩,
    ⟨11, 13, false, ((mkRat (827861) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (861687) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (108271) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (8251) 62500))⟩,
    ⟨15, 6, false, ((mkRat (67999) 250000))⟩,
    ⟨15, 7, true, ((mkRat (231101) 500000))⟩,
    ⟨16, 5, true, ((mkRat (78181) 500000))⟩,
    ⟨17, 4, true, ((mkRat (184723) 1000000))⟩,
    ⟨18, 7, false, ((mkRat (438179) 500000))⟩,
    ⟨19, 4, false, ((mkRat (1529) 2000))⟩,
    ⟨20, 4, false, ((mkRat (763987) 1000000))⟩,
    ⟨21, 2, false, ((mkRat (248261) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (99259) 125000))⟩,
    ⟨22, 11, true, ((mkRat (185237) 250000))⟩,
    ⟨23, 1, true, ((mkRat (74921) 200000))⟩,
    ⟨24, 1, false, ((mkRat (929921) 1000000))⟩,
    ⟨25, 10, false, ((mkRat (54779) 62500))⟩,
    ⟨5, 9, false, ((mkRat (844343) 1000000))⟩,
    ⟨26, 4, false, ((mkRat (691517) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (246199) 500000))⟩,
    ⟨27, 7, false, ((mkRat (768899) 1000000))⟩,
    ⟨10, 12, true, ((mkRat (259187) 500000))⟩,
    ⟨10, 13, true, ((mkRat (395981) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (409667) 500000))⟩,
    ⟨12, 12, false, ((mkRat (428099) 500000))⟩,
    ⟨15, 6, false, ((mkRat (108211) 500000))⟩,
    ⟨16, 5, true, ((mkRat (9083) 50000))⟩,
    ⟨17, 4, true, ((mkRat (199563) 1000000))⟩,
    ⟨28, 7, true, ((mkRat (115709) 200000))⟩,
    ⟨20, 4, false, ((mkRat (320199) 500000))⟩,
    ⟨22, 8, true, ((mkRat (795239) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (46401) 62500))⟩,
    ⟨23, 2, true, ((mkRat (12501) 125000))⟩,
    ⟨24, 1, false, ((mkRat (464631) 500000))⟩,
    ⟨25, 10, false, ((mkRat (875057) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (48697) 100000))⟩,
    ⟨4, 10, true, ((mkRat (294501) 500000))⟩,
    ⟨5, 9, false, ((mkRat (33759) 40000))⟩,
    ⟨6, 5, false, ((mkRat (226719) 500000))⟩,
    ⟨10, 12, true, ((mkRat (527069) 1000000))⟩,
    ⟨10, 13, true, ((mkRat (408497) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (817331) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (10673) 12500))⟩,
    ⟨16, 5, true, ((mkRat (190181) 1000000))⟩,
    ⟨17, 4, true, ((mkRat (25627) 125000))⟩,
    ⟨28, 7, true, ((mkRat (479) 800))⟩,
    ⟨20, 4, false, ((mkRat (126399) 200000))⟩,
    ⟨21, 3, false, ((mkRat (49721) 125000))⟩,
    ⟨22, 8, true, ((mkRat (799553) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (749791) 1000000))⟩],
    [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (25627) 125000), (mkRat (126399) 200000)), ((mkRat (190181) 1000000), (mkRat (226719) 500000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (479) 800), (mkRat (768899) 1000000)), ((mkRat (799553) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (10673) 12500)), ((mkRat (408497) 1000000), (mkRat (817331) 1000000))]⟩⟩

def bittt_node_rpmmpmpmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-272510428929) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-2456522847) 12500000000)),
    .box (0, 4, 9) false ((mkRat (-25245110349) 125000000000)),
    .box (0, 6, 7) false ((mkRat (-2960776013) 10000000000)),
    .box (0, 6, 8) false ((mkRat (-54497179) 400000000)),
    .box (0, 6, 9) false ((mkRat (-34673538517) 250000000000)),
    .box (1, 2, 9) true ((mkRat (11296130393) 500000000000)),
    .box (1, 5, 7) true ((mkRat (-6138335601) 100000000000)),
    .box (1, 5, 8) true ((mkRat (-76430954269) 500000000000)),
    .box (1, 5, 9) true ((mkRat (85751051707) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (15224356243) 250000000000)),
    .box (2, 4, 6) true ((mkRat (-16934482221) 200000000000)),
    .box (2, 6, 7) false ((mkRat (-247398574409) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-246974393503) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (18052794027) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-1909463149) 25000000000)),
    .box (3, 5, 8) false ((mkRat (-3754574791) 40000000000)),
    .box (3, 5, 9) false ((mkRat (10724501777) 200000000000)),
    .box (3, 6, 8) false ((mkRat (-11187918601) 62500000000)),
    .box (4, 5, 7) true ((mkRat (-310734173) 3125000000)),
    .box (4, 5, 9) true ((mkRat (73212512707) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-24229484987) 200000000000)),
    .box (4, 6, 9) true ((mkRat (-504063063) 8000000000)),
    .box (5, 6, 7) false ((mkRat (-9570795483) 250000000000)),
    .box (5, 6, 8) false ((mkRat (-2478184373) 50000000000)),
    .box (5, 6, 9) false ((mkRat (57323035181) 1000000000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (252617204729) 1000000000000))],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (693303) 1000000))),
    (.cost (0, 1, 4) false [6], ((mkRat (279) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (17767275981) 125000000000))),
    (.floor (0, 1, 8) false, ((mkRat (204178426803) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (74921) 200000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (112656214819) 125000000000))),
    (.floor (0, 3, 7) true, ((mkRat (238709) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (532548474123) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (2319233761) 5000000000))),
    (.floor (0, 4, 8) false, ((mkRat (95617) 500000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (16140685807) 50000000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.floor (2, 6, 8) false, ((mkRat (246974393503) 1000000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (464631) 500000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (49721) 125000))),
    (.cap (0, 2, 4) true .box, ((mkRat (464631) 500000))),
    (.cap (0, 2, 6) true .box, ((mkRat (357254311269) 500000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (121512221) 125000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (95501662947) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (58818442999) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (86413537) 100000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (665865311) 1000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (280387807659) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (13567269139) 25000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (48596208093) 125000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (67055816443) 125000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [19, 6, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (164069) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [42, 22, 12], ⟨areaIndex (0, 1, 6), false, ((mkRat (26471) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [30, 20, 25], ⟨areaIndex (1, 2, 8), true, ((mkRat (216487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [8, 16, 9, 11, 48], ⟨areaIndex (0, 3, 5), true, ((mkRat (30671) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 17, 57, 14, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (14249) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [20, 1, 22, 54, 50], ⟨areaIndex (0, 1, 6), true, ((mkRat (6293) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 8, 31, 4, 46], ⟨areaIndex (2, 3, 4), true, ((mkRat (71833) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 10, 35, 8, 53], ⟨areaIndex (0, 3, 9), true, ((mkRat (248567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 1, 23, 8, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (242777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 1, 23, 8, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (7447) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [38, 1, 23, 13, 49], ⟨areaIndex (1, 4, 7), true, ((mkRat (103751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 4⟩), [20, 12, 22, 7, 55], ⟨areaIndex (2, 4, 6), true, ((mkRat (163367) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 7 8), [16, 56, 18, 19, 17, 21, 40], ⟨areaIndex (5, 7, 8), true, ((mkRat (2589) 25000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 35, 23, 61, 3, 33, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (65359) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 36, 60, 15, 8, 29, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (113881) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [20, 44, 55], ⟨areaIndex (0, 1, 2), false, ((mkRat (833277) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [22, 12, 59], ⟨areaIndex (0, 1, 4), true, ((mkRat (8959) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [31, 8, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (158057) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [16, 17, 66], ⟨areaIndex (0, 7, 8), true, ((mkRat (7239) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [65, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (349367) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [35, 67, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (158359) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [42, 22, 12, 59, 69, 43], ⟨areaIndex (0, 2, 6), false, ((mkRat (137911) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 3, true⟩, [42, 22, 12, 59, 41, 45], ⟨areaIndex (0, 3, 6), false, ((mkRat (759133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [42, 22, 12, 59, 5, 73], ⟨areaIndex (2, 4, 6), true, ((mkRat (42317) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [42, 22, 12, 59, 8, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (133739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 8, false⟩, [42, 22, 12, 59, 10, 74, 32], ⟨areaIndex (3, 6, 8), true, ((mkRat (347099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 7, true⟩, [42, 22, 12, 59, 13, 64], ⟨areaIndex (4, 6, 7), true, ((mkRat (66353) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [75, 29, 15, 6, 8, 60, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (262539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 8, false⟩, [75, 29, 15, 6, 10, 28, 79], ⟨areaIndex (3, 5, 8), true, ((mkRat (186551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [45, 81, 58, 57, 72, 34, 38], ⟨areaIndex (5, 7, 8), true, ((mkRat (29217) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [76, 68, 15, 57, 13, 31, 80], ⟨areaIndex (4, 5, 7), true, ((mkRat (12519) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [47, 82, 17, 57, 8, 63], ⟨areaIndex (0, 4, 5), true, ((mkRat (63947) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 4, 6, false⟩, [47, 82, 17, 57, 12, 78, 37], ⟨areaIndex (4, 5, 6), true, ((mkRat (55121) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [48, 84, 16, 85, 8, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (143779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 4, false⟩, [48, 84, 16, 85, 42, 52], ⟨areaIndex (1, 4, 5), false, ((mkRat (88407) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, true⟩, [88, 86, 24, 22, 70, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (14097) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [22, 12, 89], ⟨areaIndex (0, 1, 4), true, ((mkRat (37347) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [16, 17, 83], ⟨areaIndex (0, 7, 8), true, ((mkRat (66417) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [77, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (88817) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [86, 22, 24], ⟨areaIndex (1, 4, 5), true, ((mkRat (148121) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 17, 87, 63, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (33643) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 5, 6⟩), [22, 2, 24, 90, 88], ⟨areaIndex (0, 1, 6), true, ((mkRat (23191) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [92, 12, 22, 5, 42], ⟨areaIndex (2, 4, 6), true, ((mkRat (170647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 90, 23, 8, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (251063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 90, 23, 8, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (308047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 8⟩), [23, 12, 22, 98, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (46883) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [38, 90, 23, 13, 49], ⟨areaIndex (1, 4, 7), true, ((mkRat (106513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 7⟩), [31, 93, 81, 100, 51], ⟨areaIndex (4, 5, 7), true, ((mkRat (203827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [32, 93, 81, 23, 51], ⟨areaIndex (4, 5, 8), true, ((mkRat (19729) 100000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [92, 87, 93, 4, 19, 8, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (81223) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 8), [81, 91, 102, 71, 32, 16, 48], ⟨areaIndex (3, 5, 8), true, ((mkRat (203091) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [20, 75, 55], ⟨areaIndex (0, 1, 2), false, ((mkRat (808323) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [22, 12, 95], ⟨areaIndex (0, 1, 4), true, ((mkRat (60391) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [103, 6, 94], ⟨areaIndex (0, 2, 4), true, ((mkRat (195009) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [96, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (356647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [42, 22, 12, 95, 105, 43], ⟨areaIndex (0, 2, 6), false, ((mkRat (683721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [42, 22, 12, 95, 107, 108], ⟨areaIndex (2, 4, 6), true, ((mkRat (174573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [42, 22, 12, 95, 8, 97], ⟨areaIndex (3, 4, 6), true, ((mkRat (33677) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [109, 29, 15, 6, 8, 60, 111], ⟨areaIndex (3, 4, 5), true, ((mkRat (263817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [45, 112, 94, 87, 91, 34, 38], ⟨areaIndex (5, 7, 8), true, ((mkRat (31577) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [47, 104, 17, 87, 8, 98], ⟨areaIndex (0, 4, 5), true, ((mkRat (1089) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 4, 6, false⟩, [47, 104, 17, 87, 12, 111, 99], ⟨areaIndex (4, 5, 6), true, ((mkRat (2211) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [48, 101, 16, 114, 8, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (14679) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 4, false⟩, [48, 101, 16, 114, 42, 52], ⟨areaIndex (1, 4, 5), false, ((mkRat (176771) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, true⟩, [117, 115, 24, 22, 106, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (116819) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [22, 12, 118], ⟨areaIndex (0, 1, 4), true, ((mkRat (302819) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [103, 6, 114], ⟨areaIndex (0, 2, 4), true, ((mkRat (391571) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [16, 17, 113], ⟨areaIndex (0, 7, 8), true, ((mkRat (68777) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [110, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (360573) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [115, 22, 24], ⟨areaIndex (1, 4, 5), true, ((mkRat (5931) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [116, 119, 114, 0, 45], ⟨areaIndex (0, 1, 5), true, ((mkRat (142811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 17, 116, 98, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (13711) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 5, 6⟩), [22, 124, 24, 119, 117], ⟨areaIndex (0, 1, 6), true, ((mkRat (117223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [122, 12, 22, 120, 42], ⟨areaIndex (2, 4, 6), true, ((mkRat (87927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 119, 23, 8, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (252757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 119, 23, 8, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (155063) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 8⟩), [23, 12, 22, 129, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (23563) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [38, 119, 23, 13, 49], ⟨areaIndex (1, 4, 7), true, ((mkRat (53539) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 7⟩), [31, 123, 112, 131, 51], ⟨areaIndex (4, 5, 7), true, ((mkRat (204511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [32, 123, 112, 23, 51], ⟨areaIndex (4, 5, 8), true, ((mkRat (197667) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [122, 116, 123, 4, 19, 8, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (164323) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 8), [112, 121, 133, 71, 32, 16, 48], ⟨areaIndex (3, 5, 8), true, ((mkRat (103661) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [20, 109, 55], ⟨areaIndex (0, 1, 2), false, ((mkRat (802489) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [22, 12, 126], ⟨areaIndex (0, 1, 4), true, ((mkRat (303223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [134, 6, 125], ⟨areaIndex (0, 2, 4), true, ((mkRat (394433) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [127, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (180927) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [42, 22, 12, 126, 136, 43], ⟨areaIndex (0, 2, 6), false, ((mkRat (682357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [42, 22, 12, 126, 138, 139], ⟨areaIndex (2, 4, 6), true, ((mkRat (176823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [42, 22, 12, 126, 8, 128], ⟨areaIndex (3, 4, 6), true, ((mkRat (67453) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [140, 29, 15, 6, 8, 60, 142], ⟨areaIndex (3, 4, 5), true, ((mkRat (264111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [45, 143, 125, 116, 0, 137], ⟨areaIndex (0, 1, 5), true, ((mkRat (71787) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [45, 143, 125, 116, 121, 34, 38], ⟨areaIndex (5, 7, 8), true, ((mkRat (161163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [47, 135, 17, 116, 8, 129], ⟨areaIndex (0, 4, 5), true, ((mkRat (27487) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 4, 6, false⟩, [47, 135, 17, 116, 12, 142, 130], ⟨areaIndex (4, 5, 6), true, ((mkRat (27667) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [48, 132, 16, 146, 8, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (14727) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 4, false⟩, [48, 132, 16, 146, 42, 52], ⟨areaIndex (1, 4, 5), false, ((mkRat (353529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, true⟩, [149, 147, 24, 22, 137, 144], ⟨areaIndex (0, 1, 6), true, ((mkRat (23507) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [22, 12, 150], ⟨areaIndex (0, 1, 4), true, ((mkRat (60707) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [134, 6, 146], ⟨areaIndex (0, 2, 4), true, ((mkRat (197379) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [16, 17, 145], ⟨areaIndex (0, 7, 8), true, ((mkRat (347163) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [141, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (362823) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [147, 22, 24], ⟨areaIndex (1, 4, 5), true, ((mkRat (74167) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [148, 151, 146, 0, 45], ⟨areaIndex (0, 1, 5), true, ((mkRat (144003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 17, 148, 129, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (137593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 5, 6⟩), [22, 156, 24, 151, 149], ⟨areaIndex (0, 1, 6), true, ((mkRat (11773) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [154, 12, 22, 152, 42], ⟨areaIndex (2, 4, 6), true, ((mkRat (1417) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 151, 23, 8, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (253057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 151, 23, 8, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (155247) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 8⟩), [23, 12, 22, 161, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (47169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [38, 151, 23, 13, 49], ⟨areaIndex (1, 4, 7), true, ((mkRat (53589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 7⟩), [31, 155, 143, 163, 51], ⟨areaIndex (4, 5, 7), true, ((mkRat (102339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [32, 155, 143, 23, 51], ⟨areaIndex (4, 5, 8), true, ((mkRat (98889) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [154, 148, 155, 4, 19, 8, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (164839) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 8), [143, 153, 165, 71, 32, 16, 48], ⟨areaIndex (3, 5, 8), true, ((mkRat (104241) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [20, 140, 55], ⟨areaIndex (0, 1, 2), false, ((mkRat (6409) 8000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [22, 12, 158], ⟨areaIndex (0, 1, 4), true, ((mkRat (30373) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [166, 6, 157], ⟨areaIndex (0, 2, 4), true, ((mkRat (49429) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [159, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (581) 1600))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [42, 22, 12, 158, 168, 43], ⟨areaIndex (0, 2, 6), false, ((mkRat (341019) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [42, 22, 12, 158, 170, 171], ⟨areaIndex (2, 4, 6), true, ((mkRat (88677) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [42, 22, 12, 158, 8, 160], ⟨areaIndex (3, 4, 6), true, ((mkRat (134941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [172, 29, 15, 6, 8, 60, 174], ⟨areaIndex (3, 4, 5), true, ((mkRat (264177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [45, 175, 157, 148, 0, 169], ⟨areaIndex (0, 1, 5), true, ((mkRat (28829) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [45, 175, 157, 148, 153, 34, 38], ⟨areaIndex (5, 7, 8), true, ((mkRat (162071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [47, 167, 17, 148, 8, 161], ⟨areaIndex (0, 4, 5), true, ((mkRat (2753) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 4, 6, false⟩, [47, 167, 17, 148, 12, 174, 162], ⟨areaIndex (4, 5, 6), true, ((mkRat (110689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [48, 164, 16, 178, 8, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (36837) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 4, false⟩, [48, 164, 16, 178, 42, 52], ⟨areaIndex (1, 4, 5), false, ((mkRat (353527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, true⟩, [181, 179, 24, 22, 169, 176], ⟨areaIndex (0, 1, 6), true, ((mkRat (117819) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [22, 12, 182], ⟨areaIndex (0, 1, 4), true, ((mkRat (303819) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [166, 6, 178], ⟨areaIndex (0, 2, 4), true, ((mkRat (395489) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [16, 17, 177], ⟨areaIndex (0, 7, 8), true, ((mkRat (348071) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [173, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (181677) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [179, 22, 24], ⟨areaIndex (1, 4, 5), true, ((mkRat (296689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [180, 183, 178, 0, 45], ⟨areaIndex (0, 1, 5), true, ((mkRat (4507) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 17, 180, 161, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (34419) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 5, 6⟩), [22, 188, 24, 183, 181], ⟨areaIndex (0, 1, 6), true, ((mkRat (117863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [186, 12, 22, 184, 42], ⟨areaIndex (2, 4, 6), true, ((mkRat (177421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 183, 23, 8, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (31647) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 183, 23, 8, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (3883) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 8⟩), [23, 12, 22, 193, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (23593) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [38, 183, 23, 13, 49], ⟨areaIndex (1, 4, 7), true, ((mkRat (53609) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 7⟩), [31, 187, 175, 195, 51], ⟨areaIndex (4, 5, 7), true, ((mkRat (102361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [32, 187, 175, 23, 51], ⟨areaIndex (4, 5, 8), true, ((mkRat (989) 5000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [186, 180, 187, 4, 19, 8, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (164947) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 8), [175, 185, 197, 71, 32, 16, 48], ⟨areaIndex (3, 5, 8), true, ((mkRat (104397) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [20, 172, 55], ⟨areaIndex (0, 1, 2), false, ((mkRat (400403) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [22, 12, 190], ⟨areaIndex (0, 1, 4), true, ((mkRat (303863) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [198, 6, 189], ⟨areaIndex (0, 2, 4), true, ((mkRat (395623) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [191, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (363421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [42, 22, 12, 190, 200, 43], ⟨areaIndex (0, 2, 6), false, ((mkRat (681963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [42, 22, 12, 190, 202, 203], ⟨areaIndex (2, 4, 6), true, ((mkRat (44367) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [42, 22, 12, 190, 8, 192], ⟨areaIndex (3, 4, 6), true, ((mkRat (26991) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [204, 29, 15, 6, 8, 60, 206], ⟨areaIndex (3, 4, 5), true, ((mkRat (132097) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [45, 207, 189, 180, 0, 201], ⟨areaIndex (0, 1, 5), true, ((mkRat (144249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [45, 207, 189, 180, 185, 34, 38], ⟨areaIndex (5, 7, 8), true, ((mkRat (81161) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [47, 199, 17, 180, 8, 193], ⟨areaIndex (0, 4, 5), true, ((mkRat (137699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 4, 6, false⟩, [47, 199, 17, 180, 12, 206, 194], ⟨areaIndex (4, 5, 6), true, ((mkRat (110697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [48, 196, 16, 210, 8, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (73683) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 4, false⟩, [48, 196, 16, 210, 42, 52], ⟨areaIndex (1, 4, 5), false, ((mkRat (176763) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, true⟩, [213, 211, 24, 22, 201, 208], ⟨areaIndex (0, 1, 6), true, ((mkRat (58941) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 4, 5, false⟩, [213, 211, 24, 22, 213], ⟨areaIndex (4, 5, 6), false, ((mkRat (83763) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [22, 12, 214], ⟨areaIndex (0, 1, 4), true, ((mkRat (151941) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [198, 6, 210], ⟨areaIndex (0, 2, 4), true, ((mkRat (197823) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [16, 17, 209], ⟨areaIndex (0, 7, 8), true, ((mkRat (174161) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [205, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (90867) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [211, 22, 24], ⟨areaIndex (1, 4, 5), true, ((mkRat (296697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [212, 216, 210, 0, 45], ⟨areaIndex (0, 1, 5), true, ((mkRat (72137) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 17, 212, 193, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (27541) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 5, 6⟩), [22, 221, 24, 216, 213], ⟨areaIndex (0, 1, 6), true, ((mkRat (117893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [219, 12, 22, 217, 42], ⟨areaIndex (2, 4, 6), true, ((mkRat (44371) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 216, 23, 8, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (253203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 216, 23, 8, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (19417) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 8⟩), [23, 12, 22, 226, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (4719) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [38, 216, 23, 13, 49], ⟨areaIndex (1, 4, 7), true, ((mkRat (107227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 7⟩), [31, 220, 207, 228, 51], ⟨areaIndex (4, 5, 7), true, ((mkRat (204733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [32, 220, 207, 23, 51], ⟨areaIndex (4, 5, 8), true, ((mkRat (197807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 4, 5⟩), [215, 55, 24, 12, 22], ⟨areaIndex (0, 5, 6), false, ((mkRat (28847) 100000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [219, 212, 220, 4, 19, 8, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (164971) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 8), [207, 218, 230, 71, 32, 16, 48], ⟨areaIndex (3, 5, 8), true, ((mkRat (2611) 12500))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [20, 204, 55], ⟨areaIndex (0, 1, 2), false, ((mkRat (800731) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [22, 12, 223], ⟨areaIndex (0, 1, 4), true, ((mkRat (303893) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 55, 231], ⟨areaIndex (0, 1, 5), false, ((mkRat (203619) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [232, 6, 222], ⟨areaIndex (0, 2, 4), true, ((mkRat (98919) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [215, 12, 231], ⟨areaIndex (0, 4, 5), false, ((mkRat (90749) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [224, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (90871) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [42, 22, 12, 223, 234, 43], ⟨areaIndex (0, 2, 6), false, ((mkRat (340973) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [42, 22, 12, 223, 237, 239], ⟨areaIndex (2, 4, 6), true, ((mkRat (35499) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [42, 22, 12, 223, 8, 225], ⟨areaIndex (3, 4, 6), true, ((mkRat (67479) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [240, 29, 15, 6, 8, 60, 242], ⟨areaIndex (3, 4, 5), true, ((mkRat (132099) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [45, 243, 222, 212, 0, 235], ⟨areaIndex (0, 1, 5), true, ((mkRat (3607) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [45, 243, 222, 212, 218, 34, 38], ⟨areaIndex (5, 7, 8), true, ((mkRat (162391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [47, 233, 17, 212, 8, 226], ⟨areaIndex (0, 4, 5), true, ((mkRat (13771) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 4, 6, false⟩, [47, 233, 17, 212, 12, 242, 227], ⟨areaIndex (4, 5, 6), true, ((mkRat (110699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [48, 229, 16, 246, 8, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (14737) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, true⟩, [213, 247, 24, 22, 235, 244], ⟨areaIndex (0, 1, 6), true, ((mkRat (58949) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [22, 12, 249], ⟨areaIndex (0, 1, 4), true, ((mkRat (151949) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [232, 6, 246], ⟨areaIndex (0, 2, 4), true, ((mkRat (395681) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [16, 17, 245], ⟨areaIndex (0, 7, 8), true, ((mkRat (348391) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [241, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (72699) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [247, 22, 24], ⟨areaIndex (1, 4, 5), true, ((mkRat (296699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [248, 250, 246, 0, 45], ⟨areaIndex (0, 1, 5), true, ((mkRat (72143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 17, 248, 226, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (137711) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 5, 6⟩), [22, 255, 24, 250, 213], ⟨areaIndex (0, 1, 6), true, ((mkRat (117901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [253, 12, 22, 251, 42], ⟨areaIndex (2, 4, 6), true, ((mkRat (88749) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 250, 23, 8, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (25321) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 250, 23, 8, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (310681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [38, 250, 23, 13, 49], ⟨areaIndex (1, 4, 7), true, ((mkRat (107229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 7⟩), [31, 254, 243, 261, 51], ⟨areaIndex (4, 5, 7), true, ((mkRat (3199) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [32, 254, 243, 23, 51], ⟨areaIndex (4, 5, 8), true, ((mkRat (197809) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [253, 248, 254, 4, 19, 8, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (164977) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 8), [243, 252, 263, 71, 32, 16, 48], ⟨areaIndex (3, 5, 8), true, ((mkRat (26113) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [20, 240, 55], ⟨areaIndex (0, 1, 2), false, ((mkRat (400357) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [22, 12, 257], ⟨areaIndex (0, 1, 4), true, ((mkRat (303901) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [264, 6, 256], ⟨areaIndex (0, 2, 4), true, ((mkRat (49461) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [258, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (181749) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 2, true⟩, [42, 22, 12, 257, 266, 43], ⟨areaIndex (0, 2, 6), false, ((mkRat (340971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [42, 22, 12, 257, 268, 269], ⟨areaIndex (2, 4, 6), true, ((mkRat (177501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [42, 22, 12, 257, 8, 259], ⟨areaIndex (3, 4, 6), true, ((mkRat (134959) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [270, 29, 15, 6, 8, 60, 272], ⟨areaIndex (3, 4, 5), true, ((mkRat (264199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [45, 273, 256, 248, 0, 267], ⟨areaIndex (0, 1, 5), true, ((mkRat (144287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [47, 265, 17, 248, 8, 260], ⟨areaIndex (0, 4, 5), true, ((mkRat (137713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [48, 262, 16, 275, 8, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (147371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, true⟩, [213, 247, 24, 22, 267, 274], ⟨areaIndex (0, 1, 6), true, ((mkRat (58951) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [22, 12, 277], ⟨areaIndex (0, 1, 4), true, ((mkRat (151951) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [271, 20, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (363501) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [279, 276, 254, 4, 19, 8, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (82489) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [280, 6, 275], ⟨areaIndex (0, 2, 4), true, ((mkRat (395691) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 281 (0, 2, 4) true, [((mkRat (-395691) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 278 (0, 1, 4) false, [((mkRat (-151951) 500000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 27 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 34 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 31 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 32 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 38 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 236 (0, 1, 5) false, [((mkRat (203619) 500000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 254 (1, 4, 5) false, [((mkRat (-296699) 1000000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 20 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 22 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 277 (0, 1, 6) false, [((mkRat (-58951) 500000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 33 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 39 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 35 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 238 (0, 4, 5) false, [((mkRat (90749) 250000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 12 (0, 4, 6) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 16 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 17 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 24 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 23 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩],
    [⟨0, 2, true, ((mkRat (100079) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (395691) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (382009) 500000))⟩,
    ⟨2, 3, true, ((mkRat (151951) 500000))⟩,
    ⟨3, 1, false, ((mkRat (927421) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (874983) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (125221) 250000))⟩,
    ⟨6, 10, true, ((mkRat (613929) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (837151) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (266511) 500000))⟩,
    ⟨9, 5, false, ((mkRat (83583) 250000))⟩,
    ⟨10, 6, true, ((mkRat (115799) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (191549) 250000))⟩,
    ⟨12, 6, true, ((mkRat (58951) 500000))⟩,
    ⟨13, 12, true, ((mkRat (27427) 50000))⟩,
    ⟨13, 13, true, ((mkRat (422637) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (809167) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (106481) 125000))⟩,
    ⟨16, 4, false, ((mkRat (495983) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (211769) 1000000))⟩,
    ⟨18, 4, false, ((mkRat (481813) 1000000))⟩,
    ⟨18, 5, true, ((mkRat (195689) 1000000))⟩,
    ⟨19, 4, true, ((mkRat (213139) 1000000))⟩,
    ⟨20, 5, false, ((mkRat (41227) 125000))⟩,
    ⟨20, 6, true, ((mkRat (161791) 1000000))⟩,
    ⟨20, 7, true, ((mkRat (635677) 1000000))⟩,
    ⟨21, 2, false, ((mkRat (221369) 1000000))⟩,
    ⟨21, 3, false, ((mkRat (397721) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (825457) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (15487) 20000))⟩,
    ⟨0, 1, true, ((mkRat (420113) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (50139) 500000))⟩,
    ⟨2, 0, true, ((mkRat (191027) 250000))⟩,
    ⟨3, 1, false, ((mkRat (22793) 25000))⟩,
    ⟨4, 10, false, ((mkRat (13653) 15625))⟩,
    ⟨5, 9, true, ((mkRat (501083) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (613997) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (836811) 1000000))⟩,
    ⟨23, 0, false, ((mkRat (198633) 200000))⟩,
    ⟨9, 3, true, ((mkRat (322021) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (151939) 500000))⟩,
    ⟨11, 7, false, ((mkRat (762973) 1000000))⟩,
    ⟨13, 12, true, ((mkRat (569187) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (434057) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (160667) 200000))⟩,
    ⟨15, 12, false, ((mkRat (169963) 200000))⟩,
    ⟨17, 3, true, ((mkRat (41743) 125000))⟩,
    ⟨17, 6, false, ((mkRat (210451) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (640627) 1000000))⟩,
    ⟨18, 4, false, ((mkRat (84169) 200000))⟩,
    ⟨18, 5, true, ((mkRat (999) 5000))⟩,
    ⟨19, 4, true, ((mkRat (53919) 250000))⟩,
    ⟨20, 6, true, ((mkRat (165237) 1000000))⟩,
    ⟨20, 7, true, ((mkRat (644673) 1000000))⟩,
    ⟨21, 2, false, ((mkRat (186249) 1000000))⟩,
    ⟨21, 3, false, ((mkRat (99397) 250000))⟩,
    ⟨22, 8, true, ((mkRat (427939) 500000))⟩,
    ⟨22, 11, true, ((mkRat (805317) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (499331) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (20401) 200000))⟩,
    ⟨2, 0, true, ((mkRat (191091) 250000))⟩,
    ⟨3, 1, false, ((mkRat (224577) 250000))⟩,
    ⟨4, 10, false, ((mkRat (218359) 250000))⟩,
    ⟨5, 9, true, ((mkRat (65111) 125000))⟩,
    ⟨6, 10, true, ((mkRat (161159) 250000))⟩,
    ⟨7, 9, false, ((mkRat (25863) 31250))⟩,
    ⟨23, 0, false, ((mkRat (38689) 40000))⟩,
    ⟨9, 3, true, ((mkRat (69977) 200000))⟩,
    ⟨9, 5, false, ((mkRat (267537) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (750663) 1000000))⟩,
    ⟨13, 12, true, ((mkRat (595827) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (90501) 200000))⟩,
    ⟨14, 13, false, ((mkRat (158347) 200000))⟩,
    ⟨15, 12, false, ((mkRat (847037) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (41091) 200000))⟩,
    ⟨17, 7, true, ((mkRat (649509) 1000000))⟩,
    ⟨18, 4, false, ((mkRat (83769) 250000))⟩,
    ⟨18, 5, true, ((mkRat (205343) 1000000))⟩,
    ⟨18, 9, false, ((mkRat (101157) 125000))⟩,
    ⟨19, 4, true, ((mkRat (225371) 1000000))⟩,
    ⟨20, 6, true, ((mkRat (34377) 200000))⟩,
    ⟨20, 7, true, ((mkRat (166849) 250000))⟩,
    ⟨21, 2, false, ((mkRat (20787) 125000))⟩,
    ⟨21, 3, false, ((mkRat (396429) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (876771) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (165957) 200000))⟩],
    [((mkRat (191091) 250000), (mkRat (38689) 40000)), ((mkRat (499331) 1000000), (mkRat (224577) 250000)), ((mkRat (20401) 200000), (mkRat (20787) 125000)), ((mkRat (69977) 200000), (mkRat (396429) 1000000)), ((mkRat (225371) 1000000), (mkRat (83769) 250000)), ((mkRat (205343) 1000000), (mkRat (267537) 1000000)), ((mkRat (34377) 200000), (mkRat (41091) 200000)), ((mkRat (166849) 250000), (mkRat (750663) 1000000)), ((mkRat (876771) 1000000), 1), ((mkRat (65111) 125000), (mkRat (101157) 125000)), ((mkRat (161159) 250000), (mkRat (218359) 250000)), ((mkRat (165957) 200000), 1), ((mkRat (595827) 1000000), (mkRat (847037) 1000000)), ((mkRat (90501) 200000), (mkRat (158347) 200000))]⟩⟩

def bittt_node_rpmmpmpmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-15830741383) 25000000000)),
    .box (0, 3, 9) true ((mkRat (-38955766881) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-56392057137) 200000000000)),
    .box (0, 6, 7) false ((mkRat (-104721941709) 250000000000)),
    .box (0, 6, 8) false ((mkRat (-14048280491) 62500000000)),
    .box (0, 6, 9) false ((mkRat (-234986642067) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-22784335263) 200000000000)),
    .box (1, 3, 5) false ((mkRat (-68721598929) 250000000000)),
    .box (1, 3, 9) true ((mkRat (37504876717) 1000000000000)),
    .box (1, 5, 6) true ((mkRat (-4950092469) 250000000000)),
    .box (1, 5, 7) true ((mkRat (-354020541441) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-335016566163) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-38305294929) 200000000000)),
    .box (1, 6, 7) true ((mkRat (38010722109) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-20077046421) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (27954782559) 500000000000)),
    .box (1, 8, 9) false ((mkRat (82239841) 25000000000)),
    .box (2, 4, 5) true ((mkRat (-62136332749) 500000000000)),
    .box (2, 4, 6) true ((mkRat (-90846208651) 500000000000)),
    .box (2, 4, 9) false ((mkRat (15075648621) 200000000000)),
    .box (2, 5, 6) false ((mkRat (-11009604739) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-4076578009) 25000000000)),
    .box (2, 5, 8) false ((mkRat (-16613369979) 100000000000)),
    .box (2, 5, 9) false ((mkRat (-94140986903) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-344731784433) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-8520746811) 25000000000)),
    .box (2, 6, 9) false ((mkRat (-43229075931) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-488531505781) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-50649044139) 125000000000)),
    .box (3, 5, 9) false ((mkRat (-149388354423) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-319508872917) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (4389716793) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-181767729489) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-158829339819) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-15619417791) 100000000000)),
    .box (4, 6, 9) true ((mkRat (-22372624809) 250000000000)),
    .box (5, 6, 7) false ((mkRat (-1948759617) 7812500000)),
    .box (5, 6, 8) false ((mkRat (-178844614803) 1000000000000)),
    .box (5, 6, 9) false ((mkRat (-128239371237) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (19663970851) 1000000000000)),
    .capacity ⟨(1, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (169109320613) 250000000000)),
    .quadrilateral ⟨(1, 6, 7, 4), [], 9, ((6, 7, 9), false), ((mkRat (13525821729) 31250000000))⟩,
    .plucker ⟨7, 1, 3, 6, 9⟩ ((1, 7, 9), false),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((0, 8, 9), false),
    .capacity ⟨(0, 6, 7), [5], 9, ((0, 7, 9), false)⟩ false ((mkRat (16528254153) 25000000000)),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 5, 9), false),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((5, 7, 9), false)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (191091) 250000))),
    (.floor (0, 1, 6) false, ((mkRat (6569135307) 50000000000))),
    (.floor (0, 1, 8) false, ((mkRat (30796034469) 62500000000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (116759430377) 125000000000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 9) true, ((mkRat (38955766881) 125000000000))),
    (.floor (0, 4, 5) false, ((mkRat (119311574627) 1000000000000))),
    (.cost (0, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 8) false, ((mkRat (248207) 1000000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (62601608633) 200000000000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (488531505781) 1000000000000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (5, 6, 8) false, ((mkRat (178844614803) 1000000000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (15337441581) 40000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (8448091351) 10000000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (32771014493) 40000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (38572399223) 40000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (48909606229) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (143964194829) 200000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (46712195241) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (20443727553) 25000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (27548491523) 40000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (498214316011) 1000000000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (156507117639) 500000000000))),
    (.cap (1, 4, 9) false .box, ((mkRat (323222362043) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (94029236049) 200000000000))),
    (.cap (4, 5, 9) true .box, ((mkRat (231618054647) 500000000000)))], #[⟨.relation (.fan (0, 1, 4) 6), [16, 8, 1], ⟨areaIndex (0, 1, 4), true, ((mkRat (158691) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [27, 16, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (197437) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [24, 6, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (248823) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [32, 24, 13], ⟨areaIndex (0, 3, 9), false, ((mkRat (533821) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [33, 25, 6], ⟨areaIndex (0, 8, 9), false, ((mkRat (264799) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [45, 11, 12], ⟨areaIndex (5, 8, 9), false, ((mkRat (171799) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [18, 19, 26], ⟨areaIndex (1, 5, 8), true, ((mkRat (91211) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [2, 12, 3, 11, 45], ⟨areaIndex (0, 1, 5), true, ((mkRat (52099) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 10, 43, 7, 34], ⟨areaIndex (0, 3, 5), true, ((mkRat (178837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [31, 34, 4, 10, 43], ⟨areaIndex (0, 4, 5), false, ((mkRat (22729) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 49, 9, 33], ⟨areaIndex (0, 4, 5), true, ((mkRat (8781) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [4, 12, 6, 51, 35], ⟨areaIndex (0, 3, 5), true, ((mkRat (189707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [4, 12, 6, 51, 31], ⟨areaIndex (0, 4, 9), true, ((mkRat (534267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [5, 12, 6, 11, 31], ⟨areaIndex (0, 8, 9), true, ((mkRat (9561) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 5, 6⟩), [16, 48, 18, 41, 37], ⟨areaIndex (0, 1, 6), true, ((mkRat (78107) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [18, 3, 20, 48, 42], ⟨areaIndex (1, 5, 9), true, ((mkRat (425061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [23, 0, 14, 6, 30], ⟨areaIndex (1, 3, 9), true, ((mkRat (87437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 8⟩), [22, 52, 21, 5, 30], ⟨areaIndex (3, 5, 8), true, ((mkRat (101619) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 5, 25, 4, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (70909) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [23, 58, 21, 25, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (88521) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 6⟩), [14, 8, 16, 4, 27], ⟨areaIndex (3, 4, 6), true, ((mkRat (37809) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [59, 41, 17, 4, 36], ⟨areaIndex (0, 4, 8), true, ((mkRat (355047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 5, 6⟩), [15, 8, 16, 51, 27], ⟨areaIndex (4, 5, 6), true, ((mkRat (50873) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [59, 15, 21, 17, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (62507) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [59, 16, 61, 17, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (54703) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 8, 9⟩), [47, 12, 56, 11, 46], ⟨areaIndex (0, 1, 5), true, ((mkRat (213799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [21, 12, 60, 51, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (143749) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 8, 9⟩), [64, 12, 67, 11, 46], ⟨areaIndex (0, 4, 5), true, ((mkRat (145489) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [18, 53, 20, 68, 56, 8, 27], ⟨areaIndex (5, 6, 9), true, ((mkRat (133983) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 4 8), [14, 11, 59, 66, 17, 52, 50], ⟨areaIndex (1, 3, 8), true, ((mkRat (94499) 200000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 8 9), [70, 12, 25, 66, 57, 11, 31], ⟨areaIndex (1, 8, 9), true, ((mkRat (40937) 125000))⟩⟩,
    ⟨.relation (.six 0 5 3 4 8 9), [59, 12, 25, 68, 23, 11, 31], ⟨areaIndex (4, 8, 9), true, ((mkRat (1241) 6250))⟩⟩,
    ⟨.relation (.six 0 9 1 4 5 6), [63, 3, 18, 53, 16, 12, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (205977) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 8 9), [62, 20, 72, 55, 54, 16, 35], ⟨areaIndex (1, 6, 8), true, ((mkRat (144623) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 5 8 9), [11, 20, 54, 18, 12, 74, 42], ⟨areaIndex (5, 8, 9), true, ((mkRat (36509) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 5 8 9), [46, 42, 11, 20, 12, 74, 18], ⟨areaIndex (0, 8, 9), false, ((mkRat (491829) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 4 5 8 9), [64, 20, 75, 16, 72, 18, 40], ⟨areaIndex (1, 6, 8), true, ((mkRat (18587) 125000))⟩⟩,
    ⟨.relation (.six 1 8 0 4 6 9), [8, 71, 73, 17, 53, 77, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (87719) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 5 8 9), [11, 78, 75, 8, 12, 65, 76], ⟨areaIndex (4, 5, 6), true, ((mkRat (109089) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 1 4 8 9), [17, 69, 72, 18, 71, 79, 38], ⟨areaIndex (5, 6, 8), true, ((mkRat (244763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [76, 11, 12], ⟨areaIndex (5, 8, 9), false, ((mkRat (305829) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [18, 77, 80], ⟨areaIndex (1, 5, 8), true, ((mkRat (486459) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [18, 20, 69], ⟨areaIndex (1, 5, 9), true, ((mkRat (226983) 500000))⟩⟩]⟩, .baryZero ⟨(0, 9, 1), 5, 5, 8, false⟩ [29, 83, 12, 66, 11, 82, 81]⟩

def bittt_node_rpmmpmpmpStage0Input : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rpmmpmpmpStage0Facts0 : List SFact := (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmmpmpmpStage0SignData1 : List SignStep := (bittt_node_rpmmpmpmpStage0.signs.drop 0).take 8
def bittt_node_rpmmpmpmpStage0Facts1 : List SFact := bittt_node_rpmmpmpmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmpStage0Facts0
theorem bittt_node_rpmmpmpmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts0 bittt_node_rpmmpmpmpStage0SignData1 = some bittt_node_rpmmpmpmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage0SignData2 : List SignStep := (bittt_node_rpmmpmpmpStage0.signs.drop 8).take 8
def bittt_node_rpmmpmpmpStage0Facts2 : List SFact := bittt_node_rpmmpmpmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmpStage0Facts1
theorem bittt_node_rpmmpmpmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts1 bittt_node_rpmmpmpmpStage0SignData2 = some bittt_node_rpmmpmpmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage0SignData3 : List SignStep := (bittt_node_rpmmpmpmpStage0.signs.drop 16).take 8
def bittt_node_rpmmpmpmpStage0Facts3 : List SFact := bittt_node_rpmmpmpmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmpStage0Facts2
theorem bittt_node_rpmmpmpmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts2 bittt_node_rpmmpmpmpStage0SignData3 = some bittt_node_rpmmpmpmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage0SignData4 : List SignStep := (bittt_node_rpmmpmpmpStage0.signs.drop 24).take 8
def bittt_node_rpmmpmpmpStage0Facts4 : List SFact := bittt_node_rpmmpmpmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmpStage0Facts3
theorem bittt_node_rpmmpmpmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts3 bittt_node_rpmmpmpmpStage0SignData4 = some bittt_node_rpmmpmpmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage0SignData5 : List SignStep := (bittt_node_rpmmpmpmpStage0.signs.drop 32).take 3
def bittt_node_rpmmpmpmpStage0Facts5 : List SFact := bittt_node_rpmmpmpmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmpStage0Facts4
theorem bittt_node_rpmmpmpmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts4 bittt_node_rpmmpmpmpStage0SignData5 = some bittt_node_rpmmpmpmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts0 bittt_node_rpmmpmpmpStage0.signs = some bittt_node_rpmmpmpmpStage0Facts5 := by
  let chunks := bittt_node_rpmmpmpmpStage0SignData1 ++ (bittt_node_rpmmpmpmpStage0SignData2 ++ (bittt_node_rpmmpmpmpStage0SignData3 ++ (bittt_node_rpmmpmpmpStage0SignData4 ++ (bittt_node_rpmmpmpmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmpmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts0 steps = some bittt_node_rpmmpmpmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmpmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmpmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmpmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmpmpStage0Signs4_checked (bittt_node_rpmmpmpmpStage0Signs5_checked)))))

theorem bittt_node_rpmmpmpmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmpmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmpmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmpmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmpmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmpmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage0Seeds5_checked :
    (listSlice bittt_node_rpmmpmpmpStage0.area.seeds (40,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage0Seeds_checked : bittt_node_rpmmpmpmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpmpStage0Seeds0_checked, bittt_node_rpmmpmpmpStage0Seeds1_checked, bittt_node_rpmmpmpmpStage0Seeds2_checked, bittt_node_rpmmpmpmpStage0Seeds3_checked, bittt_node_rpmmpmpmpStage0Seeds4_checked, bittt_node_rpmmpmpmpStage0Seeds5_checked]

def bittt_node_rpmmpmpmpStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨134, false, ((mkRat (85989841211) 113375000000))⟩,
    ⟨238, false, ((mkRat (652932303) 1000000000))⟩,
    ⟨16, false, ((mkRat (108211) 500000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨134, true, ((mkRat (94293) 500000))⟩,
    ⟨48, true, ((mkRat (205391) 1000000))⟩,
    ⟨246, true, ((mkRat (79927) 500000))⟩,
    ⟨245, true, ((mkRat (129833) 1000000))⟩,
    ⟨356, true, ((mkRat (24571) 250000))⟩,
    ⟨13, true, ((mkRat (179301) 500000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨38, true, ((mkRat (145507) 500000))⟩,
    ⟨124, true, ((mkRat (172927) 500000))⟩,
    ⟨47, true, ((mkRat (170789) 500000))⟩,
    ⟨234, false, ((mkRat (327073) 500000))⟩,
    ⟨36, false, ((mkRat (766901) 1000000))⟩,
    ⟨346, true, ((mkRat (118629) 500000))⟩,
    ⟨467, true, ((mkRat (100431) 1000000))⟩,
    ⟨358, true, ((mkRat (68003) 500000))⟩,
    ⟨457, true, ((mkRat (15299) 100000))⟩,
    ⟨45, true, ((mkRat (20159) 200000))⟩,
    ⟨456, true, ((mkRat (21387) 200000))⟩,
    ⟨35, true, ((mkRat (97111) 1000000))⟩,
    ⟨235, true, ((mkRat (24041) 250000))⟩,
    ⟨248, true, ((mkRat (15079) 100000))⟩,
    ⟨145, true, ((mkRat (58587) 200000))⟩,
    ⟨45, true, ((mkRat (101673) 1000000))⟩,
    ⟨37, true, ((mkRat (39703) 250000))⟩,
    ⟨245, true, ((mkRat (71031) 500000))⟩,
    ⟨356, true, ((mkRat (4979) 50000))⟩,
    ⟨47, true, ((mkRat (347663) 1000000))⟩,
    ⟨467, true, ((mkRat (101837) 1000000))⟩,
    ⟨457, true, ((mkRat (3881) 25000))⟩,
    ⟨35, true, ((mkRat (97727) 1000000))⟩,
    ⟨45, true, ((mkRat (25451) 250000))⟩,
    ⟨47, true, ((mkRat (87511) 250000))⟩,
    ⟨467, true, ((mkRat (102387) 1000000))⟩,
    ⟨457, true, ((mkRat (155961) 1000000))⟩,
    ⟨35, true, ((mkRat (24437) 250000))⟩,
    ⟨45, true, ((mkRat (6363) 62500))⟩,
    ⟨47, true, ((mkRat (350769) 1000000))⟩,
    ⟨467, true, ((mkRat (20511) 200000))⟩,
    ⟨457, true, ((mkRat (156181) 1000000))⟩,
    ⟨35, true, ((mkRat (97749) 1000000))⟩,
    ⟨45, true, ((mkRat (101809) 1000000))⟩]
theorem bittt_node_rpmmpmpmpStage0Records_eq : bittt_node_rpmmpmpmpStage0Records = bittt_node_rpmmpmpmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmpmpStage0Area0_checked :
    bittt_node_rpmmpmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 bittt_node_rpmmpmpmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage0Area1_checked :
    bittt_node_rpmmpmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 bittt_node_rpmmpmpmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage0Area2_checked :
    bittt_node_rpmmpmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 bittt_node_rpmmpmpmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage0Area3_checked :
    bittt_node_rpmmpmpmpStage0.area.checkSlice .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 bittt_node_rpmmpmpmpStage0Records (36,7) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage0Area_checked :
    bittt_node_rpmmpmpmpStage0.area.check .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmpmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 7)] bittt_node_rpmmpmpmpStage0Records_eq (by decide +kernel) bittt_node_rpmmpmpmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpmpStage0Area0_checked, bittt_node_rpmmpmpmpStage0Area1_checked, bittt_node_rpmmpmpmpStage0Area2_checked, bittt_node_rpmmpmpmpStage0Area3_checked]

theorem bittt_node_rpmmpmpmpStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmpmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 bittt_node_rpmmpmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmpmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 bittt_node_rpmmpmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage0Factors2_checked :
    (listSlice bittt_node_rpmmpmpmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 bittt_node_rpmmpmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage0Factors3_checked :
    (listSlice bittt_node_rpmmpmpmpStage0.coordinate.factors (24,5)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 bittt_node_rpmmpmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage0Factors_checked : bittt_node_rpmmpmpmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 bittt_node_rpmmpmpmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpmpStage0Factors0_checked, bittt_node_rpmmpmpmpStage0Factors1_checked, bittt_node_rpmmpmpmpStage0Factors2_checked, bittt_node_rpmmpmpmpStage0Factors3_checked]

def bittt_node_rpmmpmpmpStage0CutData1 : List Cut := (bittt_node_rpmmpmpmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmpmpStage0CutBox1 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (680281) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (42979) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmpmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0CutData1 = some bittt_node_rpmmpmpmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage0CutData2 : List Cut := (bittt_node_rpmmpmpmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmpmpStage0CutBox2 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (288863) 500000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmpmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage0CutBox1 bittt_node_rpmmpmpmpStage0CutData2 = some bittt_node_rpmmpmpmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage0CutData3 : List Cut := (bittt_node_rpmmpmpmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmpmpStage0CutBox3 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (288863) 500000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (30049) 62500), (mkRat (54779) 62500)), ((mkRat (23587) 62500), (mkRat (218787) 250000))]
theorem bittt_node_rpmmpmpmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage0CutBox2 bittt_node_rpmmpmpmpStage0CutData3 = some bittt_node_rpmmpmpmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage0CutData4 : List Cut := (bittt_node_rpmmpmpmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmpmpStage0CutBox4 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (8251) 62500), (mkRat (401739) 500000)), ((mkRat (108271) 1000000), (mkRat (288863) 500000)), ((mkRat (93) 1000), (mkRat (67999) 250000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (827861) 1000000))]
theorem bittt_node_rpmmpmpmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage0CutBox3 bittt_node_rpmmpmpmpStage0CutData4 = some bittt_node_rpmmpmpmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage0CutData5 : List Cut := (bittt_node_rpmmpmpmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmpmpStage0CutBox5 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (184723) 1000000), (mkRat (1529) 2000)), ((mkRat (78181) 500000), (mkRat (288863) 500000)), ((mkRat (93) 1000), (mkRat (67999) 250000)), ((mkRat (231101) 500000), (mkRat (438179) 500000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (827861) 1000000))]
theorem bittt_node_rpmmpmpmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage0CutBox4 bittt_node_rpmmpmpmpStage0CutData5 = some bittt_node_rpmmpmpmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage0CutData6 : List Cut := (bittt_node_rpmmpmpmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmpmpStage0CutBox6 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), 1), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (184723) 1000000), (mkRat (763987) 1000000)), ((mkRat (78181) 500000), (mkRat (288863) 500000)), ((mkRat (93) 1000), (mkRat (67999) 250000)), ((mkRat (231101) 500000), (mkRat (438179) 500000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (185237) 250000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (827861) 1000000))]
theorem bittt_node_rpmmpmpmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage0CutBox5 bittt_node_rpmmpmpmpStage0CutData6 = some bittt_node_rpmmpmpmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage0CutData7 : List Cut := (bittt_node_rpmmpmpmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmpmpStage0CutBox7 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (929921) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (184723) 1000000), (mkRat (691517) 1000000)), ((mkRat (78181) 500000), (mkRat (246199) 500000)), ((mkRat (93) 1000), (mkRat (67999) 250000)), ((mkRat (231101) 500000), (mkRat (438179) 500000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (827861) 1000000))]
theorem bittt_node_rpmmpmpmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmmpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage0CutBox6 bittt_node_rpmmpmpmpStage0CutData7 = some bittt_node_rpmmpmpmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage0CutData8 : List Cut := (bittt_node_rpmmpmpmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmpmpStage0CutBox8 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (929921) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (184723) 1000000), (mkRat (691517) 1000000)), ((mkRat (78181) 500000), (mkRat (246199) 500000)), ((mkRat (93) 1000), (mkRat (67999) 250000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (259187) 500000), (mkRat (428099) 500000)), ((mkRat (395981) 1000000), (mkRat (409667) 500000))]
theorem bittt_node_rpmmpmpmpStage0Cut8_checked : fastRefineBox (bittt_node_rpmmpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage0CutBox7 bittt_node_rpmmpmpmpStage0CutData8 = some bittt_node_rpmmpmpmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage0CutData9 : List Cut := (bittt_node_rpmmpmpmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmpmpStage0CutBox9 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (929921) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (199563) 1000000), (mkRat (320199) 500000)), ((mkRat (9083) 50000), (mkRat (246199) 500000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (115709) 200000), (mkRat (768899) 1000000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (259187) 500000), (mkRat (428099) 500000)), ((mkRat (395981) 1000000), (mkRat (409667) 500000))]
theorem bittt_node_rpmmpmpmpStage0Cut9_checked : fastRefineBox (bittt_node_rpmmpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage0CutBox8 bittt_node_rpmmpmpmpStage0CutData9 = some bittt_node_rpmmpmpmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage0CutData10 : List Cut := (bittt_node_rpmmpmpmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmpmpStage0CutBox10 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (199563) 1000000), (mkRat (320199) 500000)), ((mkRat (9083) 50000), (mkRat (246199) 500000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (115709) 200000), (mkRat (768899) 1000000)), ((mkRat (795239) 1000000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (875057) 1000000)), ((mkRat (46401) 62500), 1), ((mkRat (259187) 500000), (mkRat (428099) 500000)), ((mkRat (395981) 1000000), (mkRat (409667) 500000))]
theorem bittt_node_rpmmpmpmpStage0Cut10_checked : fastRefineBox (bittt_node_rpmmpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage0CutBox9 bittt_node_rpmmpmpmpStage0CutData10 = some bittt_node_rpmmpmpmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage0CutData11 : List Cut := (bittt_node_rpmmpmpmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmpmpStage0CutBox11 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (199563) 1000000), (mkRat (320199) 500000)), ((mkRat (9083) 50000), (mkRat (226719) 500000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (115709) 200000), (mkRat (768899) 1000000)), ((mkRat (795239) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (46401) 62500), 1), ((mkRat (527069) 1000000), (mkRat (428099) 500000)), ((mkRat (395981) 1000000), (mkRat (409667) 500000))]
theorem bittt_node_rpmmpmpmpStage0Cut11_checked : fastRefineBox (bittt_node_rpmmpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage0CutBox10 bittt_node_rpmmpmpmpStage0CutData11 = some bittt_node_rpmmpmpmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage0CutData12 : List Cut := (bittt_node_rpmmpmpmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmpmpStage0CutBox12 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (25627) 125000), (mkRat (320199) 500000)), ((mkRat (190181) 1000000), (mkRat (226719) 500000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (115709) 200000), (mkRat (768899) 1000000)), ((mkRat (795239) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (46401) 62500), 1), ((mkRat (527069) 1000000), (mkRat (10673) 12500)), ((mkRat (408497) 1000000), (mkRat (817331) 1000000))]
theorem bittt_node_rpmmpmpmpStage0Cut12_checked : fastRefineBox (bittt_node_rpmmpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage0CutBox11 bittt_node_rpmmpmpmpStage0CutData12 = some bittt_node_rpmmpmpmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage0CutData13 : List Cut := (bittt_node_rpmmpmpmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmpmpStage0CutBox13 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (25627) 125000), (mkRat (126399) 200000)), ((mkRat (190181) 1000000), (mkRat (226719) 500000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (479) 800), (mkRat (768899) 1000000)), ((mkRat (799553) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (10673) 12500)), ((mkRat (408497) 1000000), (mkRat (817331) 1000000))]
theorem bittt_node_rpmmpmpmpStage0Cut13_checked : fastRefineBox (bittt_node_rpmmpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage0CutBox12 bittt_node_rpmmpmpmpStage0CutData13 = some bittt_node_rpmmpmpmpStage0CutBox13 := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0.coordinate.updates = some bittt_node_rpmmpmpmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmpmpStage0CutData1 ++ (bittt_node_rpmmpmpmpStage0CutData2 ++ (bittt_node_rpmmpmpmpStage0CutData3 ++ (bittt_node_rpmmpmpmpStage0CutData4 ++ (bittt_node_rpmmpmpmpStage0CutData5 ++ (bittt_node_rpmmpmpmpStage0CutData6 ++ (bittt_node_rpmmpmpmpStage0CutData7 ++ (bittt_node_rpmmpmpmpStage0CutData8 ++ (bittt_node_rpmmpmpmpStage0CutData9 ++ (bittt_node_rpmmpmpmpStage0CutData10 ++ (bittt_node_rpmmpmpmpStage0CutData11 ++ (bittt_node_rpmmpmpmpStage0CutData12 ++ (bittt_node_rpmmpmpmpStage0CutData13))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmpmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmpmpStage0CutBox13 = bittt_node_rpmmpmpmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage0Input updates = some bittt_node_rpmmpmpmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmpmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage0Cut12_checked (bittt_node_rpmmpmpmpStage0Cut13_checked))))))))))))))

theorem bittt_node_rpmmpmpmpStage0Coordinate_checked :
    bittt_node_rpmmpmpmpStage0.coordinate.check .bittt bittt_node_rpmmpmpmpStage0Input bittt_node_rpmmpmpmpStage0Facts5 bittt_node_rpmmpmpmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmpmpStage0Factors_checked bittt_node_rpmmpmpmpStage0Cuts_checked

theorem bittt_node_rpmmpmpmpStage0_checked : bittt_node_rpmmpmpmpStage0.check .bittt bittt_node_rpmmpmpmpStage0Input (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmpmpStage0Signs_checked bittt_node_rpmmpmpmpStage0Area_checked (bittt_node_rpmmpmpmpStage0Records_eq ▸ bittt_node_rpmmpmpmpStage0Coordinate_checked)

def bittt_node_rpmmpmpmpStage1Input : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49721) 125000)), ((mkRat (25627) 125000), (mkRat (126399) 200000)), ((mkRat (190181) 1000000), (mkRat (226719) 500000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (479) 800), (mkRat (768899) 1000000)), ((mkRat (799553) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (10673) 12500)), ((mkRat (408497) 1000000), (mkRat (817331) 1000000))]

def bittt_node_rpmmpmpmpStage1Facts0 : List SFact := (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmmpmpmpStage1SignData1 : List SignStep := (bittt_node_rpmmpmpmpStage1.signs.drop 0).take 8
def bittt_node_rpmmpmpmpStage1Facts1 : List SFact := bittt_node_rpmmpmpmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmpStage1Facts0
theorem bittt_node_rpmmpmpmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts0 bittt_node_rpmmpmpmpStage1SignData1 = some bittt_node_rpmmpmpmpStage1Facts1 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1SignData2 : List SignStep := (bittt_node_rpmmpmpmpStage1.signs.drop 8).take 8
def bittt_node_rpmmpmpmpStage1Facts2 : List SFact := bittt_node_rpmmpmpmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmpStage1Facts1
theorem bittt_node_rpmmpmpmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts1 bittt_node_rpmmpmpmpStage1SignData2 = some bittt_node_rpmmpmpmpStage1Facts2 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1SignData3 : List SignStep := (bittt_node_rpmmpmpmpStage1.signs.drop 16).take 8
def bittt_node_rpmmpmpmpStage1Facts3 : List SFact := bittt_node_rpmmpmpmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmpStage1Facts2
theorem bittt_node_rpmmpmpmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts2 bittt_node_rpmmpmpmpStage1SignData3 = some bittt_node_rpmmpmpmpStage1Facts3 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1SignData4 : List SignStep := (bittt_node_rpmmpmpmpStage1.signs.drop 24).take 8
def bittt_node_rpmmpmpmpStage1Facts4 : List SFact := bittt_node_rpmmpmpmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmpStage1Facts3
theorem bittt_node_rpmmpmpmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts3 bittt_node_rpmmpmpmpStage1SignData4 = some bittt_node_rpmmpmpmpStage1Facts4 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1SignData5 : List SignStep := (bittt_node_rpmmpmpmpStage1.signs.drop 32).take 5
def bittt_node_rpmmpmpmpStage1Facts5 : List SFact := bittt_node_rpmmpmpmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmpStage1Facts4
theorem bittt_node_rpmmpmpmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts4 bittt_node_rpmmpmpmpStage1SignData5 = some bittt_node_rpmmpmpmpStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts0 bittt_node_rpmmpmpmpStage1.signs = some bittt_node_rpmmpmpmpStage1Facts5 := by
  let chunks := bittt_node_rpmmpmpmpStage1SignData1 ++ (bittt_node_rpmmpmpmpStage1SignData2 ++ (bittt_node_rpmmpmpmpStage1SignData3 ++ (bittt_node_rpmmpmpmpStage1SignData4 ++ (bittt_node_rpmmpmpmpStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmpmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts0 steps = some bittt_node_rpmmpmpmpStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmpmpStage1Signs1_checked (replaySigns_compose bittt_node_rpmmpmpmpStage1Signs2_checked (replaySigns_compose bittt_node_rpmmpmpmpStage1Signs3_checked (replaySigns_compose bittt_node_rpmmpmpmpStage1Signs4_checked (bittt_node_rpmmpmpmpStage1Signs5_checked)))))

theorem bittt_node_rpmmpmpmpStage1Seeds0_checked :
    (listSlice bittt_node_rpmmpmpmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Seeds1_checked :
    (listSlice bittt_node_rpmmpmpmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Seeds2_checked :
    (listSlice bittt_node_rpmmpmpmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Seeds3_checked :
    (listSlice bittt_node_rpmmpmpmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Seeds4_checked :
    (listSlice bittt_node_rpmmpmpmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Seeds5_checked :
    (listSlice bittt_node_rpmmpmpmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Seeds6_checked :
    (listSlice bittt_node_rpmmpmpmpStage1.area.seeds (48,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Seeds_checked : bittt_node_rpmmpmpmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpmpStage1Seeds0_checked, bittt_node_rpmmpmpmpStage1Seeds1_checked, bittt_node_rpmmpmpmpStage1Seeds2_checked, bittt_node_rpmmpmpmpStage1Seeds3_checked, bittt_node_rpmmpmpmpStage1Seeds4_checked, bittt_node_rpmmpmpmpStage1Seeds5_checked, bittt_node_rpmmpmpmpStage1Seeds6_checked]

def bittt_node_rpmmpmpmpStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (693303) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (17767275981) 125000000000))⟩,
    ⟨18, true, ((mkRat (204178426803) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (74921) 200000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (112656214819) 125000000000))⟩,
    ⟨37, true, ((mkRat (238709) 1000000))⟩,
    ⟨38, true, ((mkRat (532548474123) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (2319233761) 5000000000))⟩,
    ⟨48, true, ((mkRat (95617) 500000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (16140685807) 50000000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (246974393503) 1000000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (464631) 500000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (49721) 125000))⟩,
    ⟨24, false, ((mkRat (464631) 500000))⟩,
    ⟨26, false, ((mkRat (357254311269) 500000000000))⟩,
    ⟨34, false, ((mkRat (121512221) 125000000))⟩,
    ⟨37, false, ((mkRat (95501662947) 125000000000))⟩,
    ⟨38, false, ((mkRat (58818442999) 62500000000))⟩,
    ⟨47, false, ((mkRat (86413537) 100000000))⟩,
    ⟨48, false, ((mkRat (665865311) 1000000000))⟩,
    ⟨124, false, ((mkRat (280387807659) 500000000000))⟩,
    ⟨134, false, ((mkRat (13567269139) 25000000000))⟩,
    ⟨147, false, ((mkRat (48596208093) 125000000000))⟩,
    ⟨348, false, ((mkRat (67055816443) 125000000000))⟩,
    ⟨12, true, ((mkRat (164069) 500000))⟩,
    ⟨16, false, ((mkRat (26471) 125000))⟩,
    ⟨128, true, ((mkRat (216487) 500000))⟩,
    ⟨35, true, ((mkRat (30671) 250000))⟩,
    ⟨45, true, ((mkRat (14249) 125000))⟩,
    ⟨16, true, ((mkRat (6293) 62500))⟩,
    ⟨234, true, ((mkRat (71833) 500000))⟩,
    ⟨39, true, ((mkRat (248567) 1000000))⟩,
    ⟨134, true, ((mkRat (242777) 1000000))⟩,
    ⟨48, true, ((mkRat (7447) 25000))⟩,
    ⟨147, true, ((mkRat (103751) 1000000))⟩,
    ⟨246, true, ((mkRat (163367) 1000000))⟩,
    ⟨578, true, ((mkRat (2589) 25000))⟩,
    ⟨139, true, ((mkRat (65359) 500000))⟩,
    ⟨356, true, ((mkRat (113881) 1000000))⟩,
    ⟨12, false, ((mkRat (833277) 1000000))⟩,
    ⟨14, true, ((mkRat (8959) 31250))⟩,
    ⟨37, true, ((mkRat (158057) 500000))⟩,
    ⟨78, true, ((mkRat (7239) 25000))⟩,
    ⟨124, true, ((mkRat (349367) 1000000))⟩,
    ⟨138, true, ((mkRat (158359) 500000))⟩,
    ⟨26, false, ((mkRat (137911) 200000))⟩,
    ⟨36, false, ((mkRat (759133) 1000000))⟩,
    ⟨246, true, ((mkRat (42317) 250000))⟩,
    ⟨346, true, ((mkRat (133739) 500000))⟩,
    ⟨368, true, ((mkRat (347099) 1000000))⟩,
    ⟨467, true, ((mkRat (66353) 500000))⟩,
    ⟨345, true, ((mkRat (262539) 1000000))⟩,
    ⟨358, true, ((mkRat (186551) 1000000))⟩,
    ⟨578, true, ((mkRat (29217) 200000))⟩,
    ⟨457, true, ((mkRat (12519) 62500))⟩,
    ⟨45, true, ((mkRat (63947) 500000))⟩,
    ⟨456, true, ((mkRat (55121) 500000))⟩,
    ⟨35, true, ((mkRat (143779) 1000000))⟩,
    ⟨145, false, ((mkRat (88407) 250000))⟩,
    ⟨16, true, ((mkRat (14097) 125000))⟩,
    ⟨14, true, ((mkRat (37347) 125000))⟩,
    ⟨78, true, ((mkRat (66417) 200000))⟩,
    ⟨124, true, ((mkRat (88817) 250000))⟩,
    ⟨145, true, ((mkRat (148121) 500000))⟩,
    ⟨45, true, ((mkRat (33643) 250000))⟩,
    ⟨16, true, ((mkRat (23191) 200000))⟩,
    ⟨246, true, ((mkRat (170647) 1000000))⟩,
    ⟨134, true, ((mkRat (251063) 1000000))⟩,
    ⟨48, true, ((mkRat (308047) 1000000))⟩,
    ⟨468, true, ((mkRat (46883) 500000))⟩,
    ⟨147, true, ((mkRat (106513) 1000000))⟩,
    ⟨457, true, ((mkRat (203827) 1000000))⟩,
    ⟨458, true, ((mkRat (19729) 100000))⟩,
    ⟨245, true, ((mkRat (81223) 500000))⟩,
    ⟨358, true, ((mkRat (203091) 1000000))⟩,
    ⟨12, false, ((mkRat (808323) 1000000))⟩,
    ⟨14, true, ((mkRat (60391) 200000))⟩,
    ⟨24, true, ((mkRat (195009) 500000))⟩,
    ⟨124, true, ((mkRat (356647) 1000000))⟩,
    ⟨26, false, ((mkRat (683721) 1000000))⟩,
    ⟨246, true, ((mkRat (174573) 1000000))⟩,
    ⟨346, true, ((mkRat (33677) 125000))⟩,
    ⟨345, true, ((mkRat (263817) 1000000))⟩,
    ⟨578, true, ((mkRat (31577) 200000))⟩,
    ⟨45, true, ((mkRat (1089) 8000))⟩,
    ⟨456, true, ((mkRat (2211) 20000))⟩,
    ⟨35, true, ((mkRat (14679) 100000))⟩,
    ⟨145, false, ((mkRat (176771) 500000))⟩,
    ⟨16, true, ((mkRat (116819) 1000000))⟩,
    ⟨14, true, ((mkRat (302819) 1000000))⟩,
    ⟨24, true, ((mkRat (391571) 1000000))⟩,
    ⟨78, true, ((mkRat (68777) 200000))⟩,
    ⟨124, true, ((mkRat (360573) 1000000))⟩,
    ⟨145, true, ((mkRat (5931) 20000))⟩,
    ⟨15, true, ((mkRat (142811) 1000000))⟩,
    ⟨45, true, ((mkRat (13711) 100000))⟩,
    ⟨16, true, ((mkRat (117223) 1000000))⟩,
    ⟨246, true, ((mkRat (87927) 500000))⟩,
    ⟨134, true, ((mkRat (252757) 1000000))⟩,
    ⟨48, true, ((mkRat (155063) 500000))⟩,
    ⟨468, true, ((mkRat (23563) 250000))⟩,
    ⟨147, true, ((mkRat (53539) 500000))⟩,
    ⟨457, true, ((mkRat (204511) 1000000))⟩,
    ⟨458, true, ((mkRat (197667) 1000000))⟩,
    ⟨245, true, ((mkRat (164323) 1000000))⟩,
    ⟨358, true, ((mkRat (103661) 500000))⟩,
    ⟨12, false, ((mkRat (802489) 1000000))⟩,
    ⟨14, true, ((mkRat (303223) 1000000))⟩,
    ⟨24, true, ((mkRat (394433) 1000000))⟩,
    ⟨124, true, ((mkRat (180927) 500000))⟩,
    ⟨26, false, ((mkRat (682357) 1000000))⟩,
    ⟨246, true, ((mkRat (176823) 1000000))⟩,
    ⟨346, true, ((mkRat (67453) 250000))⟩,
    ⟨345, true, ((mkRat (264111) 1000000))⟩,
    ⟨15, true, ((mkRat (71787) 500000))⟩,
    ⟨578, true, ((mkRat (161163) 1000000))⟩,
    ⟨45, true, ((mkRat (27487) 200000))⟩,
    ⟨456, true, ((mkRat (27667) 250000))⟩,
    ⟨35, true, ((mkRat (14727) 100000))⟩,
    ⟨145, false, ((mkRat (353529) 1000000))⟩,
    ⟨16, true, ((mkRat (23507) 200000))⟩,
    ⟨14, true, ((mkRat (60707) 200000))⟩,
    ⟨24, true, ((mkRat (197379) 500000))⟩,
    ⟨78, true, ((mkRat (347163) 1000000))⟩,
    ⟨124, true, ((mkRat (362823) 1000000))⟩,
    ⟨145, true, ((mkRat (74167) 250000))⟩,
    ⟨15, true, ((mkRat (144003) 1000000))⟩,
    ⟨45, true, ((mkRat (137593) 1000000))⟩,
    ⟨16, true, ((mkRat (11773) 100000))⟩,
    ⟨246, true, ((mkRat (1417) 8000))⟩,
    ⟨134, true, ((mkRat (253057) 1000000))⟩,
    ⟨48, true, ((mkRat (155247) 500000))⟩,
    ⟨468, true, ((mkRat (47169) 500000))⟩,
    ⟨147, true, ((mkRat (53589) 500000))⟩,
    ⟨457, true, ((mkRat (102339) 500000))⟩,
    ⟨458, true, ((mkRat (98889) 500000))⟩,
    ⟨245, true, ((mkRat (164839) 1000000))⟩,
    ⟨358, true, ((mkRat (104241) 500000))⟩,
    ⟨12, false, ((mkRat (6409) 8000))⟩,
    ⟨14, true, ((mkRat (30373) 100000))⟩,
    ⟨24, true, ((mkRat (49429) 125000))⟩,
    ⟨124, true, ((mkRat (581) 1600))⟩,
    ⟨26, false, ((mkRat (341019) 500000))⟩,
    ⟨246, true, ((mkRat (88677) 500000))⟩,
    ⟨346, true, ((mkRat (134941) 500000))⟩,
    ⟨345, true, ((mkRat (264177) 1000000))⟩,
    ⟨15, true, ((mkRat (28829) 200000))⟩,
    ⟨578, true, ((mkRat (162071) 1000000))⟩,
    ⟨45, true, ((mkRat (2753) 20000))⟩,
    ⟨456, true, ((mkRat (110689) 1000000))⟩,
    ⟨35, true, ((mkRat (36837) 250000))⟩,
    ⟨145, false, ((mkRat (353527) 1000000))⟩,
    ⟨16, true, ((mkRat (117819) 1000000))⟩,
    ⟨14, true, ((mkRat (303819) 1000000))⟩,
    ⟨24, true, ((mkRat (395489) 1000000))⟩,
    ⟨78, true, ((mkRat (348071) 1000000))⟩,
    ⟨124, true, ((mkRat (181677) 500000))⟩,
    ⟨145, true, ((mkRat (296689) 1000000))⟩,
    ⟨15, true, ((mkRat (4507) 31250))⟩,
    ⟨45, true, ((mkRat (34419) 250000))⟩,
    ⟨16, true, ((mkRat (117863) 1000000))⟩,
    ⟨246, true, ((mkRat (177421) 1000000))⟩,
    ⟨134, true, ((mkRat (31647) 125000))⟩,
    ⟨48, true, ((mkRat (3883) 12500))⟩,
    ⟨468, true, ((mkRat (23593) 250000))⟩,
    ⟨147, true, ((mkRat (53609) 500000))⟩,
    ⟨457, true, ((mkRat (102361) 500000))⟩,
    ⟨458, true, ((mkRat (989) 5000))⟩,
    ⟨245, true, ((mkRat (164947) 1000000))⟩,
    ⟨358, true, ((mkRat (104397) 500000))⟩,
    ⟨12, false, ((mkRat (400403) 500000))⟩,
    ⟨14, true, ((mkRat (303863) 1000000))⟩,
    ⟨24, true, ((mkRat (395623) 1000000))⟩,
    ⟨124, true, ((mkRat (363421) 1000000))⟩,
    ⟨26, false, ((mkRat (681963) 1000000))⟩,
    ⟨246, true, ((mkRat (44367) 250000))⟩,
    ⟨346, true, ((mkRat (26991) 100000))⟩,
    ⟨345, true, ((mkRat (132097) 500000))⟩,
    ⟨15, true, ((mkRat (144249) 1000000))⟩,
    ⟨578, true, ((mkRat (81161) 500000))⟩,
    ⟨45, true, ((mkRat (137699) 1000000))⟩,
    ⟨456, true, ((mkRat (110697) 1000000))⟩,
    ⟨35, true, ((mkRat (73683) 500000))⟩,
    ⟨145, false, ((mkRat (176763) 500000))⟩,
    ⟨16, true, ((mkRat (58941) 500000))⟩,
    ⟨456, false, ((mkRat (83763) 500000))⟩,
    ⟨14, true, ((mkRat (151941) 500000))⟩,
    ⟨24, true, ((mkRat (197823) 500000))⟩,
    ⟨78, true, ((mkRat (174161) 500000))⟩,
    ⟨124, true, ((mkRat (90867) 250000))⟩,
    ⟨145, true, ((mkRat (296697) 1000000))⟩,
    ⟨15, true, ((mkRat (72137) 500000))⟩,
    ⟨45, true, ((mkRat (27541) 200000))⟩,
    ⟨16, true, ((mkRat (117893) 1000000))⟩,
    ⟨246, true, ((mkRat (44371) 250000))⟩,
    ⟨134, true, ((mkRat (253203) 1000000))⟩,
    ⟨48, true, ((mkRat (19417) 62500))⟩,
    ⟨468, true, ((mkRat (4719) 50000))⟩,
    ⟨147, true, ((mkRat (107227) 1000000))⟩,
    ⟨457, true, ((mkRat (204733) 1000000))⟩,
    ⟨458, true, ((mkRat (197807) 1000000))⟩,
    ⟨56, false, ((mkRat (28847) 100000))⟩,
    ⟨245, true, ((mkRat (164971) 1000000))⟩,
    ⟨358, true, ((mkRat (2611) 12500))⟩,
    ⟨12, false, ((mkRat (800731) 1000000))⟩,
    ⟨14, true, ((mkRat (303893) 1000000))⟩,
    ⟨15, false, ((mkRat (203619) 500000))⟩,
    ⟨24, true, ((mkRat (98919) 250000))⟩,
    ⟨45, false, ((mkRat (90749) 250000))⟩,
    ⟨124, true, ((mkRat (90871) 250000))⟩,
    ⟨26, false, ((mkRat (340973) 500000))⟩,
    ⟨246, true, ((mkRat (35499) 200000))⟩,
    ⟨346, true, ((mkRat (67479) 250000))⟩,
    ⟨345, true, ((mkRat (132099) 500000))⟩,
    ⟨15, true, ((mkRat (3607) 25000))⟩,
    ⟨578, true, ((mkRat (162391) 1000000))⟩,
    ⟨45, true, ((mkRat (13771) 100000))⟩,
    ⟨456, true, ((mkRat (110699) 1000000))⟩,
    ⟨35, true, ((mkRat (14737) 100000))⟩,
    ⟨16, true, ((mkRat (58949) 500000))⟩,
    ⟨14, true, ((mkRat (151949) 500000))⟩,
    ⟨24, true, ((mkRat (395681) 1000000))⟩,
    ⟨78, true, ((mkRat (348391) 1000000))⟩,
    ⟨124, true, ((mkRat (72699) 200000))⟩,
    ⟨145, true, ((mkRat (296699) 1000000))⟩,
    ⟨15, true, ((mkRat (72143) 500000))⟩,
    ⟨45, true, ((mkRat (137711) 1000000))⟩,
    ⟨16, true, ((mkRat (117901) 1000000))⟩,
    ⟨246, true, ((mkRat (88749) 500000))⟩,
    ⟨134, true, ((mkRat (25321) 100000))⟩,
    ⟨48, true, ((mkRat (310681) 1000000))⟩,
    ⟨147, true, ((mkRat (107229) 1000000))⟩,
    ⟨457, true, ((mkRat (3199) 15625))⟩,
    ⟨458, true, ((mkRat (197809) 1000000))⟩,
    ⟨245, true, ((mkRat (164977) 1000000))⟩,
    ⟨358, true, ((mkRat (26113) 125000))⟩,
    ⟨12, false, ((mkRat (400357) 500000))⟩,
    ⟨14, true, ((mkRat (303901) 1000000))⟩,
    ⟨24, true, ((mkRat (49461) 125000))⟩,
    ⟨124, true, ((mkRat (181749) 500000))⟩,
    ⟨26, false, ((mkRat (340971) 500000))⟩,
    ⟨246, true, ((mkRat (177501) 1000000))⟩,
    ⟨346, true, ((mkRat (134959) 500000))⟩,
    ⟨345, true, ((mkRat (264199) 1000000))⟩,
    ⟨15, true, ((mkRat (144287) 1000000))⟩,
    ⟨45, true, ((mkRat (137713) 1000000))⟩,
    ⟨35, true, ((mkRat (147371) 1000000))⟩,
    ⟨16, true, ((mkRat (58951) 500000))⟩,
    ⟨14, true, ((mkRat (151951) 500000))⟩,
    ⟨124, true, ((mkRat (363501) 1000000))⟩,
    ⟨245, true, ((mkRat (82489) 500000))⟩,
    ⟨24, true, ((mkRat (395691) 1000000))⟩]
theorem bittt_node_rpmmpmpmpStage1Records_eq : bittt_node_rpmmpmpmpStage1Records = bittt_node_rpmmpmpmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmpmpStage1Area0_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area1_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area2_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area3_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area4_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area5_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area6_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area7_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area8_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area9_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area10_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area11_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area12_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area13_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area14_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area15_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area16_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area17_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area18_checked :
    bittt_node_rpmmpmpmpStage1.area.checkSlice .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Area_checked :
    bittt_node_rpmmpmpmpStage1.area.check .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmpmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12)] bittt_node_rpmmpmpmpStage1Records_eq (by decide +kernel) bittt_node_rpmmpmpmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpmpStage1Area0_checked, bittt_node_rpmmpmpmpStage1Area1_checked, bittt_node_rpmmpmpmpStage1Area2_checked, bittt_node_rpmmpmpmpStage1Area3_checked, bittt_node_rpmmpmpmpStage1Area4_checked, bittt_node_rpmmpmpmpStage1Area5_checked, bittt_node_rpmmpmpmpStage1Area6_checked, bittt_node_rpmmpmpmpStage1Area7_checked, bittt_node_rpmmpmpmpStage1Area8_checked, bittt_node_rpmmpmpmpStage1Area9_checked, bittt_node_rpmmpmpmpStage1Area10_checked, bittt_node_rpmmpmpmpStage1Area11_checked, bittt_node_rpmmpmpmpStage1Area12_checked, bittt_node_rpmmpmpmpStage1Area13_checked, bittt_node_rpmmpmpmpStage1Area14_checked, bittt_node_rpmmpmpmpStage1Area15_checked, bittt_node_rpmmpmpmpStage1Area16_checked, bittt_node_rpmmpmpmpStage1Area17_checked, bittt_node_rpmmpmpmpStage1Area18_checked]

theorem bittt_node_rpmmpmpmpStage1Factors0_checked :
    (listSlice bittt_node_rpmmpmpmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Factors1_checked :
    (listSlice bittt_node_rpmmpmpmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Factors2_checked :
    (listSlice bittt_node_rpmmpmpmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Factors_checked : bittt_node_rpmmpmpmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpmpStage1Factors0_checked, bittt_node_rpmmpmpmpStage1Factors1_checked, bittt_node_rpmmpmpmpStage1Factors2_checked]

def bittt_node_rpmmpmpmpStage1CutData1 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmpmpStage1CutBox1 : Box := [((mkRat (382009) 500000), 1), ((mkRat (395691) 1000000), (mkRat (927421) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (151951) 500000), (mkRat (49721) 125000)), ((mkRat (25627) 125000), (mkRat (126399) 200000)), ((mkRat (190181) 1000000), (mkRat (226719) 500000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (479) 800), (mkRat (768899) 1000000)), ((mkRat (799553) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (294501) 500000), (mkRat (875057) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (10673) 12500)), ((mkRat (408497) 1000000), (mkRat (817331) 1000000))]
theorem bittt_node_rpmmpmpmpStage1Cut1_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1CutData1 = some bittt_node_rpmmpmpmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1CutData2 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmpmpStage1CutBox2 : Box := [((mkRat (382009) 500000), 1), ((mkRat (395691) 1000000), (mkRat (927421) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (151951) 500000), (mkRat (49721) 125000)), ((mkRat (25627) 125000), (mkRat (266511) 500000)), ((mkRat (190181) 1000000), (mkRat (226719) 500000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (479) 800), (mkRat (768899) 1000000)), ((mkRat (799553) 1000000), 1), ((mkRat (125221) 250000), (mkRat (837151) 1000000)), ((mkRat (613929) 1000000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (527069) 1000000), (mkRat (10673) 12500)), ((mkRat (408497) 1000000), (mkRat (817331) 1000000))]
theorem bittt_node_rpmmpmpmpStage1Cut2_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1CutBox1 bittt_node_rpmmpmpmpStage1CutData2 = some bittt_node_rpmmpmpmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1CutData3 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmpmpStage1CutBox3 : Box := [((mkRat (382009) 500000), 1), ((mkRat (395691) 1000000), (mkRat (927421) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (151951) 500000), (mkRat (49721) 125000)), ((mkRat (25627) 125000), (mkRat (266511) 500000)), ((mkRat (190181) 1000000), (mkRat (83583) 250000)), ((mkRat (58951) 500000), (mkRat (108211) 500000)), ((mkRat (479) 800), (mkRat (191549) 250000)), ((mkRat (799553) 1000000), 1), ((mkRat (125221) 250000), (mkRat (837151) 1000000)), ((mkRat (613929) 1000000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (27427) 50000), (mkRat (10673) 12500)), ((mkRat (408497) 1000000), (mkRat (817331) 1000000))]
theorem bittt_node_rpmmpmpmpStage1Cut3_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1CutBox2 bittt_node_rpmmpmpmpStage1CutData3 = some bittt_node_rpmmpmpmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1CutData4 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmpmpStage1CutBox4 : Box := [((mkRat (382009) 500000), 1), ((mkRat (395691) 1000000), (mkRat (927421) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (151951) 500000), (mkRat (49721) 125000)), ((mkRat (25627) 125000), (mkRat (495983) 1000000)), ((mkRat (190181) 1000000), (mkRat (83583) 250000)), ((mkRat (58951) 500000), (mkRat (211769) 1000000)), ((mkRat (479) 800), (mkRat (191549) 250000)), ((mkRat (799553) 1000000), 1), ((mkRat (125221) 250000), (mkRat (837151) 1000000)), ((mkRat (613929) 1000000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (27427) 50000), (mkRat (106481) 125000)), ((mkRat (422637) 1000000), (mkRat (809167) 1000000))]
theorem bittt_node_rpmmpmpmpStage1Cut4_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1CutBox3 bittt_node_rpmmpmpmpStage1CutData4 = some bittt_node_rpmmpmpmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1CutData5 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmpmpStage1CutBox5 : Box := [((mkRat (382009) 500000), 1), ((mkRat (395691) 1000000), (mkRat (927421) 1000000)), ((mkRat (100079) 1000000), (mkRat (248261) 1000000)), ((mkRat (151951) 500000), (mkRat (49721) 125000)), ((mkRat (213139) 1000000), (mkRat (481813) 1000000)), ((mkRat (195689) 1000000), (mkRat (41227) 125000)), ((mkRat (161791) 1000000), (mkRat (211769) 1000000)), ((mkRat (479) 800), (mkRat (191549) 250000)), ((mkRat (799553) 1000000), 1), ((mkRat (125221) 250000), (mkRat (837151) 1000000)), ((mkRat (613929) 1000000), (mkRat (874983) 1000000)), ((mkRat (749791) 1000000), 1), ((mkRat (27427) 50000), (mkRat (106481) 125000)), ((mkRat (422637) 1000000), (mkRat (809167) 1000000))]
theorem bittt_node_rpmmpmpmpStage1Cut5_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1CutBox4 bittt_node_rpmmpmpmpStage1CutData5 = some bittt_node_rpmmpmpmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1CutData6 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmpmpStage1CutBox6 : Box := [((mkRat (382009) 500000), 1), ((mkRat (395691) 1000000), (mkRat (927421) 1000000)), ((mkRat (100079) 1000000), (mkRat (221369) 1000000)), ((mkRat (151951) 500000), (mkRat (397721) 1000000)), ((mkRat (213139) 1000000), (mkRat (481813) 1000000)), ((mkRat (195689) 1000000), (mkRat (41227) 125000)), ((mkRat (161791) 1000000), (mkRat (211769) 1000000)), ((mkRat (635677) 1000000), (mkRat (191549) 250000)), ((mkRat (825457) 1000000), 1), ((mkRat (125221) 250000), (mkRat (837151) 1000000)), ((mkRat (613929) 1000000), (mkRat (874983) 1000000)), ((mkRat (15487) 20000), 1), ((mkRat (27427) 50000), (mkRat (106481) 125000)), ((mkRat (422637) 1000000), (mkRat (809167) 1000000))]
theorem bittt_node_rpmmpmpmpStage1Cut6_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1CutBox5 bittt_node_rpmmpmpmpStage1CutData6 = some bittt_node_rpmmpmpmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1CutData7 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmpmpStage1CutBox7 : Box := [((mkRat (191027) 250000), 1), ((mkRat (420113) 1000000), (mkRat (22793) 25000)), ((mkRat (50139) 500000), (mkRat (221369) 1000000)), ((mkRat (151951) 500000), (mkRat (397721) 1000000)), ((mkRat (213139) 1000000), (mkRat (481813) 1000000)), ((mkRat (195689) 1000000), (mkRat (41227) 125000)), ((mkRat (161791) 1000000), (mkRat (211769) 1000000)), ((mkRat (635677) 1000000), (mkRat (191549) 250000)), ((mkRat (825457) 1000000), 1), ((mkRat (125221) 250000), (mkRat (837151) 1000000)), ((mkRat (613929) 1000000), (mkRat (13653) 15625)), ((mkRat (15487) 20000), 1), ((mkRat (27427) 50000), (mkRat (106481) 125000)), ((mkRat (422637) 1000000), (mkRat (809167) 1000000))]
theorem bittt_node_rpmmpmpmpStage1Cut7_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1CutBox6 bittt_node_rpmmpmpmpStage1CutData7 = some bittt_node_rpmmpmpmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1CutData8 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmpmpStage1CutBox8 : Box := [((mkRat (191027) 250000), (mkRat (198633) 200000)), ((mkRat (420113) 1000000), (mkRat (22793) 25000)), ((mkRat (50139) 500000), (mkRat (221369) 1000000)), ((mkRat (322021) 1000000), (mkRat (397721) 1000000)), ((mkRat (213139) 1000000), (mkRat (481813) 1000000)), ((mkRat (195689) 1000000), (mkRat (41227) 125000)), ((mkRat (161791) 1000000), (mkRat (211769) 1000000)), ((mkRat (635677) 1000000), (mkRat (191549) 250000)), ((mkRat (825457) 1000000), 1), ((mkRat (501083) 1000000), (mkRat (836811) 1000000)), ((mkRat (613997) 1000000), (mkRat (13653) 15625)), ((mkRat (15487) 20000), 1), ((mkRat (27427) 50000), (mkRat (106481) 125000)), ((mkRat (422637) 1000000), (mkRat (809167) 1000000))]
theorem bittt_node_rpmmpmpmpStage1Cut8_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1CutBox7 bittt_node_rpmmpmpmpStage1CutData8 = some bittt_node_rpmmpmpmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1CutData9 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmpmpStage1CutBox9 : Box := [((mkRat (191027) 250000), (mkRat (198633) 200000)), ((mkRat (420113) 1000000), (mkRat (22793) 25000)), ((mkRat (50139) 500000), (mkRat (221369) 1000000)), ((mkRat (322021) 1000000), (mkRat (397721) 1000000)), ((mkRat (213139) 1000000), (mkRat (481813) 1000000)), ((mkRat (195689) 1000000), (mkRat (151939) 500000)), ((mkRat (161791) 1000000), (mkRat (211769) 1000000)), ((mkRat (635677) 1000000), (mkRat (762973) 1000000)), ((mkRat (825457) 1000000), 1), ((mkRat (501083) 1000000), (mkRat (836811) 1000000)), ((mkRat (613997) 1000000), (mkRat (13653) 15625)), ((mkRat (15487) 20000), 1), ((mkRat (569187) 1000000), (mkRat (106481) 125000)), ((mkRat (434057) 1000000), (mkRat (160667) 200000))]
theorem bittt_node_rpmmpmpmpStage1Cut9_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1CutBox8 bittt_node_rpmmpmpmpStage1CutData9 = some bittt_node_rpmmpmpmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1CutData10 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmpmpStage1CutBox10 : Box := [((mkRat (191027) 250000), (mkRat (198633) 200000)), ((mkRat (420113) 1000000), (mkRat (22793) 25000)), ((mkRat (50139) 500000), (mkRat (221369) 1000000)), ((mkRat (41743) 125000), (mkRat (397721) 1000000)), ((mkRat (213139) 1000000), (mkRat (84169) 200000)), ((mkRat (195689) 1000000), (mkRat (151939) 500000)), ((mkRat (161791) 1000000), (mkRat (210451) 1000000)), ((mkRat (640627) 1000000), (mkRat (762973) 1000000)), ((mkRat (825457) 1000000), 1), ((mkRat (501083) 1000000), (mkRat (836811) 1000000)), ((mkRat (613997) 1000000), (mkRat (13653) 15625)), ((mkRat (15487) 20000), 1), ((mkRat (569187) 1000000), (mkRat (169963) 200000)), ((mkRat (434057) 1000000), (mkRat (160667) 200000))]
theorem bittt_node_rpmmpmpmpStage1Cut10_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1CutBox9 bittt_node_rpmmpmpmpStage1CutData10 = some bittt_node_rpmmpmpmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1CutData11 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmpmpStage1CutBox11 : Box := [((mkRat (191027) 250000), (mkRat (198633) 200000)), ((mkRat (420113) 1000000), (mkRat (22793) 25000)), ((mkRat (50139) 500000), (mkRat (186249) 1000000)), ((mkRat (41743) 125000), (mkRat (397721) 1000000)), ((mkRat (53919) 250000), (mkRat (84169) 200000)), ((mkRat (999) 5000), (mkRat (151939) 500000)), ((mkRat (165237) 1000000), (mkRat (210451) 1000000)), ((mkRat (644673) 1000000), (mkRat (762973) 1000000)), ((mkRat (825457) 1000000), 1), ((mkRat (501083) 1000000), (mkRat (836811) 1000000)), ((mkRat (613997) 1000000), (mkRat (13653) 15625)), ((mkRat (15487) 20000), 1), ((mkRat (569187) 1000000), (mkRat (169963) 200000)), ((mkRat (434057) 1000000), (mkRat (160667) 200000))]
theorem bittt_node_rpmmpmpmpStage1Cut11_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1CutBox10 bittt_node_rpmmpmpmpStage1CutData11 = some bittt_node_rpmmpmpmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1CutData12 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmpmpStage1CutBox12 : Box := [((mkRat (191027) 250000), (mkRat (198633) 200000)), ((mkRat (499331) 1000000), (mkRat (22793) 25000)), ((mkRat (20401) 200000), (mkRat (186249) 1000000)), ((mkRat (41743) 125000), (mkRat (99397) 250000)), ((mkRat (53919) 250000), (mkRat (84169) 200000)), ((mkRat (999) 5000), (mkRat (151939) 500000)), ((mkRat (165237) 1000000), (mkRat (210451) 1000000)), ((mkRat (644673) 1000000), (mkRat (762973) 1000000)), ((mkRat (427939) 500000), 1), ((mkRat (501083) 1000000), (mkRat (836811) 1000000)), ((mkRat (613997) 1000000), (mkRat (13653) 15625)), ((mkRat (805317) 1000000), 1), ((mkRat (569187) 1000000), (mkRat (169963) 200000)), ((mkRat (434057) 1000000), (mkRat (160667) 200000))]
theorem bittt_node_rpmmpmpmpStage1Cut12_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1CutBox11 bittt_node_rpmmpmpmpStage1CutData12 = some bittt_node_rpmmpmpmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1CutData13 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmpmpStage1CutBox13 : Box := [((mkRat (191091) 250000), (mkRat (198633) 200000)), ((mkRat (499331) 1000000), (mkRat (224577) 250000)), ((mkRat (20401) 200000), (mkRat (186249) 1000000)), ((mkRat (41743) 125000), (mkRat (99397) 250000)), ((mkRat (53919) 250000), (mkRat (84169) 200000)), ((mkRat (999) 5000), (mkRat (151939) 500000)), ((mkRat (165237) 1000000), (mkRat (210451) 1000000)), ((mkRat (644673) 1000000), (mkRat (762973) 1000000)), ((mkRat (427939) 500000), 1), ((mkRat (65111) 125000), (mkRat (836811) 1000000)), ((mkRat (161159) 250000), (mkRat (218359) 250000)), ((mkRat (805317) 1000000), 1), ((mkRat (569187) 1000000), (mkRat (169963) 200000)), ((mkRat (434057) 1000000), (mkRat (160667) 200000))]
theorem bittt_node_rpmmpmpmpStage1Cut13_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1CutBox12 bittt_node_rpmmpmpmpStage1CutData13 = some bittt_node_rpmmpmpmpStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1CutData14 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmmpmpmpStage1CutBox14 : Box := [((mkRat (191091) 250000), (mkRat (38689) 40000)), ((mkRat (499331) 1000000), (mkRat (224577) 250000)), ((mkRat (20401) 200000), (mkRat (186249) 1000000)), ((mkRat (69977) 200000), (mkRat (99397) 250000)), ((mkRat (53919) 250000), (mkRat (84169) 200000)), ((mkRat (999) 5000), (mkRat (267537) 1000000)), ((mkRat (165237) 1000000), (mkRat (210451) 1000000)), ((mkRat (644673) 1000000), (mkRat (750663) 1000000)), ((mkRat (427939) 500000), 1), ((mkRat (65111) 125000), (mkRat (25863) 31250)), ((mkRat (161159) 250000), (mkRat (218359) 250000)), ((mkRat (805317) 1000000), 1), ((mkRat (569187) 1000000), (mkRat (169963) 200000)), ((mkRat (434057) 1000000), (mkRat (160667) 200000))]
theorem bittt_node_rpmmpmpmpStage1Cut14_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1CutBox13 bittt_node_rpmmpmpmpStage1CutData14 = some bittt_node_rpmmpmpmpStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1CutData15 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 70).take 5
def bittt_node_rpmmpmpmpStage1CutBox15 : Box := [((mkRat (191091) 250000), (mkRat (38689) 40000)), ((mkRat (499331) 1000000), (mkRat (224577) 250000)), ((mkRat (20401) 200000), (mkRat (186249) 1000000)), ((mkRat (69977) 200000), (mkRat (99397) 250000)), ((mkRat (53919) 250000), (mkRat (84169) 200000)), ((mkRat (999) 5000), (mkRat (267537) 1000000)), ((mkRat (165237) 1000000), (mkRat (41091) 200000)), ((mkRat (644673) 1000000), (mkRat (750663) 1000000)), ((mkRat (427939) 500000), 1), ((mkRat (65111) 125000), (mkRat (25863) 31250)), ((mkRat (161159) 250000), (mkRat (218359) 250000)), ((mkRat (805317) 1000000), 1), ((mkRat (595827) 1000000), (mkRat (847037) 1000000)), ((mkRat (90501) 200000), (mkRat (158347) 200000))]
theorem bittt_node_rpmmpmpmpStage1Cut15_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1CutBox14 bittt_node_rpmmpmpmpStage1CutData15 = some bittt_node_rpmmpmpmpStage1CutBox15 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1CutData16 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 75).take 5
def bittt_node_rpmmpmpmpStage1CutBox16 : Box := [((mkRat (191091) 250000), (mkRat (38689) 40000)), ((mkRat (499331) 1000000), (mkRat (224577) 250000)), ((mkRat (20401) 200000), (mkRat (186249) 1000000)), ((mkRat (69977) 200000), (mkRat (99397) 250000)), ((mkRat (225371) 1000000), (mkRat (83769) 250000)), ((mkRat (205343) 1000000), (mkRat (267537) 1000000)), ((mkRat (165237) 1000000), (mkRat (41091) 200000)), ((mkRat (649509) 1000000), (mkRat (750663) 1000000)), ((mkRat (427939) 500000), 1), ((mkRat (65111) 125000), (mkRat (101157) 125000)), ((mkRat (161159) 250000), (mkRat (218359) 250000)), ((mkRat (805317) 1000000), 1), ((mkRat (595827) 1000000), (mkRat (847037) 1000000)), ((mkRat (90501) 200000), (mkRat (158347) 200000))]
theorem bittt_node_rpmmpmpmpStage1Cut16_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1CutBox15 bittt_node_rpmmpmpmpStage1CutData16 = some bittt_node_rpmmpmpmpStage1CutBox16 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1CutData17 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 80).take 5
def bittt_node_rpmmpmpmpStage1CutBox17 : Box := [((mkRat (191091) 250000), (mkRat (38689) 40000)), ((mkRat (499331) 1000000), (mkRat (224577) 250000)), ((mkRat (20401) 200000), (mkRat (20787) 125000)), ((mkRat (69977) 200000), (mkRat (396429) 1000000)), ((mkRat (225371) 1000000), (mkRat (83769) 250000)), ((mkRat (205343) 1000000), (mkRat (267537) 1000000)), ((mkRat (34377) 200000), (mkRat (41091) 200000)), ((mkRat (166849) 250000), (mkRat (750663) 1000000)), ((mkRat (876771) 1000000), 1), ((mkRat (65111) 125000), (mkRat (101157) 125000)), ((mkRat (161159) 250000), (mkRat (218359) 250000)), ((mkRat (805317) 1000000), 1), ((mkRat (595827) 1000000), (mkRat (847037) 1000000)), ((mkRat (90501) 200000), (mkRat (158347) 200000))]
theorem bittt_node_rpmmpmpmpStage1Cut17_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1CutBox16 bittt_node_rpmmpmpmpStage1CutData17 = some bittt_node_rpmmpmpmpStage1CutBox17 := by
  decide +kernel

def bittt_node_rpmmpmpmpStage1CutData18 : List Cut := (bittt_node_rpmmpmpmpStage1.coordinate.updates.drop 85).take 1
def bittt_node_rpmmpmpmpStage1CutBox18 : Box := [((mkRat (191091) 250000), (mkRat (38689) 40000)), ((mkRat (499331) 1000000), (mkRat (224577) 250000)), ((mkRat (20401) 200000), (mkRat (20787) 125000)), ((mkRat (69977) 200000), (mkRat (396429) 1000000)), ((mkRat (225371) 1000000), (mkRat (83769) 250000)), ((mkRat (205343) 1000000), (mkRat (267537) 1000000)), ((mkRat (34377) 200000), (mkRat (41091) 200000)), ((mkRat (166849) 250000), (mkRat (750663) 1000000)), ((mkRat (876771) 1000000), 1), ((mkRat (65111) 125000), (mkRat (101157) 125000)), ((mkRat (161159) 250000), (mkRat (218359) 250000)), ((mkRat (165957) 200000), 1), ((mkRat (595827) 1000000), (mkRat (847037) 1000000)), ((mkRat (90501) 200000), (mkRat (158347) 200000))]
theorem bittt_node_rpmmpmpmpStage1Cut18_checked : fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1CutBox17 bittt_node_rpmmpmpmpStage1CutData18 = some bittt_node_rpmmpmpmpStage1CutBox18 := by
  decide +kernel

theorem bittt_node_rpmmpmpmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1.coordinate.updates = some bittt_node_rpmmpmpmpStage1.coordinate.final := by
  let chunks := bittt_node_rpmmpmpmpStage1CutData1 ++ (bittt_node_rpmmpmpmpStage1CutData2 ++ (bittt_node_rpmmpmpmpStage1CutData3 ++ (bittt_node_rpmmpmpmpStage1CutData4 ++ (bittt_node_rpmmpmpmpStage1CutData5 ++ (bittt_node_rpmmpmpmpStage1CutData6 ++ (bittt_node_rpmmpmpmpStage1CutData7 ++ (bittt_node_rpmmpmpmpStage1CutData8 ++ (bittt_node_rpmmpmpmpStage1CutData9 ++ (bittt_node_rpmmpmpmpStage1CutData10 ++ (bittt_node_rpmmpmpmpStage1CutData11 ++ (bittt_node_rpmmpmpmpStage1CutData12 ++ (bittt_node_rpmmpmpmpStage1CutData13 ++ (bittt_node_rpmmpmpmpStage1CutData14 ++ (bittt_node_rpmmpmpmpStage1CutData15 ++ (bittt_node_rpmmpmpmpStage1CutData16 ++ (bittt_node_rpmmpmpmpStage1CutData17 ++ (bittt_node_rpmmpmpmpStage1CutData18)))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmpmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmpmpStage1CutBox18 = bittt_node_rpmmpmpmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1Input updates = some bittt_node_rpmmpmpmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmpmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage1Cut14_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage1Cut15_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage1Cut16_checked (fastRefineBox_compose bittt_node_rpmmpmpmpStage1Cut17_checked (bittt_node_rpmmpmpmpStage1Cut18_checked)))))))))))))))))))

theorem bittt_node_rpmmpmpmpStage1Coordinate_checked :
    bittt_node_rpmmpmpmpStage1.coordinate.check .bittt bittt_node_rpmmpmpmpStage1Input bittt_node_rpmmpmpmpStage1Facts5 bittt_node_rpmmpmpmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmpmpStage1Factors_checked bittt_node_rpmmpmpmpStage1Cuts_checked

theorem bittt_node_rpmmpmpmpStage1_checked : bittt_node_rpmmpmpmpStage1.check .bittt bittt_node_rpmmpmpmpStage1Input (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmpmpStage1Signs_checked bittt_node_rpmmpmpmpStage1Area_checked (bittt_node_rpmmpmpmpStage1Records_eq ▸ bittt_node_rpmmpmpmpStage1Coordinate_checked)

def bittt_node_rpmmpmpmpEndInput : Box := [((mkRat (191091) 250000), (mkRat (38689) 40000)), ((mkRat (499331) 1000000), (mkRat (224577) 250000)), ((mkRat (20401) 200000), (mkRat (20787) 125000)), ((mkRat (69977) 200000), (mkRat (396429) 1000000)), ((mkRat (225371) 1000000), (mkRat (83769) 250000)), ((mkRat (205343) 1000000), (mkRat (267537) 1000000)), ((mkRat (34377) 200000), (mkRat (41091) 200000)), ((mkRat (166849) 250000), (mkRat (750663) 1000000)), ((mkRat (876771) 1000000), 1), ((mkRat (65111) 125000), (mkRat (101157) 125000)), ((mkRat (161159) 250000), (mkRat (218359) 250000)), ((mkRat (165957) 200000), 1), ((mkRat (595827) 1000000), (mkRat (847037) 1000000)), ((mkRat (90501) 200000), (mkRat (158347) 200000))]

def bittt_node_rpmmpmpmpEndFacts0 : List SFact := (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmmpmpmpEndSignData1 : List SignStep := (bittt_node_rpmmpmpmpEnd.signs.drop 0).take 8
def bittt_node_rpmmpmpmpEndFacts1 : List SFact := bittt_node_rpmmpmpmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmpEndFacts0
theorem bittt_node_rpmmpmpmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts0 bittt_node_rpmmpmpmpEndSignData1 = some bittt_node_rpmmpmpmpEndFacts1 := by
  decide +kernel

def bittt_node_rpmmpmpmpEndSignData2 : List SignStep := (bittt_node_rpmmpmpmpEnd.signs.drop 8).take 8
def bittt_node_rpmmpmpmpEndFacts2 : List SFact := bittt_node_rpmmpmpmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmpEndFacts1
theorem bittt_node_rpmmpmpmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts1 bittt_node_rpmmpmpmpEndSignData2 = some bittt_node_rpmmpmpmpEndFacts2 := by
  decide +kernel

def bittt_node_rpmmpmpmpEndSignData3 : List SignStep := (bittt_node_rpmmpmpmpEnd.signs.drop 16).take 8
def bittt_node_rpmmpmpmpEndFacts3 : List SFact := bittt_node_rpmmpmpmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmpEndFacts2
theorem bittt_node_rpmmpmpmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts2 bittt_node_rpmmpmpmpEndSignData3 = some bittt_node_rpmmpmpmpEndFacts3 := by
  decide +kernel

def bittt_node_rpmmpmpmpEndSignData4 : List SignStep := (bittt_node_rpmmpmpmpEnd.signs.drop 24).take 8
def bittt_node_rpmmpmpmpEndFacts4 : List SFact := bittt_node_rpmmpmpmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmpEndFacts3
theorem bittt_node_rpmmpmpmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts3 bittt_node_rpmmpmpmpEndSignData4 = some bittt_node_rpmmpmpmpEndFacts4 := by
  decide +kernel

def bittt_node_rpmmpmpmpEndSignData5 : List SignStep := (bittt_node_rpmmpmpmpEnd.signs.drop 32).take 8
def bittt_node_rpmmpmpmpEndFacts5 : List SFact := bittt_node_rpmmpmpmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmpEndFacts4
theorem bittt_node_rpmmpmpmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts4 bittt_node_rpmmpmpmpEndSignData5 = some bittt_node_rpmmpmpmpEndFacts5 := by
  decide +kernel

def bittt_node_rpmmpmpmpEndSignData6 : List SignStep := (bittt_node_rpmmpmpmpEnd.signs.drop 40).take 7
def bittt_node_rpmmpmpmpEndFacts6 : List SFact := bittt_node_rpmmpmpmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmpEndFacts5
theorem bittt_node_rpmmpmpmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts5 bittt_node_rpmmpmpmpEndSignData6 = some bittt_node_rpmmpmpmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmmpmpmpEndSigns_checked :
    replaySigns .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts0 bittt_node_rpmmpmpmpEnd.signs = some bittt_node_rpmmpmpmpEndFacts6 := by
  let chunks := bittt_node_rpmmpmpmpEndSignData1 ++ (bittt_node_rpmmpmpmpEndSignData2 ++ (bittt_node_rpmmpmpmpEndSignData3 ++ (bittt_node_rpmmpmpmpEndSignData4 ++ (bittt_node_rpmmpmpmpEndSignData5 ++ (bittt_node_rpmmpmpmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmmpmpmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts0 steps = some bittt_node_rpmmpmpmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmmpmpmpEndSigns1_checked (replaySigns_compose bittt_node_rpmmpmpmpEndSigns2_checked (replaySigns_compose bittt_node_rpmmpmpmpEndSigns3_checked (replaySigns_compose bittt_node_rpmmpmpmpEndSigns4_checked (replaySigns_compose bittt_node_rpmmpmpmpEndSigns5_checked (bittt_node_rpmmpmpmpEndSigns6_checked))))))

theorem bittt_node_rpmmpmpmpEndSeeds0_checked :
    (listSlice bittt_node_rpmmpmpmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpEndSeeds1_checked :
    (listSlice bittt_node_rpmmpmpmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpEndSeeds2_checked :
    (listSlice bittt_node_rpmmpmpmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpEndSeeds3_checked :
    (listSlice bittt_node_rpmmpmpmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpEndSeeds4_checked :
    (listSlice bittt_node_rpmmpmpmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpEndSeeds5_checked :
    (listSlice bittt_node_rpmmpmpmpEnd.area.seeds (40,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpEndSeeds_checked : bittt_node_rpmmpmpmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpmpEndSeeds0_checked, bittt_node_rpmmpmpmpEndSeeds1_checked, bittt_node_rpmmpmpmpEndSeeds2_checked, bittt_node_rpmmpmpmpEndSeeds3_checked, bittt_node_rpmmpmpmpEndSeeds4_checked, bittt_node_rpmmpmpmpEndSeeds5_checked]

def bittt_node_rpmmpmpmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (191091) 250000))⟩,
    ⟨16, true, ((mkRat (6569135307) 50000000000))⟩,
    ⟨18, true, ((mkRat (30796034469) 62500000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (116759430377) 125000000000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (38955766881) 125000000000))⟩,
    ⟨45, true, ((mkRat (119311574627) 1000000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (248207) 1000000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (62601608633) 200000000000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (488531505781) 1000000000000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (178844614803) 1000000000000))⟩,
    ⟨14, false, ((mkRat (15337441581) 40000000000))⟩,
    ⟨18, false, ((mkRat (8448091351) 10000000000))⟩,
    ⟨19, false, ((mkRat (32771014493) 40000000000))⟩,
    ⟨34, false, ((mkRat (38572399223) 40000000000))⟩,
    ⟨35, false, ((mkRat (48909606229) 200000000000))⟩,
    ⟨37, false, ((mkRat (143964194829) 200000000000))⟩,
    ⟨38, false, ((mkRat (46712195241) 50000000000))⟩,
    ⟨47, false, ((mkRat (20443727553) 25000000000))⟩,
    ⟨49, false, ((mkRat (27548491523) 40000000000))⟩,
    ⟨134, false, ((mkRat (498214316011) 1000000000000))⟩,
    ⟨145, false, ((mkRat (156507117639) 500000000000))⟩,
    ⟨149, false, ((mkRat (323222362043) 1000000000000))⟩,
    ⟨348, false, ((mkRat (94029236049) 200000000000))⟩,
    ⟨459, false, ((mkRat (231618054647) 500000000000))⟩,
    ⟨14, true, ((mkRat (158691) 500000))⟩,
    ⟨16, false, ((mkRat (197437) 1000000))⟩,
    ⟨37, true, ((mkRat (248823) 500000))⟩,
    ⟨39, false, ((mkRat (533821) 1000000))⟩,
    ⟨89, false, ((mkRat (264799) 500000))⟩,
    ⟨589, false, ((mkRat (171799) 500000))⟩,
    ⟨158, true, ((mkRat (91211) 250000))⟩,
    ⟨15, true, ((mkRat (52099) 250000))⟩,
    ⟨35, true, ((mkRat (178837) 1000000))⟩,
    ⟨45, false, ((mkRat (22729) 100000))⟩,
    ⟨45, true, ((mkRat (8781) 62500))⟩,
    ⟨35, true, ((mkRat (189707) 1000000))⟩,
    ⟨49, true, ((mkRat (534267) 1000000))⟩,
    ⟨89, true, ((mkRat (9561) 25000))⟩,
    ⟨16, true, ((mkRat (78107) 500000))⟩,
    ⟨159, true, ((mkRat (425061) 1000000))⟩,
    ⟨139, true, ((mkRat (87437) 500000))⟩,
    ⟨358, true, ((mkRat (101619) 250000))⟩,
    ⟨348, true, ((mkRat (70909) 250000))⟩,
    ⟨359, true, ((mkRat (88521) 500000))⟩,
    ⟨346, true, ((mkRat (37809) 125000))⟩,
    ⟨48, true, ((mkRat (355047) 1000000))⟩,
    ⟨456, true, ((mkRat (50873) 500000))⟩,
    ⟨458, true, ((mkRat (62507) 250000))⟩,
    ⟨468, true, ((mkRat (54703) 500000))⟩,
    ⟨15, true, ((mkRat (213799) 1000000))⟩,
    ⟨459, true, ((mkRat (143749) 500000))⟩,
    ⟨45, true, ((mkRat (145489) 1000000))⟩,
    ⟨569, true, ((mkRat (133983) 500000))⟩,
    ⟨138, true, ((mkRat (94499) 200000))⟩,
    ⟨189, true, ((mkRat (40937) 125000))⟩,
    ⟨489, true, ((mkRat (1241) 6250))⟩,
    ⟨69, true, ((mkRat (205977) 500000))⟩,
    ⟨168, true, ((mkRat (144623) 1000000))⟩,
    ⟨589, true, ((mkRat (36509) 125000))⟩,
    ⟨89, false, ((mkRat (491829) 1000000))⟩,
    ⟨168, true, ((mkRat (18587) 125000))⟩,
    ⟨469, true, ((mkRat (87719) 500000))⟩,
    ⟨456, true, ((mkRat (109089) 1000000))⟩,
    ⟨568, true, ((mkRat (244763) 1000000))⟩,
    ⟨589, false, ((mkRat (305829) 1000000))⟩,
    ⟨158, true, ((mkRat (486459) 1000000))⟩,
    ⟨159, true, ((mkRat (226983) 500000))⟩]
theorem bittt_node_rpmmpmpmpEndRecords_eq : bittt_node_rpmmpmpmpEndRecords = bittt_node_rpmmpmpmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmpmpEndArea0_checked :
    bittt_node_rpmmpmpmpEnd.area.checkSlice .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts6 bittt_node_rpmmpmpmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpEndArea1_checked :
    bittt_node_rpmmpmpmpEnd.area.checkSlice .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts6 bittt_node_rpmmpmpmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpEndArea2_checked :
    bittt_node_rpmmpmpmpEnd.area.checkSlice .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts6 bittt_node_rpmmpmpmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpEndArea3_checked :
    bittt_node_rpmmpmpmpEnd.area.checkSlice .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts6 bittt_node_rpmmpmpmpEndRecords (36,7) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmpEndArea_checked :
    bittt_node_rpmmpmpmpEnd.area.check .bittt bittt_node_rpmmpmpmpEndInput bittt_node_rpmmpmpmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmpmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 7)] bittt_node_rpmmpmpmpEndRecords_eq (by decide +kernel) bittt_node_rpmmpmpmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpmpEndArea0_checked, bittt_node_rpmmpmpmpEndArea1_checked, bittt_node_rpmmpmpmpEndArea2_checked, bittt_node_rpmmpmpmpEndArea3_checked]

theorem bittt_node_rpmmpmpmpEnd_checked : bittt_node_rpmmpmpmpEnd.check .bittt bittt_node_rpmmpmpmpEndInput (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmmpmpmpEndSigns_checked bittt_node_rpmmpmpmpEndArea_checked
  rw [← bittt_node_rpmmpmpmpEndRecords_eq]
  decide +kernel

def bittt_node_rpmmpmpmp : Branch :=
  .refine bittt_node_rpmmpmpmpStage0 (.refine bittt_node_rpmmpmpmpStage1 (.area bittt_node_rpmmpmpmpEnd))

theorem bittt_node_rpmmpmpmp_checked : bittt_node_rpmmpmpmp.check .bittt [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  change bittt_node_rpmmpmpmpStage0.check .bittt bittt_node_rpmmpmpmpStage0Input (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) && (bittt_node_rpmmpmpmpStage1.check .bittt bittt_node_rpmmpmpmpStage1Input (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) && (bittt_node_rpmmpmpmpEnd.check .bittt bittt_node_rpmmpmpmpEndInput (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true
  rw [bittt_node_rpmmpmpmpStage0_checked, bittt_node_rpmmpmpmpStage1_checked, bittt_node_rpmmpmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
