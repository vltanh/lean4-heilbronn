module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpmp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (14255421721) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-13462689029) 226750000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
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
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 0, ((0, 4, 5), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨4, 0, 1, 5, 6⟩ ((0, 4, 6), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 2, 3, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (839514031551) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (236506691761) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [36, 4, 5], ⟨areaIndex (3, 4, 5), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [36, 17, 6], ⟨areaIndex (0, 3, 6), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 8, 4, 6, 44], ⟨areaIndex (0, 4, 5), true, ((mkRat (26879) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 3, 18, 1, 37], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [19, 0, 14, 3, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [17, 45, 25, 3, 43], ⟨areaIndex (0, 4, 6), true, ((mkRat (13649) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [18, 48, 17, 7, 36], ⟨areaIndex (4, 6, 7), true, ((mkRat (19167) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [9, 19, 12, 16, 10, 18, 36], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [17, 36, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (789159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [18, 3, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [9, 10, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [25, 49, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (56367) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [36, 16, 45, 4, 53, 22, 29], ⟨areaIndex (5, 7, 8), true, ((mkRat (156003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [51, 21, 8, 4, 3, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (11163) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [38, 54, 9, 56, 3, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (3089) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 2, 3, false⟩, [38, 54, 9, 56, 1, 46, 15], ⟨areaIndex (2, 3, 5), true, ((mkRat (24041) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [40, 55, 10, 9, 36, 18, 19], ⟨areaIndex (3, 4, 5), false, ((mkRat (709897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 8, false⟩, [40, 55, 10, 9, 39, 42], ⟨areaIndex (4, 5, 8), false, ((mkRat (173857) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [59, 25, 21, 17, 3, 56], ⟨areaIndex (0, 4, 6), true, ((mkRat (124413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [41, 31, 24, 20, 59, 60], ⟨areaIndex (4, 5, 9), false, ((mkRat (30789) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [36, 17, 61], ⟨areaIndex (0, 3, 6), false, ((mkRat (386969) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [9, 10, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (342003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 8, 57, 61, 63], ⟨areaIndex (0, 4, 5), true, ((mkRat (58297) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 9, 52, 65, 38], ⟨areaIndex (0, 3, 5), true, ((mkRat (99643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [17, 65, 25, 3, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (15633) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [18, 67, 17, 7, 36], ⟨areaIndex (4, 6, 7), true, ((mkRat (50151) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [47, 2, 3, 13, 0, 58, 34], ⟨areaIndex (2, 4, 5), true, ((mkRat (49289) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [17, 36, 67], ⟨areaIndex (0, 3, 6), false, ((mkRat (773287) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [25, 68, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (143151) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [35, 69, 65, 2, 52, 15, 18], ⟨areaIndex (3, 5, 7), true, ((mkRat (58171) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [36, 16, 65, 66, 64, 22, 29], ⟨areaIndex (5, 7, 8), true, ((mkRat (163077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [70, 21, 8, 66, 3, 67], ⟨areaIndex (0, 4, 5), true, ((mkRat (14613) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [38, 71, 9, 74, 3, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (99693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [59, 25, 21, 17, 3, 74], ⟨areaIndex (0, 4, 6), true, ((mkRat (7819) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [62, 33, 28, 25, 18, 72, 23], ⟨areaIndex (3, 6, 7), true, ((mkRat (15577) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [36, 17, 76], ⟨areaIndex (0, 3, 6), false, ((mkRat (773247) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [9, 10, 73], ⟨areaIndex (0, 7, 8), true, ((mkRat (349077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 8, 75, 76, 78], ⟨areaIndex (0, 4, 5), true, ((mkRat (29231) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 9, 52, 80, 38], ⟨areaIndex (0, 3, 5), true, ((mkRat (6231) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [17, 80, 25, 3, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (125107) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [17, 36, 82], ⟨areaIndex (0, 3, 6), false, ((mkRat (193311) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [21, 81, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (4464) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [36, 16, 80, 81, 79, 22, 29], ⟨areaIndex (5, 7, 8), true, ((mkRat (41267) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [83, 21, 8, 81, 3, 82], ⟨areaIndex (0, 4, 5), true, ((mkRat (4677) 40000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [69, 2, 86], ⟨areaIndex (0, 2, 4), true, ((mkRat (308503) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [9, 10, 85], ⟨areaIndex (0, 7, 8), true, ((mkRat (87767) 250000))⟩⟩,
    ⟨.relation (.contact 0), [87], ⟨areaIndex (0, 1, 3), true, ((mkRat (308503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [36, 16, 86, 81, 88, 22, 29], ⟨areaIndex (5, 7, 8), true, ((mkRat (165629) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [9, 10, 90], ⟨areaIndex (0, 7, 8), true, ((mkRat (351629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [36, 16, 86, 81, 91, 22, 29], ⟨areaIndex (5, 7, 8), true, ((mkRat (165787) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [9, 10, 92], ⟨areaIndex (0, 7, 8), true, ((mkRat (351787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [36, 16, 86, 81, 93, 22, 29], ⟨areaIndex (5, 7, 8), true, ((mkRat (165831) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [9, 10, 94], ⟨areaIndex (0, 7, 8), true, ((mkRat (351831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [36, 16, 86, 81, 95, 22, 29], ⟨areaIndex (5, 7, 8), true, ((mkRat (165843) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [9, 10, 96], ⟨areaIndex (0, 7, 8), true, ((mkRat (351843) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 8), [16, 97, 26, 52, 19, 9, 38], ⟨areaIndex (3, 5, 8), true, ((mkRat (173633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 8, false⟩, [62, 33, 28, 25, 19, 98, 24], ⟨areaIndex (3, 6, 8), true, ((mkRat (133269) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 87 (0, 2, 4) true, [((mkRat (-308503) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 89 (0, 1, 3) false, [((mkRat (-308503) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 7 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 77 (3, 6, 7) false, [((mkRat (-15577) 125000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 81 (0, 3, 5) true, [((mkRat (-6231) 62500), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 9 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 10 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 84 (0, 3, 6) true, [((mkRat (-4464) 15625), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 27 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 11 (0, 6, 7) false, [((mkRat (-279) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 82 (0, 4, 6) false, [((mkRat (-125107) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.relation (.quad (2, 3, 4, 5) [6] false), [((mkRat (551) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 3]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 13 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 26 (4, 5, 8) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 30 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 25 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 99 (3, 6, 8) false, [((mkRat (-133269) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩],
    [⟨0, 1, true, ((mkRat (308503) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (308503) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (91407) 125000))⟩,
    ⟨3, 6, false, ((mkRat (842091) 1000000))⟩,
    ⟨4, 5, true, ((mkRat (110499) 1000000))⟩,
    ⟨5, 5, true, ((mkRat (69769) 500000))⟩,
    ⟨6, 4, true, ((mkRat (148899) 1000000))⟩,
    ⟨7, 7, true, ((mkRat (298063) 1000000))⟩,
    ⟨8, 12, true, ((mkRat (106633) 250000))⟩,
    ⟨9, 7, true, ((mkRat (83069) 250000))⟩,
    ⟨10, 6, true, ((mkRat (19501) 125000))⟩,
    ⟨11, 4, false, ((mkRat (197359) 250000))⟩,
    ⟨12, 4, false, ((mkRat (383731) 500000))⟩,
    ⟨13, 5, false, ((mkRat (646457) 1000000))⟩,
    ⟨13, 10, true, ((mkRat (104311) 250000))⟩,
    ⟨14, 13, false, ((mkRat (854131) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (93327) 500000))⟩,
    ⟨5, 5, true, ((mkRat (152649) 1000000))⟩,
    ⟨6, 4, true, ((mkRat (156691) 1000000))⟩,
    ⟨8, 12, true, ((mkRat (17329) 40000))⟩,
    ⟨9, 7, true, ((mkRat (176887) 500000))⟩,
    ⟨12, 4, false, ((mkRat (754351) 1000000))⟩,
    ⟨13, 10, true, ((mkRat (422261) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (426631) 500000))⟩,
    ⟨15, 6, true, ((mkRat (13109) 62500))⟩,
    ⟨5, 5, true, ((mkRat (155771) 1000000))⟩,
    ⟨6, 4, true, ((mkRat (19847) 125000))⟩,
    ⟨16, 6, false, ((mkRat (412009) 500000))⟩,
    ⟨8, 12, true, ((mkRat (434911) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (22689) 62500))⟩],
    [((mkRat (308503) 1000000), 1), ((mkRat (308503) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (19847) 125000), (mkRat (754351) 1000000)), ((mkRat (155771) 1000000), (mkRat (646457) 1000000)), ((mkRat (13109) 62500), (mkRat (412009) 500000)), ((mkRat (22689) 62500), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (422261) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (434911) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (426631) 500000))]⟩⟩

def bittt_node_rpmpmmpmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-3562436759) 113375000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-5189191253) 56687500000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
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
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 0, ((0, 4, 5), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (333113346133) 500000000000)),
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨4, 0, 1, 5, 6⟩ ((0, 4, 6), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 2, 3, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 3, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 3, 5, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (101769149) 125000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (830839287573) 1000000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (658853287517) 907000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [38, 19, 6], ⟨areaIndex (0, 3, 6), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 8, 4, 6, 45], ⟨areaIndex (0, 4, 5), true, ((mkRat (26879) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 3, 20, 1, 39], ⟨areaIndex (2, 3, 4), true, ((mkRat (319) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [22, 5, 27, 3, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [21, 0, 14, 3, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [19, 46, 28, 3, 43], ⟨areaIndex (0, 4, 6), true, ((mkRat (60529) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [20, 50, 19, 7, 38], ⟨areaIndex (4, 6, 7), true, ((mkRat (49587) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [9, 21, 12, 18, 10, 20, 38], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [19, 38, 50], ⟨areaIndex (0, 3, 6), false, ((mkRat (777293) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [20, 3, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [9, 10, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [28, 51, 33], ⟨areaIndex (4, 5, 7), true, ((mkRat (142587) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [38, 18, 46, 4, 55, 26, 31], ⟨areaIndex (5, 7, 8), true, ((mkRat (156003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [53, 23, 8, 4, 3, 50], ⟨areaIndex (0, 4, 5), true, ((mkRat (57377) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [40, 56, 9, 58, 3, 54], ⟨areaIndex (0, 3, 5), true, ((mkRat (24837) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 2, 3, false⟩, [40, 56, 9, 58, 1, 47, 15], ⟨areaIndex (2, 3, 5), true, ((mkRat (48171) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [42, 57, 10, 9, 38, 20, 21], ⟨areaIndex (3, 4, 5), false, ((mkRat (353479) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [61, 28, 23, 19, 3, 58], ⟨areaIndex (0, 4, 6), true, ((mkRat (125341) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 19, 62], ⟨areaIndex (0, 3, 6), false, ((mkRat (77301) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 8, 59, 62, 63], ⟨areaIndex (0, 4, 5), true, ((mkRat (58467) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 9, 54, 64, 40], ⟨areaIndex (0, 3, 5), true, ((mkRat (49849) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [19, 64, 28, 3, 61], ⟨areaIndex (0, 4, 6), true, ((mkRat (31407) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [20, 66, 19, 7, 38], ⟨areaIndex (4, 6, 7), true, ((mkRat (100461) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [49, 2, 3, 13, 0, 60, 35], ⟨areaIndex (2, 4, 5), true, ((mkRat (19719) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [19, 38, 66], ⟨areaIndex (0, 3, 6), false, ((mkRat (772723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [23, 65, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (142849) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [28, 67, 33], ⟨areaIndex (4, 5, 7), true, ((mkRat (286461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [38, 19, 66, 70, 36, 37], ⟨areaIndex (0, 2, 6), false, ((mkRat (415231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [69, 23, 8, 65, 3, 66], ⟨areaIndex (0, 4, 5), true, ((mkRat (117071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [40, 71, 9, 73, 3, 54], ⟨areaIndex (0, 3, 5), true, ((mkRat (2493) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [61, 28, 23, 19, 3, 73], ⟨areaIndex (0, 4, 6), true, ((mkRat (62823) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 19, 75], ⟨areaIndex (0, 3, 6), false, ((mkRat (154541) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 8, 74, 75, 76], ⟨areaIndex (0, 4, 5), true, ((mkRat (2927) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 9, 54, 77, 40], ⟨areaIndex (0, 3, 5), true, ((mkRat (99721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [19, 77, 28, 3, 61], ⟨areaIndex (0, 4, 6), true, ((mkRat (125647) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [19, 38, 79], ⟨areaIndex (0, 3, 6), false, ((mkRat (24147) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [72, 17, 8, 2, 48, 16, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (104877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [80, 23, 8, 78, 3, 79], ⟨areaIndex (0, 4, 5), true, ((mkRat (117081) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [68, 2, 82], ⟨areaIndex (0, 2, 4), true, ((mkRat (77169) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [27, 81, 34], ⟨areaIndex (3, 5, 8), true, ((mkRat (290877) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [83], ⟨areaIndex (0, 1, 3), true, ((mkRat (77169) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 83 (0, 2, 4) true, [((mkRat (-77169) 250000), []), (1, [1])]⟩,
    ⟨.endpoint 5 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 85 (0, 1, 3) false, [((mkRat (-77169) 250000), []), (1, [0])]⟩,
    ⟨.endpoint 13 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 29 (4, 5, 8) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 32 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 28 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 9 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 10 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 84 (3, 5, 8) false, [((mkRat (-290877) 1000000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 24 (3, 6, 8) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 30 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 11 (0, 6, 7) false, [((mkRat (-279) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩],
    [⟨0, 1, true, ((mkRat (77169) 250000))⟩,
    ⟨1, 11, true, ((mkRat (73327) 100000))⟩,
    ⟨2, 0, true, ((mkRat (77169) 250000))⟩,
    ⟨3, 4, false, ((mkRat (751229) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (423479) 1000000))⟩,
    ⟨5, 13, false, ((mkRat (853043) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (42081) 200000))⟩,
    ⟨7, 5, true, ((mkRat (78303) 500000))⟩,
    ⟨8, 4, true, ((mkRat (159319) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (375197) 500000))⟩,
    ⟨10, 6, false, ((mkRat (657309) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (435361) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (363289) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (733383) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (211903) 500000))⟩,
    ⟨5, 13, false, ((mkRat (106623) 125000))⟩,
    ⟨6, 6, true, ((mkRat (210581) 1000000))⟩,
    ⟨7, 5, true, ((mkRat (19603) 125000))⟩,
    ⟨8, 4, true, ((mkRat (79731) 500000))⟩,
    ⟨9, 4, false, ((mkRat (15001) 20000))⟩,
    ⟨10, 6, false, ((mkRat (26291) 40000))⟩,
    ⟨11, 12, true, ((mkRat (10887) 25000))⟩,
    ⟨12, 7, true, ((mkRat (2271) 6250))⟩,
    ⟨1, 11, true, ((mkRat (733413) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (423891) 1000000))⟩,
    ⟨5, 13, false, ((mkRat (852969) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (210627) 1000000))⟩,
    ⟨7, 5, true, ((mkRat (156881) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (319) 2000))⟩,
    ⟨9, 4, false, ((mkRat (18749) 25000))⟩,
    ⟨10, 6, false, ((mkRat (131453) 200000))⟩,
    ⟨11, 12, true, ((mkRat (435511) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (181689) 500000))⟩],
    [((mkRat (77169) 250000), 1), ((mkRat (77169) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (319) 2000), (mkRat (18749) 25000)), ((mkRat (156881) 1000000), (mkRat (646457) 1000000)), ((mkRat (210627) 1000000), (mkRat (131453) 200000)), ((mkRat (181689) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (423891) 1000000), (mkRat (441077) 500000)), ((mkRat (733413) 1000000), 1), ((mkRat (435511) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (852969) 1000000))]⟩⟩

def bittt_node_rpmpmmpmpStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]

def bittt_node_rpmpmmpmpStage0Facts0 : List SFact := (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpmmpmpStage0SignData1 : List SignStep := (bittt_node_rpmpmmpmpStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpmpStage0Facts1 : List SFact := bittt_node_rpmpmmpmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpStage0Facts0
theorem bittt_node_rpmpmmpmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts0 bittt_node_rpmpmmpmpStage0SignData1 = some bittt_node_rpmpmmpmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage0SignData2 : List SignStep := (bittt_node_rpmpmmpmpStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpmpStage0Facts2 : List SFact := bittt_node_rpmpmmpmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpStage0Facts1
theorem bittt_node_rpmpmmpmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts1 bittt_node_rpmpmmpmpStage0SignData2 = some bittt_node_rpmpmmpmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage0SignData3 : List SignStep := (bittt_node_rpmpmmpmpStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpmpStage0Facts3 : List SFact := bittt_node_rpmpmmpmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpStage0Facts2
theorem bittt_node_rpmpmmpmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts2 bittt_node_rpmpmmpmpStage0SignData3 = some bittt_node_rpmpmmpmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage0SignData4 : List SignStep := (bittt_node_rpmpmmpmpStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpmpStage0Facts4 : List SFact := bittt_node_rpmpmmpmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpStage0Facts3
theorem bittt_node_rpmpmmpmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts3 bittt_node_rpmpmmpmpStage0SignData4 = some bittt_node_rpmpmmpmpStage0Facts4 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts0 bittt_node_rpmpmmpmpStage0.signs = some bittt_node_rpmpmmpmpStage0Facts4 := by
  let chunks := bittt_node_rpmpmmpmpStage0SignData1 ++ (bittt_node_rpmpmmpmpStage0SignData2 ++ (bittt_node_rpmpmmpmpStage0SignData3 ++ (bittt_node_rpmpmmpmpStage0SignData4)))
  have hSteps : chunks = bittt_node_rpmpmmpmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts0 steps = some bittt_node_rpmpmmpmpStage0Facts4)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpStage0Signs3_checked (bittt_node_rpmpmmpmpStage0Signs4_checked))))

theorem bittt_node_rpmpmmpmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpStage0.area.seeds (40,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage0Seeds_checked : bittt_node_rpmpmmpmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpStage0Seeds0_checked, bittt_node_rpmpmmpmpStage0Seeds1_checked, bittt_node_rpmpmmpmpStage0Seeds2_checked, bittt_node_rpmpmmpmpStage0Seeds3_checked, bittt_node_rpmpmmpmpStage0Seeds4_checked, bittt_node_rpmpmmpmpStage0Seeds5_checked]

def bittt_node_rpmpmmpmpStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨78, false, ((mkRat (839514031551) 1000000000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨478, false, ((mkRat (236506691761) 500000000000))⟩,
    ⟨345, false, ((mkRat (805351) 1000000))⟩,
    ⟨36, false, ((mkRat (805351) 1000000))⟩,
    ⟨45, true, ((mkRat (26879) 250000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨46, true, ((mkRat (13649) 125000))⟩,
    ⟨467, true, ((mkRat (19167) 200000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨36, false, ((mkRat (789159) 1000000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨457, true, ((mkRat (56367) 200000))⟩,
    ⟨578, true, ((mkRat (156003) 1000000))⟩,
    ⟨45, true, ((mkRat (11163) 100000))⟩,
    ⟨35, true, ((mkRat (3089) 31250))⟩,
    ⟨235, true, ((mkRat (24041) 250000))⟩,
    ⟨345, false, ((mkRat (709897) 1000000))⟩,
    ⟨458, false, ((mkRat (173857) 250000))⟩,
    ⟨46, true, ((mkRat (124413) 1000000))⟩,
    ⟨459, false, ((mkRat (30789) 50000))⟩,
    ⟨36, false, ((mkRat (386969) 500000))⟩,
    ⟨78, true, ((mkRat (342003) 1000000))⟩,
    ⟨45, true, ((mkRat (58297) 500000))⟩,
    ⟨35, true, ((mkRat (99643) 1000000))⟩,
    ⟨46, true, ((mkRat (15633) 125000))⟩,
    ⟨467, true, ((mkRat (50151) 500000))⟩,
    ⟨245, true, ((mkRat (49289) 500000))⟩,
    ⟨36, false, ((mkRat (773287) 1000000))⟩,
    ⟨457, true, ((mkRat (143151) 500000))⟩,
    ⟨357, true, ((mkRat (58171) 500000))⟩,
    ⟨578, true, ((mkRat (163077) 1000000))⟩,
    ⟨45, true, ((mkRat (14613) 125000))⟩,
    ⟨35, true, ((mkRat (99693) 1000000))⟩,
    ⟨46, true, ((mkRat (7819) 62500))⟩,
    ⟨367, true, ((mkRat (15577) 125000))⟩,
    ⟨36, false, ((mkRat (773247) 1000000))⟩,
    ⟨78, true, ((mkRat (349077) 1000000))⟩,
    ⟨45, true, ((mkRat (29231) 250000))⟩,
    ⟨35, true, ((mkRat (6231) 62500))⟩,
    ⟨46, true, ((mkRat (125107) 1000000))⟩,
    ⟨36, false, ((mkRat (193311) 250000))⟩,
    ⟨36, true, ((mkRat (4464) 15625))⟩,
    ⟨578, true, ((mkRat (41267) 250000))⟩,
    ⟨45, true, ((mkRat (4677) 40000))⟩,
    ⟨24, true, ((mkRat (308503) 1000000))⟩,
    ⟨78, true, ((mkRat (87767) 250000))⟩,
    ⟨13, true, ((mkRat (308503) 1000000))⟩,
    ⟨578, true, ((mkRat (165629) 1000000))⟩,
    ⟨78, true, ((mkRat (351629) 1000000))⟩,
    ⟨578, true, ((mkRat (165787) 1000000))⟩,
    ⟨78, true, ((mkRat (351787) 1000000))⟩,
    ⟨578, true, ((mkRat (165831) 1000000))⟩,
    ⟨78, true, ((mkRat (351831) 1000000))⟩,
    ⟨578, true, ((mkRat (165843) 1000000))⟩,
    ⟨78, true, ((mkRat (351843) 1000000))⟩,
    ⟨358, true, ((mkRat (173633) 1000000))⟩,
    ⟨368, true, ((mkRat (133269) 1000000))⟩]
theorem bittt_node_rpmpmmpmpStage0Records_eq : bittt_node_rpmpmmpmpStage0Records = bittt_node_rpmpmmpmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpStage0Area0_checked :
    bittt_node_rpmpmmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 bittt_node_rpmpmmpmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage0Area1_checked :
    bittt_node_rpmpmmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 bittt_node_rpmpmmpmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage0Area2_checked :
    bittt_node_rpmpmmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 bittt_node_rpmpmmpmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage0Area3_checked :
    bittt_node_rpmpmmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 bittt_node_rpmpmmpmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage0Area4_checked :
    bittt_node_rpmpmmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 bittt_node_rpmpmmpmpStage0Records (48,9) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage0Area_checked :
    bittt_node_rpmpmmpmpStage0.area.check .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 9)] bittt_node_rpmpmmpmpStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpStage0Area0_checked, bittt_node_rpmpmmpmpStage0Area1_checked, bittt_node_rpmpmmpmpStage0Area2_checked, bittt_node_rpmpmmpmpStage0Area3_checked, bittt_node_rpmpmmpmpStage0Area4_checked]

theorem bittt_node_rpmpmmpmpStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 bittt_node_rpmpmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 bittt_node_rpmpmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpmpStage0.coordinate.factors (16,1)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 bittt_node_rpmpmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage0Factors_checked : bittt_node_rpmpmmpmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 bittt_node_rpmpmmpmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpStage0Factors0_checked, bittt_node_rpmpmmpmpStage0Factors1_checked, bittt_node_rpmpmmpmpStage0Factors2_checked]

def bittt_node_rpmpmmpmpStage0CutData1 : List Cut := (bittt_node_rpmpmmpmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpStage0CutBox1 : Box := [((mkRat (308503) 1000000), 1), ((mkRat (308503) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (110499) 1000000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (842091) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmpmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0CutData1 = some bittt_node_rpmpmmpmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage0CutData2 : List Cut := (bittt_node_rpmpmmpmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpStage0CutBox2 : Box := [((mkRat (308503) 1000000), 1), ((mkRat (308503) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (148899) 1000000), (mkRat (407) 500)), ((mkRat (69769) 500000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (842091) 1000000)), ((mkRat (83069) 250000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (106633) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmpmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage0CutBox1 bittt_node_rpmpmmpmpStage0CutData2 = some bittt_node_rpmpmmpmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage0CutData3 : List Cut := (bittt_node_rpmpmmpmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmpStage0CutBox3 : Box := [((mkRat (308503) 1000000), 1), ((mkRat (308503) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (148899) 1000000), (mkRat (383731) 500000)), ((mkRat (69769) 500000), (mkRat (646457) 1000000)), ((mkRat (19501) 125000), (mkRat (842091) 1000000)), ((mkRat (83069) 250000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (104311) 250000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (106633) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmpmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage0CutBox2 bittt_node_rpmpmmpmpStage0CutData3 = some bittt_node_rpmpmmpmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage0CutData4 : List Cut := (bittt_node_rpmpmmpmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmpStage0CutBox4 : Box := [((mkRat (308503) 1000000), 1), ((mkRat (308503) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (156691) 1000000), (mkRat (383731) 500000)), ((mkRat (152649) 1000000), (mkRat (646457) 1000000)), ((mkRat (93327) 500000), (mkRat (842091) 1000000)), ((mkRat (83069) 250000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (104311) 250000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (17329) 40000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (854131) 1000000))]
theorem bittt_node_rpmpmmpmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage0CutBox3 bittt_node_rpmpmmpmpStage0CutData4 = some bittt_node_rpmpmmpmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage0CutData5 : List Cut := (bittt_node_rpmpmmpmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmpStage0CutBox5 : Box := [((mkRat (308503) 1000000), 1), ((mkRat (308503) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (156691) 1000000), (mkRat (754351) 1000000)), ((mkRat (152649) 1000000), (mkRat (646457) 1000000)), ((mkRat (13109) 62500), (mkRat (842091) 1000000)), ((mkRat (176887) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (422261) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (17329) 40000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (426631) 500000))]
theorem bittt_node_rpmpmmpmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage0CutBox4 bittt_node_rpmpmmpmpStage0CutData5 = some bittt_node_rpmpmmpmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage0CutData6 : List Cut := (bittt_node_rpmpmmpmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmpStage0CutBox6 : Box := [((mkRat (308503) 1000000), 1), ((mkRat (308503) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (19847) 125000), (mkRat (754351) 1000000)), ((mkRat (155771) 1000000), (mkRat (646457) 1000000)), ((mkRat (13109) 62500), (mkRat (412009) 500000)), ((mkRat (22689) 62500), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (422261) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (434911) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (426631) 500000))]
theorem bittt_node_rpmpmmpmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage0CutBox5 bittt_node_rpmpmmpmpStage0CutData6 = some bittt_node_rpmpmmpmpStage0CutBox6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0.coordinate.updates = some bittt_node_rpmpmmpmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpStage0CutData1 ++ (bittt_node_rpmpmmpmpStage0CutData2 ++ (bittt_node_rpmpmmpmpStage0CutData3 ++ (bittt_node_rpmpmmpmpStage0CutData4 ++ (bittt_node_rpmpmmpmpStage0CutData5 ++ (bittt_node_rpmpmmpmpStage0CutData6)))))
  have hUpdates : chunks = bittt_node_rpmpmmpmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpStage0CutBox6 = bittt_node_rpmpmmpmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage0Input updates = some bittt_node_rpmpmmpmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmpStage0Cut5_checked (bittt_node_rpmpmmpmpStage0Cut6_checked)))))))

theorem bittt_node_rpmpmmpmpStage0Coordinate_checked :
    bittt_node_rpmpmmpmpStage0.coordinate.check .bittt bittt_node_rpmpmmpmpStage0Input bittt_node_rpmpmmpmpStage0Facts4 bittt_node_rpmpmmpmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpStage0Factors_checked bittt_node_rpmpmmpmpStage0Cuts_checked

theorem bittt_node_rpmpmmpmpStage0_checked : bittt_node_rpmpmmpmpStage0.check .bittt bittt_node_rpmpmmpmpStage0Input (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpStage0Signs_checked bittt_node_rpmpmmpmpStage0Area_checked (bittt_node_rpmpmmpmpStage0Records_eq ▸ bittt_node_rpmpmmpmpStage0Coordinate_checked)

def bittt_node_rpmpmmpmpStage1Input : Box := [((mkRat (308503) 1000000), 1), ((mkRat (308503) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (19847) 125000), (mkRat (754351) 1000000)), ((mkRat (155771) 1000000), (mkRat (646457) 1000000)), ((mkRat (13109) 62500), (mkRat (412009) 500000)), ((mkRat (22689) 62500), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (422261) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (434911) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (426631) 500000))]

def bittt_node_rpmpmmpmpStage1Facts0 : List SFact := (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpmmpmpStage1SignData1 : List SignStep := (bittt_node_rpmpmmpmpStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpmpStage1Facts1 : List SFact := bittt_node_rpmpmmpmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpStage1Facts0
theorem bittt_node_rpmpmmpmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts0 bittt_node_rpmpmmpmpStage1SignData1 = some bittt_node_rpmpmmpmpStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage1SignData2 : List SignStep := (bittt_node_rpmpmmpmpStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpmpStage1Facts2 : List SFact := bittt_node_rpmpmmpmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpStage1Facts1
theorem bittt_node_rpmpmmpmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts1 bittt_node_rpmpmmpmpStage1SignData2 = some bittt_node_rpmpmmpmpStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage1SignData3 : List SignStep := (bittt_node_rpmpmmpmpStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpmpStage1Facts3 : List SFact := bittt_node_rpmpmmpmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpStage1Facts2
theorem bittt_node_rpmpmmpmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts2 bittt_node_rpmpmmpmpStage1SignData3 = some bittt_node_rpmpmmpmpStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage1SignData4 : List SignStep := (bittt_node_rpmpmmpmpStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpmpStage1Facts4 : List SFact := bittt_node_rpmpmmpmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpStage1Facts3
theorem bittt_node_rpmpmmpmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts3 bittt_node_rpmpmmpmpStage1SignData4 = some bittt_node_rpmpmmpmpStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage1SignData5 : List SignStep := (bittt_node_rpmpmmpmpStage1.signs.drop 32).take 4
def bittt_node_rpmpmmpmpStage1Facts5 : List SFact := bittt_node_rpmpmmpmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpStage1Facts4
theorem bittt_node_rpmpmmpmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts4 bittt_node_rpmpmmpmpStage1SignData5 = some bittt_node_rpmpmmpmpStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts0 bittt_node_rpmpmmpmpStage1.signs = some bittt_node_rpmpmmpmpStage1Facts5 := by
  let chunks := bittt_node_rpmpmmpmpStage1SignData1 ++ (bittt_node_rpmpmmpmpStage1SignData2 ++ (bittt_node_rpmpmmpmpStage1SignData3 ++ (bittt_node_rpmpmmpmpStage1SignData4 ++ (bittt_node_rpmpmmpmpStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts0 steps = some bittt_node_rpmpmmpmpStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpStage1Signs4_checked (bittt_node_rpmpmmpmpStage1Signs5_checked)))))

theorem bittt_node_rpmpmmpmpStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpStage1.area.seeds (40,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage1Seeds_checked : bittt_node_rpmpmmpmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpStage1Seeds0_checked, bittt_node_rpmpmmpmpStage1Seeds1_checked, bittt_node_rpmpmmpmpStage1Seeds2_checked, bittt_node_rpmpmmpmpStage1Seeds3_checked, bittt_node_rpmpmmpmpStage1Seeds4_checked, bittt_node_rpmpmmpmpStage1Seeds5_checked]

def bittt_node_rpmpmmpmpStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (101769149) 125000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨78, false, ((mkRat (830839287573) 1000000000000))⟩,
    ⟨345, false, ((mkRat (658853287517) 907000000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨36, false, ((mkRat (805351) 1000000))⟩,
    ⟨45, true, ((mkRat (26879) 250000))⟩,
    ⟨234, true, ((mkRat (319) 2500))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨46, true, ((mkRat (60529) 500000))⟩,
    ⟨467, true, ((mkRat (49587) 500000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨36, false, ((mkRat (777293) 1000000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨457, true, ((mkRat (142587) 500000))⟩,
    ⟨578, true, ((mkRat (156003) 1000000))⟩,
    ⟨45, true, ((mkRat (57377) 500000))⟩,
    ⟨35, true, ((mkRat (24837) 250000))⟩,
    ⟨235, true, ((mkRat (48171) 500000))⟩,
    ⟨345, false, ((mkRat (353479) 500000))⟩,
    ⟨46, true, ((mkRat (125341) 1000000))⟩,
    ⟨36, false, ((mkRat (77301) 100000))⟩,
    ⟨45, true, ((mkRat (58467) 500000))⟩,
    ⟨35, true, ((mkRat (49849) 500000))⟩,
    ⟨46, true, ((mkRat (31407) 250000))⟩,
    ⟨467, true, ((mkRat (100461) 1000000))⟩,
    ⟨245, true, ((mkRat (19719) 200000))⟩,
    ⟨36, false, ((mkRat (772723) 1000000))⟩,
    ⟨36, true, ((mkRat (142849) 500000))⟩,
    ⟨457, true, ((mkRat (286461) 1000000))⟩,
    ⟨26, false, ((mkRat (415231) 500000))⟩,
    ⟨45, true, ((mkRat (117071) 1000000))⟩,
    ⟨35, true, ((mkRat (2493) 25000))⟩,
    ⟨46, true, ((mkRat (62823) 500000))⟩,
    ⟨36, false, ((mkRat (154541) 200000))⟩,
    ⟨45, true, ((mkRat (2927) 25000))⟩,
    ⟨35, true, ((mkRat (99721) 1000000))⟩,
    ⟨46, true, ((mkRat (125647) 1000000))⟩,
    ⟨36, false, ((mkRat (24147) 31250))⟩,
    ⟨359, true, ((mkRat (104877) 1000000))⟩,
    ⟨45, true, ((mkRat (117081) 1000000))⟩,
    ⟨24, true, ((mkRat (77169) 250000))⟩,
    ⟨358, true, ((mkRat (290877) 1000000))⟩,
    ⟨13, true, ((mkRat (77169) 250000))⟩]
theorem bittt_node_rpmpmmpmpStage1Records_eq : bittt_node_rpmpmmpmpStage1Records = bittt_node_rpmpmmpmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpStage1Area0_checked :
    bittt_node_rpmpmmpmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts5 bittt_node_rpmpmmpmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage1Area1_checked :
    bittt_node_rpmpmmpmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts5 bittt_node_rpmpmmpmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage1Area2_checked :
    bittt_node_rpmpmmpmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts5 bittt_node_rpmpmmpmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage1Area3_checked :
    bittt_node_rpmpmmpmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts5 bittt_node_rpmpmmpmpStage1Records (36,5) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage1Area_checked :
    bittt_node_rpmpmmpmpStage1.area.check .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 5)] bittt_node_rpmpmmpmpStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpStage1Area0_checked, bittt_node_rpmpmmpmpStage1Area1_checked, bittt_node_rpmpmmpmpStage1Area2_checked, bittt_node_rpmpmmpmpStage1Area3_checked]

theorem bittt_node_rpmpmmpmpStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts5 bittt_node_rpmpmmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpStage1.coordinate.factors (8,5)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts5 bittt_node_rpmpmmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage1Factors_checked : bittt_node_rpmpmmpmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts5 bittt_node_rpmpmmpmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpStage1Factors0_checked, bittt_node_rpmpmmpmpStage1Factors1_checked]

def bittt_node_rpmpmmpmpStage1CutData1 : List Cut := (bittt_node_rpmpmmpmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpStage1CutBox1 : Box := [((mkRat (77169) 250000), 1), ((mkRat (77169) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (19847) 125000), (mkRat (751229) 1000000)), ((mkRat (155771) 1000000), (mkRat (646457) 1000000)), ((mkRat (13109) 62500), (mkRat (412009) 500000)), ((mkRat (22689) 62500), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (423479) 1000000), (mkRat (441077) 500000)), ((mkRat (73327) 100000), 1), ((mkRat (434911) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (426631) 500000))]
theorem bittt_node_rpmpmmpmpStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1CutData1 = some bittt_node_rpmpmmpmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage1CutData2 : List Cut := (bittt_node_rpmpmmpmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpStage1CutBox2 : Box := [((mkRat (77169) 250000), 1), ((mkRat (77169) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (159319) 1000000), (mkRat (375197) 500000)), ((mkRat (78303) 500000), (mkRat (646457) 1000000)), ((mkRat (42081) 200000), (mkRat (412009) 500000)), ((mkRat (22689) 62500), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (423479) 1000000), (mkRat (441077) 500000)), ((mkRat (73327) 100000), 1), ((mkRat (434911) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (853043) 1000000))]
theorem bittt_node_rpmpmmpmpStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage1CutBox1 bittt_node_rpmpmmpmpStage1CutData2 = some bittt_node_rpmpmmpmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage1CutData3 : List Cut := (bittt_node_rpmpmmpmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmpStage1CutBox3 : Box := [((mkRat (77169) 250000), 1), ((mkRat (77169) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (159319) 1000000), (mkRat (375197) 500000)), ((mkRat (78303) 500000), (mkRat (646457) 1000000)), ((mkRat (42081) 200000), (mkRat (657309) 1000000)), ((mkRat (363289) 1000000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (211903) 500000), (mkRat (441077) 500000)), ((mkRat (733383) 1000000), 1), ((mkRat (435361) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (853043) 1000000))]
theorem bittt_node_rpmpmmpmpStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage1CutBox2 bittt_node_rpmpmmpmpStage1CutData3 = some bittt_node_rpmpmmpmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage1CutData4 : List Cut := (bittt_node_rpmpmmpmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmpStage1CutBox4 : Box := [((mkRat (77169) 250000), 1), ((mkRat (77169) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (79731) 500000), (mkRat (15001) 20000)), ((mkRat (19603) 125000), (mkRat (646457) 1000000)), ((mkRat (210581) 1000000), (mkRat (657309) 1000000)), ((mkRat (363289) 1000000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (211903) 500000), (mkRat (441077) 500000)), ((mkRat (733383) 1000000), 1), ((mkRat (435361) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (106623) 125000))]
theorem bittt_node_rpmpmmpmpStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage1CutBox3 bittt_node_rpmpmmpmpStage1CutData4 = some bittt_node_rpmpmmpmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage1CutData5 : List Cut := (bittt_node_rpmpmmpmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmpStage1CutBox5 : Box := [((mkRat (77169) 250000), 1), ((mkRat (77169) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (79731) 500000), (mkRat (15001) 20000)), ((mkRat (19603) 125000), (mkRat (646457) 1000000)), ((mkRat (210581) 1000000), (mkRat (26291) 40000)), ((mkRat (2271) 6250), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (423891) 1000000), (mkRat (441077) 500000)), ((mkRat (733413) 1000000), 1), ((mkRat (10887) 25000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (106623) 125000))]
theorem bittt_node_rpmpmmpmpStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage1CutBox4 bittt_node_rpmpmmpmpStage1CutData5 = some bittt_node_rpmpmmpmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage1CutData6 : List Cut := (bittt_node_rpmpmmpmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmpStage1CutBox6 : Box := [((mkRat (77169) 250000), 1), ((mkRat (77169) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (319) 2000), (mkRat (18749) 25000)), ((mkRat (156881) 1000000), (mkRat (646457) 1000000)), ((mkRat (210627) 1000000), (mkRat (26291) 40000)), ((mkRat (2271) 6250), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (423891) 1000000), (mkRat (441077) 500000)), ((mkRat (733413) 1000000), 1), ((mkRat (10887) 25000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (852969) 1000000))]
theorem bittt_node_rpmpmmpmpStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage1CutBox5 bittt_node_rpmpmmpmpStage1CutData6 = some bittt_node_rpmpmmpmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmpStage1CutData7 : List Cut := (bittt_node_rpmpmmpmpStage1.coordinate.updates.drop 30).take 3
def bittt_node_rpmpmmpmpStage1CutBox7 : Box := [((mkRat (77169) 250000), 1), ((mkRat (77169) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (319) 2000), (mkRat (18749) 25000)), ((mkRat (156881) 1000000), (mkRat (646457) 1000000)), ((mkRat (210627) 1000000), (mkRat (131453) 200000)), ((mkRat (181689) 500000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (423891) 1000000), (mkRat (441077) 500000)), ((mkRat (733413) 1000000), 1), ((mkRat (435511) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (852969) 1000000))]
theorem bittt_node_rpmpmmpmpStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage1CutBox6 bittt_node_rpmpmmpmpStage1CutData7 = some bittt_node_rpmpmmpmpStage1CutBox7 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1.coordinate.updates = some bittt_node_rpmpmmpmpStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpStage1CutData1 ++ (bittt_node_rpmpmmpmpStage1CutData2 ++ (bittt_node_rpmpmmpmpStage1CutData3 ++ (bittt_node_rpmpmmpmpStage1CutData4 ++ (bittt_node_rpmpmmpmpStage1CutData5 ++ (bittt_node_rpmpmmpmpStage1CutData6 ++ (bittt_node_rpmpmmpmpStage1CutData7))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpStage1CutBox7 = bittt_node_rpmpmmpmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage1Input updates = some bittt_node_rpmpmmpmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmpStage1Cut6_checked (bittt_node_rpmpmmpmpStage1Cut7_checked))))))))

theorem bittt_node_rpmpmmpmpStage1Coordinate_checked :
    bittt_node_rpmpmmpmpStage1.coordinate.check .bittt bittt_node_rpmpmmpmpStage1Input bittt_node_rpmpmmpmpStage1Facts5 bittt_node_rpmpmmpmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpStage1Factors_checked bittt_node_rpmpmmpmpStage1Cuts_checked

theorem bittt_node_rpmpmmpmpStage1_checked : bittt_node_rpmpmmpmpStage1.check .bittt bittt_node_rpmpmmpmpStage1Input (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpStage1Signs_checked bittt_node_rpmpmmpmpStage1Area_checked (bittt_node_rpmpmmpmpStage1Records_eq ▸ bittt_node_rpmpmmpmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
