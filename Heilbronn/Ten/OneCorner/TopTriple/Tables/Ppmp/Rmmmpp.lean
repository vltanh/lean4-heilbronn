module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmpp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmmmppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .capacity ⟨(0, 1, 4), [], 6, ((0, 4, 6), false)⟩ false ((mkRat (10940837993) 50000000000)),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40867815951) 250000000000))),
    (.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (99587) 250000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (10940837993) 50000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (26360338397) 40000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [30, 24, 12], ⟨areaIndex (0, 4, 9), false, ((mkRat (141499) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [34, 21, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (94999) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 8, 9⟩), [9, 11, 7, 12, 34], ⟨areaIndex (0, 6, 8), true, ((mkRat (129313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 18, 4, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (71951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [19, 37, 20, 6, 28], ⟨areaIndex (3, 4, 7), true, ((mkRat (67537) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [38, 9, 22, 6, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (368079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 6, 8, 9⟩), [24, 7, 21, 9, 34], ⟨areaIndex (4, 6, 8), true, ((mkRat (129313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [13, 27, 26], ⟨areaIndex (0, 1, 3), false, ((mkRat (4649) 5000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [33, 27, 9], ⟨areaIndex (0, 3, 8), false, ((mkRat (471001) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [31, 17, 15, 14, 0, 4, 5], ⟨areaIndex (0, 2, 6), true, ((mkRat (36509) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 38, 4, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (149723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [39, 44, 20, 6, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (152007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [45, 9, 22, 6, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (380161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [45, 10, 23, 6, 29], ⟨areaIndex (3, 4, 9), true, ((mkRat (13417) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [47, 9, 24, 6, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (280479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 45, 4, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (76033) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [46, 49, 20, 6, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (19359) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [50, 9, 22, 6, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (191103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [50, 48, 23, 6, 29], ⟨areaIndex (3, 4, 9), true, ((mkRat (33807) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [52, 9, 24, 6, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (56323) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 50, 4, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (152463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [51, 54, 20, 6, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (38841) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [55, 9, 22, 6, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (382557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [55, 53, 23, 6, 29], ⟨areaIndex (3, 4, 9), true, ((mkRat (135551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [57, 9, 24, 6, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (140981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 55, 4, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (152531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [56, 59, 20, 6, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (19431) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [60, 9, 22, 6, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (382617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [60, 58, 23, 6, 29], ⟨areaIndex (3, 4, 9), true, ((mkRat (135631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [62, 9, 24, 6, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (4407) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 60, 4, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (76271) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [61, 64, 20, 6, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (77731) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [65, 9, 22, 6, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (382627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [65, 63, 23, 6, 29], ⟨areaIndex (3, 4, 9), true, ((mkRat (4239) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [67, 9, 24, 6, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (282067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [66, 6, 30], ⟨areaIndex (0, 3, 8), true, ((mkRat (577739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [30, 24, 12, 68, 64, 65, 20], ⟨areaIndex (3, 7, 9), true, ((mkRat (13511) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [69, 2, 9, 1, 27], ⟨areaIndex (0, 1, 8), true, ((mkRat (170977) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 65, 4, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (4767) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [66, 72, 20, 6, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (31093) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [73, 9, 22, 6, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (382629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [73, 68, 23, 6, 29], ⟨areaIndex (3, 4, 9), true, ((mkRat (33913) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [75, 9, 24, 6, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (282071) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 25, 9, 70, 69, 23, 33], ⟨areaIndex (0, 7, 9), true, ((mkRat (33563) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 25, 73, 12, 72, 24, 29], ⟨areaIndex (3, 8, 9), true, ((mkRat (120017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, false⟩, [34, 21, 11, 7, 8, 77], ⟨areaIndex (0, 6, 7), true, ((mkRat (159997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 73, 4, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (30509) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [73, 76, 23, 6, 29], ⟨areaIndex (3, 4, 9), true, ((mkRat (135653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [81, 9, 24, 6, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (35259) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [30, 24, 12, 82, 80, 73, 20], ⟨areaIndex (3, 7, 9), true, ((mkRat (108089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [34, 21, 11, 7, 80, 73, 83], ⟨areaIndex (3, 6, 7), true, ((mkRat (61589) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 41 (0, 1, 3) false, [((mkRat (4649) 5000), []), (-1, [0])]⟩,
    ⟨.endpoint 9 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 71 (0, 1, 8) false, [((mkRat (-170977) 500000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 16 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 20 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 74 (3, 4, 8) false, [((mkRat (-1382629) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 13 (1, 3, 4) true, [((mkRat (721) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 22 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 43 (0, 2, 6) true, [((mkRat (-36509) 250000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 84 (3, 6, 7) false, [((mkRat (-61589) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 40 (4, 6, 8) true, [((mkRat (-129313) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 1, 6) false, [((mkRat (-93) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 83 (3, 7, 9) true, [((mkRat (-108089) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 24 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 81 (3, 4, 9) false, [((mkRat (-1135653) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 23 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 78 (3, 8, 9) true, [((mkRat (-120017) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 79 (0, 6, 7) false, [((mkRat (-159997) 1000000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 36 (0, 6, 8) false, [((mkRat (-129313) 1000000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 12 (0, 8, 9) true, [((mkRat (-93) 1000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 14 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 7 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 35 (0, 4, 6) false, [((mkRat (94999) 250000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 15 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 21 (4, 6, 9) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 13]), (-1, [6]), (1, [6, 13]), (-1, [7, 12]), (1, [12])]⟩,
    ⟨.relation (.quad (4, 6, 7, 8) [9] false), [((mkRat (-449) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (99601) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104233) 1000000))⟩,
    ⟨1, 0, false, ((mkRat (4649) 5000))⟩,
    ⟨2, 3, false, ((mkRat (181563) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (759311) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (418391) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (256109) 500000))⟩,
    ⟨4, 3, true, ((mkRat (100021) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (892141) 1000000))⟩,
    ⟨6, 2, false, ((mkRat (226723) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (948719) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (490623) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (408623) 500000))⟩,
    ⟨7, 11, true, ((mkRat (177821) 250000))⟩,
    ⟨8, 0, false, ((mkRat (34313) 40000))⟩,
    ⟨9, 9, false, ((mkRat (611001) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (89827) 100000))⟩,
    ⟨10, 7, true, ((mkRat (163691) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (151387) 200000))⟩,
    ⟨12, 7, false, ((mkRat (102463) 125000))⟩,
    ⟨13, 6, true, ((mkRat (108413) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (78671) 100000))⟩,
    ⟨15, 13, false, ((mkRat (435167) 500000))⟩,
    ⟨16, 12, true, ((mkRat (190867) 500000))⟩,
    ⟨16, 13, true, ((mkRat (467253) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (498639) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (348719) 500000))⟩,
    ⟨18, 12, false, ((mkRat (744993) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (106593) 500000))⟩,
    ⟨20, 6, false, ((mkRat (601809) 1000000))⟩,
    ⟨20, 7, true, ((mkRat (277391) 1000000))⟩,
    ⟨21, 12, false, ((mkRat (344149) 500000))⟩,
    ⟨22, 7, true, ((mkRat (44961) 125000))⟩,
    ⟨23, 6, true, ((mkRat (8061) 62500))⟩,
    ⟨24, 6, false, ((mkRat (66103) 125000))⟩,
    ⟨0, 1, true, ((mkRat (25637) 62500))⟩,
    ⟨0, 2, true, ((mkRat (104243) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (34301) 250000))⟩,
    ⟨2, 10, true, ((mkRat (156769) 200000))⟩,
    ⟨4, 0, true, ((mkRat (338911) 500000))⟩,
    ⟨4, 3, true, ((mkRat (108413) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (82703) 100000))⟩,
    ⟨6, 2, false, ((mkRat (36151) 200000))⟩,
    ⟨6, 8, true, ((mkRat (979171) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (534489) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (816481) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (819079) 1000000))⟩,
    ⟨9, 9, false, ((mkRat (605971) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (470937) 500000))⟩,
    ⟨25, 6, true, ((mkRat (76589) 500000))⟩,
    ⟨12, 7, false, ((mkRat (817373) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (868657) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (138469) 250000))⟩,
    ⟨17, 13, true, ((mkRat (398397) 500000))⟩,
    ⟨21, 12, false, ((mkRat (654273) 1000000))⟩,
    ⟨22, 7, true, ((mkRat (467499) 1000000))⟩,
    ⟨24, 6, false, ((mkRat (492143) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (128627) 250000))⟩,
    ⟨0, 2, true, ((mkRat (2249) 20000))⟩,
    ⟨2, 3, false, ((mkRat (3251) 25000))⟩,
    ⟨2, 10, true, ((mkRat (796111) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (178791) 250000))⟩,
    ⟨4, 3, true, ((mkRat (56771) 500000))⟩,
    ⟨5, 1, false, ((mkRat (163261) 200000))⟩,
    ⟨6, 2, false, ((mkRat (149841) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (123851) 125000))⟩,
    ⟨6, 9, true, ((mkRat (28429) 50000))⟩,
    ⟨6, 10, false, ((mkRat (811559) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (162393) 200000))⟩,
    ⟨9, 9, false, ((mkRat (600297) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (243691) 250000))⟩,
    ⟨25, 6, true, ((mkRat (213433) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (814743) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (433383) 500000))⟩,
    ⟨17, 12, true, ((mkRat (18751) 31250))⟩,
    ⟨17, 13, true, ((mkRat (840091) 1000000))⟩,
    ⟨21, 12, false, ((mkRat (156559) 250000))⟩,
    ⟨22, 7, true, ((mkRat (255771) 500000))⟩,
    ⟨26, 7, false, ((mkRat (792647) 1000000))⟩,
    ⟨24, 6, false, ((mkRat (7548) 15625))⟩,
    ⟨27, 7, false, ((mkRat (156917) 200000))⟩],
    [((mkRat (178791) 250000), (mkRat (162393) 200000)), ((mkRat (128627) 250000), (mkRat (163261) 200000)), ((mkRat (2249) 20000), (mkRat (149841) 1000000)), ((mkRat (56771) 500000), (mkRat (3251) 25000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (213433) 1000000), (mkRat (7548) 15625)), ((mkRat (255771) 500000), (mkRat (156917) 200000)), ((mkRat (123851) 125000), 1), ((mkRat (28429) 50000), (mkRat (600297) 1000000)), ((mkRat (796111) 1000000), (mkRat (811559) 1000000)), ((mkRat (243691) 250000), 1), ((mkRat (18751) 31250), (mkRat (156559) 250000)), ((mkRat (840091) 1000000), (mkRat (433383) 500000))]⟩⟩

def ppmp_node_rmmmppEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-3430921941) 7812500000)),
    .box (0, 3, 9) true ((mkRat (-186563792881) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-557027833) 5000000000)),
    .box (0, 4, 9) false ((mkRat (-6091471867) 12500000000)),
    .box (0, 7, 9) true ((mkRat (-114110322859) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-123349306541) 250000000000)),
    .box (1, 3, 9) true ((mkRat (-830901539) 1953125000)),
    .box (1, 6, 8) true ((mkRat (932030539) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (3362076993) 200000000000)),
    .box (1, 7, 9) true ((mkRat (-9679689949) 62500000000)),
    .box (1, 8, 9) false ((mkRat (-16367169841) 500000000000)),
    .box (2, 4, 9) false ((mkRat (-72050410023) 200000000000)),
    .box (2, 6, 7) false ((mkRat (-6538033387) 25000000000)),
    .box (2, 6, 8) false ((mkRat (-17469444293) 100000000000)),
    .box (2, 6, 9) false ((mkRat (-17539554671) 250000000000)),
    .box (2, 7, 9) true ((mkRat (-254667831793) 1000000000000)),
    .box (2, 8, 9) true ((mkRat (-124844145873) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-37126059641) 125000000000)),
    .box (3, 6, 9) false ((mkRat (-804158311) 7812500000)),
    .box (4, 6, 7) true ((mkRat (-2955362279) 100000000000)),
    .box (4, 6, 9) true ((mkRat (-2799395787) 62500000000)),
    .box (6, 7, 9) true ((mkRat (-3108544931) 62500000000))],
   .unsigned (6, 8, 9) ((mkRat (7813502621) 125000000000)) ((mkRat (56581833177) 1000000000000))⟩

def ppmp_node_rmmmppStage0Input : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rmmmppStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))

def ppmp_node_rmmmppStage0SignData1 : List SignStep := (ppmp_node_rmmmppStage0.signs.drop 0).take 8
def ppmp_node_rmmmppStage0Facts1 : List SFact := ppmp_node_rmmmppStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmppStage0Facts0
theorem ppmp_node_rmmmppStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts0 ppmp_node_rmmmppStage0SignData1 = some ppmp_node_rmmmppStage0Facts1 := by
  decide +kernel

def ppmp_node_rmmmppStage0SignData2 : List SignStep := (ppmp_node_rmmmppStage0.signs.drop 8).take 8
def ppmp_node_rmmmppStage0Facts2 : List SFact := ppmp_node_rmmmppStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmppStage0Facts1
theorem ppmp_node_rmmmppStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts1 ppmp_node_rmmmppStage0SignData2 = some ppmp_node_rmmmppStage0Facts2 := by
  decide +kernel

def ppmp_node_rmmmppStage0SignData3 : List SignStep := (ppmp_node_rmmmppStage0.signs.drop 16).take 3
def ppmp_node_rmmmppStage0Facts3 : List SFact := ppmp_node_rmmmppStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmppStage0Facts2
theorem ppmp_node_rmmmppStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts2 ppmp_node_rmmmppStage0SignData3 = some ppmp_node_rmmmppStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmmmppStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts0 ppmp_node_rmmmppStage0.signs = some ppmp_node_rmmmppStage0Facts3 := by
  let chunks := ppmp_node_rmmmppStage0SignData1 ++ (ppmp_node_rmmmppStage0SignData2 ++ (ppmp_node_rmmmppStage0SignData3))
  have hSteps : chunks = ppmp_node_rmmmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts0 steps = some ppmp_node_rmmmppStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmmmppStage0Signs1_checked (replaySigns_compose ppmp_node_rmmmppStage0Signs2_checked (ppmp_node_rmmmppStage0Signs3_checked)))

theorem ppmp_node_rmmmppStage0Seeds0_checked :
    (listSlice ppmp_node_rmmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmppStage0Seeds1_checked :
    (listSlice ppmp_node_rmmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmppStage0Seeds2_checked :
    (listSlice ppmp_node_rmmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmppStage0Seeds3_checked :
    (listSlice ppmp_node_rmmmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmppStage0Seeds4_checked :
    (listSlice ppmp_node_rmmmppStage0.area.seeds (32,2)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmppStage0Seeds_checked : ppmp_node_rmmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmppStage0Seeds0_checked, ppmp_node_rmmmppStage0Seeds1_checked, ppmp_node_rmmmppStage0Seeds2_checked, ppmp_node_rmmmppStage0Seeds3_checked, ppmp_node_rmmmppStage0Seeds4_checked]

def ppmp_node_rmmmppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40867815951) 250000000000))⟩,
    ⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (99587) 250000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (10940837993) 50000000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨134, false, ((mkRat (26360338397) 40000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨49, false, ((mkRat (141499) 250000))⟩,
    ⟨46, false, ((mkRat (94999) 250000))⟩,
    ⟨68, true, ((mkRat (129313) 1000000))⟩,
    ⟨37, true, ((mkRat (71951) 500000))⟩,
    ⟨347, true, ((mkRat (67537) 500000))⟩,
    ⟨348, true, ((mkRat (368079) 1000000))⟩,
    ⟨468, true, ((mkRat (129313) 1000000))⟩,
    ⟨13, false, ((mkRat (4649) 5000))⟩,
    ⟨38, false, ((mkRat (471001) 500000))⟩,
    ⟨26, true, ((mkRat (36509) 250000))⟩,
    ⟨37, true, ((mkRat (149723) 1000000))⟩,
    ⟨347, true, ((mkRat (152007) 1000000))⟩,
    ⟨348, true, ((mkRat (380161) 1000000))⟩,
    ⟨349, true, ((mkRat (13417) 100000))⟩,
    ⟨49, true, ((mkRat (280479) 1000000))⟩,
    ⟨37, true, ((mkRat (76033) 500000))⟩,
    ⟨347, true, ((mkRat (19359) 125000))⟩,
    ⟨348, true, ((mkRat (191103) 500000))⟩,
    ⟨349, true, ((mkRat (33807) 250000))⟩,
    ⟨49, true, ((mkRat (56323) 200000))⟩,
    ⟨37, true, ((mkRat (152463) 1000000))⟩,
    ⟨347, true, ((mkRat (38841) 250000))⟩,
    ⟨348, true, ((mkRat (382557) 1000000))⟩,
    ⟨349, true, ((mkRat (135551) 1000000))⟩,
    ⟨49, true, ((mkRat (140981) 500000))⟩,
    ⟨37, true, ((mkRat (152531) 1000000))⟩,
    ⟨347, true, ((mkRat (19431) 125000))⟩,
    ⟨348, true, ((mkRat (382617) 1000000))⟩,
    ⟨349, true, ((mkRat (135631) 1000000))⟩,
    ⟨49, true, ((mkRat (4407) 15625))⟩,
    ⟨37, true, ((mkRat (76271) 500000))⟩,
    ⟨347, true, ((mkRat (77731) 500000))⟩,
    ⟨348, true, ((mkRat (382627) 1000000))⟩,
    ⟨349, true, ((mkRat (4239) 31250))⟩,
    ⟨49, true, ((mkRat (282067) 1000000))⟩,
    ⟨38, true, ((mkRat (577739) 1000000))⟩,
    ⟨379, true, ((mkRat (13511) 125000))⟩,
    ⟨18, true, ((mkRat (170977) 500000))⟩,
    ⟨37, true, ((mkRat (4767) 31250))⟩,
    ⟨347, true, ((mkRat (31093) 200000))⟩,
    ⟨348, true, ((mkRat (382629) 1000000))⟩,
    ⟨349, true, ((mkRat (33913) 250000))⟩,
    ⟨49, true, ((mkRat (282071) 1000000))⟩,
    ⟨79, true, ((mkRat (33563) 100000))⟩,
    ⟨389, true, ((mkRat (120017) 1000000))⟩,
    ⟨67, true, ((mkRat (159997) 1000000))⟩,
    ⟨37, true, ((mkRat (30509) 200000))⟩,
    ⟨349, true, ((mkRat (135653) 1000000))⟩,
    ⟨49, true, ((mkRat (35259) 125000))⟩,
    ⟨379, true, ((mkRat (108089) 1000000))⟩,
    ⟨367, true, ((mkRat (61589) 500000))⟩]
theorem ppmp_node_rmmmppStage0Records_eq : ppmp_node_rmmmppStage0Records = ppmp_node_rmmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmppStage0Area0_checked :
    ppmp_node_rmmmppStage0.area.checkSlice .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 ppmp_node_rmmmppStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmppStage0Area1_checked :
    ppmp_node_rmmmppStage0.area.checkSlice .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 ppmp_node_rmmmppStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmppStage0Area2_checked :
    ppmp_node_rmmmppStage0.area.checkSlice .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 ppmp_node_rmmmppStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmppStage0Area3_checked :
    ppmp_node_rmmmppStage0.area.checkSlice .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 ppmp_node_rmmmppStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmppStage0Area4_checked :
    ppmp_node_rmmmppStage0.area.checkSlice .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 ppmp_node_rmmmppStage0Records (48,3) = true := by
  decide +kernel

theorem ppmp_node_rmmmppStage0Area_checked :
    ppmp_node_rmmmppStage0.area.check .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 3)] ppmp_node_rmmmppStage0Records_eq (by decide +kernel) ppmp_node_rmmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmppStage0Area0_checked, ppmp_node_rmmmppStage0Area1_checked, ppmp_node_rmmmppStage0Area2_checked, ppmp_node_rmmmppStage0Area3_checked, ppmp_node_rmmmppStage0Area4_checked]

theorem ppmp_node_rmmmppStage0Factors0_checked :
    (listSlice ppmp_node_rmmmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 ppmp_node_rmmmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmppStage0Factors1_checked :
    (listSlice ppmp_node_rmmmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 ppmp_node_rmmmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmppStage0Factors2_checked :
    (listSlice ppmp_node_rmmmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 ppmp_node_rmmmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmppStage0Factors3_checked :
    (listSlice ppmp_node_rmmmppStage0.coordinate.factors (24,4)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 ppmp_node_rmmmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmppStage0Factors_checked : ppmp_node_rmmmppStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 ppmp_node_rmmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmppStage0Factors0_checked, ppmp_node_rmmmppStage0Factors1_checked, ppmp_node_rmmmppStage0Factors2_checked, ppmp_node_rmmmppStage0Factors3_checked]

def ppmp_node_rmmmppStage0CutData1 : List Cut := (ppmp_node_rmmmppStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmmmppStage0CutBox1 : Box := [((mkRat (410373) 1000000), (mkRat (4649) 5000)), ((mkRat (99601) 250000), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (181563) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (759311) 1000000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmmppStage0Cut1_checked : fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0CutData1 = some ppmp_node_rmmmppStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmmmppStage0CutData2 : List Cut := (ppmp_node_rmmmppStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmmmppStage0CutBox2 : Box := [((mkRat (256109) 500000), (mkRat (4649) 5000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (226723) 1000000)), ((mkRat (100021) 1000000), (mkRat (181563) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (759311) 1000000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmmppStage0Cut2_checked : fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0CutBox1 ppmp_node_rmmmppStage0CutData2 = some ppmp_node_rmmmppStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmmmppStage0CutData3 : List Cut := (ppmp_node_rmmmppStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmmmppStage0CutBox3 : Box := [((mkRat (256109) 500000), (mkRat (34313) 40000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (226723) 1000000)), ((mkRat (100021) 1000000), (mkRat (181563) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (948719) 1000000), 1), ((mkRat (490623) 1000000), (mkRat (613113) 1000000)), ((mkRat (759311) 1000000), (mkRat (408623) 500000)), ((mkRat (177821) 250000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmmppStage0Cut3_checked : fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0CutBox2 ppmp_node_rmmmppStage0CutData3 = some ppmp_node_rmmmppStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmmmppStage0CutData4 : List Cut := (ppmp_node_rmmmppStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rmmmppStage0CutBox4 : Box := [((mkRat (256109) 500000), (mkRat (34313) 40000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (226723) 1000000)), ((mkRat (100021) 1000000), (mkRat (181563) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (151387) 200000)), ((mkRat (163691) 1000000), (mkRat (102463) 125000)), ((mkRat (948719) 1000000), 1), ((mkRat (490623) 1000000), (mkRat (611001) 1000000)), ((mkRat (759311) 1000000), (mkRat (408623) 500000)), ((mkRat (89827) 100000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmmppStage0Cut4_checked : fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0CutBox3 ppmp_node_rmmmppStage0CutData4 = some ppmp_node_rmmmppStage0CutBox4 := by
  decide +kernel

def ppmp_node_rmmmppStage0CutData5 : List Cut := (ppmp_node_rmmmppStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rmmmppStage0CutBox5 : Box := [((mkRat (256109) 500000), (mkRat (34313) 40000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (226723) 1000000)), ((mkRat (100021) 1000000), (mkRat (181563) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (108413) 1000000), (mkRat (151387) 200000)), ((mkRat (163691) 1000000), (mkRat (102463) 125000)), ((mkRat (948719) 1000000), 1), ((mkRat (490623) 1000000), (mkRat (611001) 1000000)), ((mkRat (759311) 1000000), (mkRat (408623) 500000)), ((mkRat (89827) 100000), 1), ((mkRat (190867) 500000), (mkRat (78671) 100000)), ((mkRat (467253) 1000000), (mkRat (435167) 500000))]
theorem ppmp_node_rmmmppStage0Cut5_checked : fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0CutBox4 ppmp_node_rmmmppStage0CutData5 = some ppmp_node_rmmmppStage0CutBox5 := by
  decide +kernel

def ppmp_node_rmmmppStage0CutData6 : List Cut := (ppmp_node_rmmmppStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rmmmppStage0CutBox6 : Box := [((mkRat (256109) 500000), (mkRat (34313) 40000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (226723) 1000000)), ((mkRat (100021) 1000000), (mkRat (181563) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (108413) 1000000), (mkRat (601809) 1000000)), ((mkRat (106593) 500000), (mkRat (102463) 125000)), ((mkRat (948719) 1000000), 1), ((mkRat (490623) 1000000), (mkRat (611001) 1000000)), ((mkRat (759311) 1000000), (mkRat (408623) 500000)), ((mkRat (89827) 100000), 1), ((mkRat (498639) 1000000), (mkRat (744993) 1000000)), ((mkRat (348719) 500000), (mkRat (435167) 500000))]
theorem ppmp_node_rmmmppStage0Cut6_checked : fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0CutBox5 ppmp_node_rmmmppStage0CutData6 = some ppmp_node_rmmmppStage0CutBox6 := by
  decide +kernel

def ppmp_node_rmmmppStage0CutData7 : List Cut := (ppmp_node_rmmmppStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rmmmppStage0CutBox7 : Box := [((mkRat (256109) 500000), (mkRat (34313) 40000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (226723) 1000000)), ((mkRat (100021) 1000000), (mkRat (181563) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (8061) 62500), (mkRat (66103) 125000)), ((mkRat (44961) 125000), (mkRat (102463) 125000)), ((mkRat (948719) 1000000), 1), ((mkRat (490623) 1000000), (mkRat (611001) 1000000)), ((mkRat (759311) 1000000), (mkRat (408623) 500000)), ((mkRat (89827) 100000), 1), ((mkRat (498639) 1000000), (mkRat (344149) 500000)), ((mkRat (348719) 500000), (mkRat (435167) 500000))]
theorem ppmp_node_rmmmppStage0Cut7_checked : fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0CutBox6 ppmp_node_rmmmppStage0CutData7 = some ppmp_node_rmmmppStage0CutBox7 := by
  decide +kernel

def ppmp_node_rmmmppStage0CutData8 : List Cut := (ppmp_node_rmmmppStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rmmmppStage0CutBox8 : Box := [((mkRat (338911) 500000), (mkRat (34313) 40000)), ((mkRat (25637) 62500), (mkRat (892141) 1000000)), ((mkRat (104243) 1000000), (mkRat (226723) 1000000)), ((mkRat (100021) 1000000), (mkRat (34301) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (8061) 62500), (mkRat (66103) 125000)), ((mkRat (44961) 125000), (mkRat (102463) 125000)), ((mkRat (948719) 1000000), 1), ((mkRat (490623) 1000000), (mkRat (611001) 1000000)), ((mkRat (156769) 200000), (mkRat (408623) 500000)), ((mkRat (89827) 100000), 1), ((mkRat (498639) 1000000), (mkRat (344149) 500000)), ((mkRat (348719) 500000), (mkRat (435167) 500000))]
theorem ppmp_node_rmmmppStage0Cut8_checked : fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0CutBox7 ppmp_node_rmmmppStage0CutData8 = some ppmp_node_rmmmppStage0CutBox8 := by
  decide +kernel

def ppmp_node_rmmmppStage0CutData9 : List Cut := (ppmp_node_rmmmppStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rmmmppStage0CutBox9 : Box := [((mkRat (338911) 500000), (mkRat (34313) 40000)), ((mkRat (25637) 62500), (mkRat (82703) 100000)), ((mkRat (104243) 1000000), (mkRat (36151) 200000)), ((mkRat (108413) 1000000), (mkRat (34301) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (8061) 62500), (mkRat (66103) 125000)), ((mkRat (44961) 125000), (mkRat (102463) 125000)), ((mkRat (979171) 1000000), 1), ((mkRat (534489) 1000000), (mkRat (611001) 1000000)), ((mkRat (156769) 200000), (mkRat (408623) 500000)), ((mkRat (89827) 100000), 1), ((mkRat (498639) 1000000), (mkRat (344149) 500000)), ((mkRat (348719) 500000), (mkRat (435167) 500000))]
theorem ppmp_node_rmmmppStage0Cut9_checked : fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0CutBox8 ppmp_node_rmmmppStage0CutData9 = some ppmp_node_rmmmppStage0CutBox9 := by
  decide +kernel

def ppmp_node_rmmmppStage0CutData10 : List Cut := (ppmp_node_rmmmppStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rmmmppStage0CutBox10 : Box := [((mkRat (338911) 500000), (mkRat (819079) 1000000)), ((mkRat (25637) 62500), (mkRat (82703) 100000)), ((mkRat (104243) 1000000), (mkRat (36151) 200000)), ((mkRat (108413) 1000000), (mkRat (34301) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (76589) 500000), (mkRat (66103) 125000)), ((mkRat (44961) 125000), (mkRat (102463) 125000)), ((mkRat (979171) 1000000), 1), ((mkRat (534489) 1000000), (mkRat (605971) 1000000)), ((mkRat (156769) 200000), (mkRat (816481) 1000000)), ((mkRat (470937) 500000), 1), ((mkRat (498639) 1000000), (mkRat (344149) 500000)), ((mkRat (348719) 500000), (mkRat (435167) 500000))]
theorem ppmp_node_rmmmppStage0Cut10_checked : fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0CutBox9 ppmp_node_rmmmppStage0CutData10 = some ppmp_node_rmmmppStage0CutBox10 := by
  decide +kernel

def ppmp_node_rmmmppStage0CutData11 : List Cut := (ppmp_node_rmmmppStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rmmmppStage0CutBox11 : Box := [((mkRat (338911) 500000), (mkRat (819079) 1000000)), ((mkRat (25637) 62500), (mkRat (82703) 100000)), ((mkRat (104243) 1000000), (mkRat (36151) 200000)), ((mkRat (108413) 1000000), (mkRat (34301) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (76589) 500000), (mkRat (66103) 125000)), ((mkRat (44961) 125000), (mkRat (817373) 1000000)), ((mkRat (979171) 1000000), 1), ((mkRat (534489) 1000000), (mkRat (605971) 1000000)), ((mkRat (156769) 200000), (mkRat (816481) 1000000)), ((mkRat (470937) 500000), 1), ((mkRat (138469) 250000), (mkRat (654273) 1000000)), ((mkRat (398397) 500000), (mkRat (868657) 1000000))]
theorem ppmp_node_rmmmppStage0Cut11_checked : fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0CutBox10 ppmp_node_rmmmppStage0CutData11 = some ppmp_node_rmmmppStage0CutBox11 := by
  decide +kernel

def ppmp_node_rmmmppStage0CutData12 : List Cut := (ppmp_node_rmmmppStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rmmmppStage0CutBox12 : Box := [((mkRat (338911) 500000), (mkRat (819079) 1000000)), ((mkRat (128627) 250000), (mkRat (82703) 100000)), ((mkRat (2249) 20000), (mkRat (36151) 200000)), ((mkRat (108413) 1000000), (mkRat (3251) 25000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (76589) 500000), (mkRat (492143) 1000000)), ((mkRat (467499) 1000000), (mkRat (817373) 1000000)), ((mkRat (979171) 1000000), 1), ((mkRat (534489) 1000000), (mkRat (605971) 1000000)), ((mkRat (156769) 200000), (mkRat (816481) 1000000)), ((mkRat (470937) 500000), 1), ((mkRat (138469) 250000), (mkRat (654273) 1000000)), ((mkRat (398397) 500000), (mkRat (868657) 1000000))]
theorem ppmp_node_rmmmppStage0Cut12_checked : fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0CutBox11 ppmp_node_rmmmppStage0CutData12 = some ppmp_node_rmmmppStage0CutBox12 := by
  decide +kernel

def ppmp_node_rmmmppStage0CutData13 : List Cut := (ppmp_node_rmmmppStage0.coordinate.updates.drop 60).take 5
def ppmp_node_rmmmppStage0CutBox13 : Box := [((mkRat (178791) 250000), (mkRat (819079) 1000000)), ((mkRat (128627) 250000), (mkRat (163261) 200000)), ((mkRat (2249) 20000), (mkRat (149841) 1000000)), ((mkRat (56771) 500000), (mkRat (3251) 25000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (76589) 500000), (mkRat (492143) 1000000)), ((mkRat (467499) 1000000), (mkRat (817373) 1000000)), ((mkRat (979171) 1000000), 1), ((mkRat (534489) 1000000), (mkRat (605971) 1000000)), ((mkRat (796111) 1000000), (mkRat (816481) 1000000)), ((mkRat (470937) 500000), 1), ((mkRat (138469) 250000), (mkRat (654273) 1000000)), ((mkRat (398397) 500000), (mkRat (868657) 1000000))]
theorem ppmp_node_rmmmppStage0Cut13_checked : fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0CutBox12 ppmp_node_rmmmppStage0CutData13 = some ppmp_node_rmmmppStage0CutBox13 := by
  decide +kernel

def ppmp_node_rmmmppStage0CutData14 : List Cut := (ppmp_node_rmmmppStage0.coordinate.updates.drop 65).take 5
def ppmp_node_rmmmppStage0CutBox14 : Box := [((mkRat (178791) 250000), (mkRat (162393) 200000)), ((mkRat (128627) 250000), (mkRat (163261) 200000)), ((mkRat (2249) 20000), (mkRat (149841) 1000000)), ((mkRat (56771) 500000), (mkRat (3251) 25000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (76589) 500000), (mkRat (492143) 1000000)), ((mkRat (467499) 1000000), (mkRat (817373) 1000000)), ((mkRat (123851) 125000), 1), ((mkRat (28429) 50000), (mkRat (600297) 1000000)), ((mkRat (796111) 1000000), (mkRat (811559) 1000000)), ((mkRat (470937) 500000), 1), ((mkRat (138469) 250000), (mkRat (654273) 1000000)), ((mkRat (398397) 500000), (mkRat (868657) 1000000))]
theorem ppmp_node_rmmmppStage0Cut14_checked : fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0CutBox13 ppmp_node_rmmmppStage0CutData14 = some ppmp_node_rmmmppStage0CutBox14 := by
  decide +kernel

def ppmp_node_rmmmppStage0CutData15 : List Cut := (ppmp_node_rmmmppStage0.coordinate.updates.drop 70).take 5
def ppmp_node_rmmmppStage0CutBox15 : Box := [((mkRat (178791) 250000), (mkRat (162393) 200000)), ((mkRat (128627) 250000), (mkRat (163261) 200000)), ((mkRat (2249) 20000), (mkRat (149841) 1000000)), ((mkRat (56771) 500000), (mkRat (3251) 25000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (213433) 1000000), (mkRat (492143) 1000000)), ((mkRat (467499) 1000000), (mkRat (814743) 1000000)), ((mkRat (123851) 125000), 1), ((mkRat (28429) 50000), (mkRat (600297) 1000000)), ((mkRat (796111) 1000000), (mkRat (811559) 1000000)), ((mkRat (243691) 250000), 1), ((mkRat (18751) 31250), (mkRat (654273) 1000000)), ((mkRat (398397) 500000), (mkRat (433383) 500000))]
theorem ppmp_node_rmmmppStage0Cut15_checked : fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0CutBox14 ppmp_node_rmmmppStage0CutData15 = some ppmp_node_rmmmppStage0CutBox15 := by
  decide +kernel

def ppmp_node_rmmmppStage0CutData16 : List Cut := (ppmp_node_rmmmppStage0.coordinate.updates.drop 75).take 5
def ppmp_node_rmmmppStage0CutBox16 : Box := [((mkRat (178791) 250000), (mkRat (162393) 200000)), ((mkRat (128627) 250000), (mkRat (163261) 200000)), ((mkRat (2249) 20000), (mkRat (149841) 1000000)), ((mkRat (56771) 500000), (mkRat (3251) 25000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (213433) 1000000), (mkRat (7548) 15625)), ((mkRat (255771) 500000), (mkRat (792647) 1000000)), ((mkRat (123851) 125000), 1), ((mkRat (28429) 50000), (mkRat (600297) 1000000)), ((mkRat (796111) 1000000), (mkRat (811559) 1000000)), ((mkRat (243691) 250000), 1), ((mkRat (18751) 31250), (mkRat (156559) 250000)), ((mkRat (840091) 1000000), (mkRat (433383) 500000))]
theorem ppmp_node_rmmmppStage0Cut16_checked : fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0CutBox15 ppmp_node_rmmmppStage0CutData16 = some ppmp_node_rmmmppStage0CutBox16 := by
  decide +kernel

def ppmp_node_rmmmppStage0CutData17 : List Cut := (ppmp_node_rmmmppStage0.coordinate.updates.drop 80).take 1
def ppmp_node_rmmmppStage0CutBox17 : Box := [((mkRat (178791) 250000), (mkRat (162393) 200000)), ((mkRat (128627) 250000), (mkRat (163261) 200000)), ((mkRat (2249) 20000), (mkRat (149841) 1000000)), ((mkRat (56771) 500000), (mkRat (3251) 25000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (213433) 1000000), (mkRat (7548) 15625)), ((mkRat (255771) 500000), (mkRat (156917) 200000)), ((mkRat (123851) 125000), 1), ((mkRat (28429) 50000), (mkRat (600297) 1000000)), ((mkRat (796111) 1000000), (mkRat (811559) 1000000)), ((mkRat (243691) 250000), 1), ((mkRat (18751) 31250), (mkRat (156559) 250000)), ((mkRat (840091) 1000000), (mkRat (433383) 500000))]
theorem ppmp_node_rmmmppStage0Cut17_checked : fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0CutBox16 ppmp_node_rmmmppStage0CutData17 = some ppmp_node_rmmmppStage0CutBox17 := by
  decide +kernel

theorem ppmp_node_rmmmppStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0.coordinate.updates = some ppmp_node_rmmmppStage0.coordinate.final := by
  let chunks := ppmp_node_rmmmppStage0CutData1 ++ (ppmp_node_rmmmppStage0CutData2 ++ (ppmp_node_rmmmppStage0CutData3 ++ (ppmp_node_rmmmppStage0CutData4 ++ (ppmp_node_rmmmppStage0CutData5 ++ (ppmp_node_rmmmppStage0CutData6 ++ (ppmp_node_rmmmppStage0CutData7 ++ (ppmp_node_rmmmppStage0CutData8 ++ (ppmp_node_rmmmppStage0CutData9 ++ (ppmp_node_rmmmppStage0CutData10 ++ (ppmp_node_rmmmppStage0CutData11 ++ (ppmp_node_rmmmppStage0CutData12 ++ (ppmp_node_rmmmppStage0CutData13 ++ (ppmp_node_rmmmppStage0CutData14 ++ (ppmp_node_rmmmppStage0CutData15 ++ (ppmp_node_rmmmppStage0CutData16 ++ (ppmp_node_rmmmppStage0CutData17))))))))))))))))
  have hUpdates : chunks = ppmp_node_rmmmppStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmmmppStage0CutBox17 = ppmp_node_rmmmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0Input updates = some ppmp_node_rmmmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmmmppStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmmmppStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmmmppStage0Cut3_checked (fastRefineBox_compose ppmp_node_rmmmppStage0Cut4_checked (fastRefineBox_compose ppmp_node_rmmmppStage0Cut5_checked (fastRefineBox_compose ppmp_node_rmmmppStage0Cut6_checked (fastRefineBox_compose ppmp_node_rmmmppStage0Cut7_checked (fastRefineBox_compose ppmp_node_rmmmppStage0Cut8_checked (fastRefineBox_compose ppmp_node_rmmmppStage0Cut9_checked (fastRefineBox_compose ppmp_node_rmmmppStage0Cut10_checked (fastRefineBox_compose ppmp_node_rmmmppStage0Cut11_checked (fastRefineBox_compose ppmp_node_rmmmppStage0Cut12_checked (fastRefineBox_compose ppmp_node_rmmmppStage0Cut13_checked (fastRefineBox_compose ppmp_node_rmmmppStage0Cut14_checked (fastRefineBox_compose ppmp_node_rmmmppStage0Cut15_checked (fastRefineBox_compose ppmp_node_rmmmppStage0Cut16_checked (ppmp_node_rmmmppStage0Cut17_checked))))))))))))))))))

theorem ppmp_node_rmmmppStage0Coordinate_checked :
    ppmp_node_rmmmppStage0.coordinate.check .ppmp ppmp_node_rmmmppStage0Input ppmp_node_rmmmppStage0Facts3 ppmp_node_rmmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmmmppStage0Factors_checked ppmp_node_rmmmppStage0Cuts_checked

theorem ppmp_node_rmmmppStage0_checked : ppmp_node_rmmmppStage0.check .ppmp ppmp_node_rmmmppStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmmmppStage0Signs_checked ppmp_node_rmmmppStage0Area_checked (ppmp_node_rmmmppStage0Records_eq ▸ ppmp_node_rmmmppStage0Coordinate_checked)

def ppmp_node_rmmmppEndInput : Box := [((mkRat (178791) 250000), (mkRat (162393) 200000)), ((mkRat (128627) 250000), (mkRat (163261) 200000)), ((mkRat (2249) 20000), (mkRat (149841) 1000000)), ((mkRat (56771) 500000), (mkRat (3251) 25000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (213433) 1000000), (mkRat (7548) 15625)), ((mkRat (255771) 500000), (mkRat (156917) 200000)), ((mkRat (123851) 125000), 1), ((mkRat (28429) 50000), (mkRat (600297) 1000000)), ((mkRat (796111) 1000000), (mkRat (811559) 1000000)), ((mkRat (243691) 250000), 1), ((mkRat (18751) 31250), (mkRat (156559) 250000)), ((mkRat (840091) 1000000), (mkRat (433383) 500000))]

def ppmp_node_rmmmppEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))

def ppmp_node_rmmmppEndSignData1 : List SignStep := (ppmp_node_rmmmppEnd.signs.drop 0).take 8
def ppmp_node_rmmmppEndFacts1 : List SFact := ppmp_node_rmmmppEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmppEndFacts0
theorem ppmp_node_rmmmppEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmmmppEndInput ppmp_node_rmmmppEndFacts0 ppmp_node_rmmmppEndSignData1 = some ppmp_node_rmmmppEndFacts1 := by
  decide +kernel

def ppmp_node_rmmmppEndSignData2 : List SignStep := (ppmp_node_rmmmppEnd.signs.drop 8).take 8
def ppmp_node_rmmmppEndFacts2 : List SFact := ppmp_node_rmmmppEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmppEndFacts1
theorem ppmp_node_rmmmppEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmmmppEndInput ppmp_node_rmmmppEndFacts1 ppmp_node_rmmmppEndSignData2 = some ppmp_node_rmmmppEndFacts2 := by
  decide +kernel

def ppmp_node_rmmmppEndSignData3 : List SignStep := (ppmp_node_rmmmppEnd.signs.drop 16).take 6
def ppmp_node_rmmmppEndFacts3 : List SFact := ppmp_node_rmmmppEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmppEndFacts2
theorem ppmp_node_rmmmppEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmmmppEndInput ppmp_node_rmmmppEndFacts2 ppmp_node_rmmmppEndSignData3 = some ppmp_node_rmmmppEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmmmppEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmmmppEndInput ppmp_node_rmmmppEndFacts0 ppmp_node_rmmmppEnd.signs = some ppmp_node_rmmmppEndFacts3 := by
  let chunks := ppmp_node_rmmmppEndSignData1 ++ (ppmp_node_rmmmppEndSignData2 ++ (ppmp_node_rmmmppEndSignData3))
  have hSteps : chunks = ppmp_node_rmmmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmppEndInput ppmp_node_rmmmppEndFacts0 steps = some ppmp_node_rmmmppEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmmmppEndSigns1_checked (replaySigns_compose ppmp_node_rmmmppEndSigns2_checked (ppmp_node_rmmmppEndSigns3_checked)))

theorem ppmp_node_rmmmppEnd_checked : ppmp_node_rmmmppEnd.check .ppmp ppmp_node_rmmmppEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  apply GeometricLeaf.check_of_parts ppmp_node_rmmmppEndSigns_checked
  decide +kernel

def ppmp_node_rmmmpp : Branch :=
  .refine ppmp_node_rmmmppStage0 (.geometry ppmp_node_rmmmppEnd)

theorem ppmp_node_rmmmpp_checked : ppmp_node_rmmmpp.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  change ppmp_node_rmmmppStage0.check .ppmp ppmp_node_rmmmppStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) && (ppmp_node_rmmmppEnd.check .ppmp ppmp_node_rmmmppEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))) = true
  rw [ppmp_node_rmmmppStage0_checked, ppmp_node_rmmmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
