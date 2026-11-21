module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppmmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rppmmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(4, 6, 7), [], 0, ((0, 4, 6), false)⟩ 0 2 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40867815951) 250000000000))),
    (.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (318872542563) 1000000000000))),
    (.floor (0, 1, 9) false, ((mkRat (150080382441) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (99587) 250000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (488358209683) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.floor (0, 4, 9) false, ((mkRat (16835285477) 100000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (10940837993) 50000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (197321611703) 250000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (208274374561) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (892231) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (547038425103) 1000000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (892231) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (104117748943) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (215317079407) 250000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (309533927021) 500000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (206314325039) 250000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (215371053337) 250000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (26360338397) 40000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (101789) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (167978097987) 200000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (456059201129) 1000000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (138389949973) 200000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (82358502983) 250000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (721139) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11500019431) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (257743011129) 500000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [25, 4, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (4201) 12500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [41, 13, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (22147) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [55, 41, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (141499) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [57, 29, 18], ⟨areaIndex (1, 4, 6), false, ((mkRat (108267) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [59, 31, 18], ⟨areaIndex (1, 6, 8), false, ((mkRat (135097) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [9, 3, 1, 14, 51], ⟨areaIndex (0, 1, 6), true, ((mkRat (127439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [8, 14, 9, 12, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (11081) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 8⟩), [27, 19, 33, 16, 58], ⟨areaIndex (2, 3, 8), true, ((mkRat (109649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [30, 18, 29, 19, 57], ⟨areaIndex (2, 6, 8), true, ((mkRat (146169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 8, 34, 5, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (45441) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [35, 10, 37, 8, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (87389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [36, 2, 23, 8, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (85451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [79, 12, 80, 6, 50], ⟨areaIndex (2, 4, 7), true, ((mkRat (37497) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [80, 71, 39, 8, 54], ⟨areaIndex (3, 4, 8), true, ((mkRat (335373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [80, 13, 40, 8, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (60409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [82, 22, 39, 17, 66], ⟨areaIndex (1, 4, 7), true, ((mkRat (3303) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [37, 3, 24, 10, 56], ⟨areaIndex (1, 3, 7), true, ((mkRat (124811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 12, 39, 10, 67], ⟨areaIndex (0, 7, 8), true, ((mkRat (74557) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [38, 12, 40, 10, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (37083) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [83, 15, 41, 11, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (101871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 7⟩), [77, 24, 37, 19, 62], ⟨areaIndex (2, 7, 8), true, ((mkRat (113269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 6, 9⟩), [78, 25, 19, 42, 74], ⟨areaIndex (2, 8, 9), true, ((mkRat (115673) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [39, 9, 37, 76, 83, 14, 67], ⟨areaIndex (0, 6, 8), true, ((mkRat (180217) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [17, 14, 29, 3, 18, 12, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (52531) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [18, 88, 32, 3, 20, 14, 48], ⟨areaIndex (1, 6, 9), true, ((mkRat (133163) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 7 8), [10, 19, 37, 0, 87, 16, 52], ⟨areaIndex (1, 2, 7), true, ((mkRat (307623) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [80, 75, 12, 21, 10, 93, 50], ⟨areaIndex (1, 6, 7), true, ((mkRat (141661) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [80, 7, 12, 26, 10, 29, 50], ⟨areaIndex (2, 6, 7), true, ((mkRat (102573) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 1 4 7 9), [85, 91, 40, 19, 23, 90, 66], ⟨areaIndex (1, 7, 9), true, ((mkRat (1253) 10000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [70, 84, 25, 8, 15, 81, 68], ⟨areaIndex (0, 1, 9), true, ((mkRat (1119) 5000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [17, 89, 22, 28, 19, 84, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (167677) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 7 8), [95, 41, 90, 23, 19, 40, 64], ⟨areaIndex (2, 4, 9), true, ((mkRat (37461) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [16, 43, 77, 98, 19, 38, 62], ⟨areaIndex (2, 7, 9), true, ((mkRat (124097) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [17, 43, 22, 102, 19, 40, 66], ⟨areaIndex (1, 7, 9), true, ((mkRat (35371) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 43, 80, 15, 10, 41, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (33489) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [25, 99, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (2049) 5000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [97, 7, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (288573) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [84, 8, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (29373) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [41, 107, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (52623) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [29, 18, 93], ⟨areaIndex (1, 2, 4), true, ((mkRat (99031) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [97, 18, 96], ⟨areaIndex (1, 2, 7), true, ((mkRat (168617) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [32, 18, 94], ⟨areaIndex (1, 2, 9), true, ((mkRat (319163) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [104, 100, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (394633) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [103, 25, 43], ⟨areaIndex (1, 7, 8), true, ((mkRat (81871) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [101, 91, 41], ⟨areaIndex (2, 4, 8), true, ((mkRat (358517) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [84, 104, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (173887) 500000))⟩⟩,
    ⟨.relation (.anchorQuad true), [109], ⟨areaIndex (2, 3, 4), false, ((mkRat (150969) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 7, false⟩, [45, 25, 15, 99, 106, 110, 90], ⟨areaIndex (2, 7, 9), true, ((mkRat (80157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [48, 97, 14, 7, 105, 19, 113], ⟨areaIndex (1, 6, 8), true, ((mkRat (101307) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 9, true⟩, [48, 97, 14, 7, 99, 111, 103], ⟨areaIndex (1, 6, 9), true, ((mkRat (1497) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [49, 78, 92, 7, 10, 27, 37], ⟨areaIndex (3, 6, 7), true, ((mkRat (123471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [51, 120, 14, 9, 46, 65], ⟨areaIndex (2, 3, 6), false, ((mkRat (243753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [51, 120, 14, 9, 15, 104, 43], ⟨areaIndex (6, 8, 9), true, ((mkRat (100157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 4, false⟩, [57, 29, 93, 18, 2, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (152547) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 8, false⟩, [57, 29, 93, 18, 59, 22], ⟨areaIndex (1, 6, 8), false, ((mkRat (588679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [57, 29, 93, 18, 19, 114], ⟨areaIndex (2, 6, 8), true, ((mkRat (31623) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 8, false⟩, [57, 29, 93, 18, 63, 66], ⟨areaIndex (4, 6, 8), false, ((mkRat (71623) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 2, 3, false⟩, [124, 122, 25, 119, 16, 26, 77], ⟨areaIndex (2, 3, 9), true, ((mkRat (64969) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 2, 8, false⟩, [124, 122, 25, 119, 19, 125], ⟨areaIndex (2, 8, 9), true, ((mkRat (28611) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 43, 41, 40, 109, 110, 19], ⟨areaIndex (1, 2, 9), true, ((mkRat (412223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [69, 43, 41, 40, 81, 86, 112], ⟨areaIndex (1, 3, 9), true, ((mkRat (36361) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (60785937631) 62500000000))⟩, ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (11500019431) 25000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1156) 625)⟩, [8, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (674603) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [120, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (309471) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [104, 130, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (408761) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [101, 128, 41], ⟨areaIndex (2, 4, 8), true, ((mkRat (385899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [8, 14, 9, 131, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (283403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [134, 18, 29, 19, 57], ⟨areaIndex (2, 6, 8), true, ((mkRat (40557) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [37, 1, 133, 132, 52], ⟨areaIndex (1, 3, 7), true, ((mkRat (86727) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [116, 51, 80, 5, 8], ⟨areaIndex (2, 3, 7), false, ((mkRat (322151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [115, 132, 37, 8, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (206153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [27, 133, 37, 16, 61], ⟨areaIndex (2, 3, 8), true, ((mkRat (5027) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [109, 8, 116, 44, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (272389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [139, 108, 39, 8, 54], ⟨areaIndex (3, 4, 8), true, ((mkRat (11279) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [139, 107, 40, 8, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (140373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 131, 39, 132, 67], ⟨areaIndex (0, 7, 8), true, ((mkRat (324087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 7⟩), [140, 113, 37, 19, 62], ⟨areaIndex (2, 7, 8), true, ((mkRat (15731) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 6, 9⟩), [136, 25, 19, 122, 124], ⟨areaIndex (2, 8, 9), true, ((mkRat (28741) 200000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [39, 9, 37, 135, 142, 14, 67], ⟨areaIndex (0, 6, 8), true, ((mkRat (186673) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [109, 14, 29, 3, 18, 131, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (2953) 12500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [132, 118, 37, 75, 144, 21, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (176333) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 29, 8, 18, 44, 121, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (110633) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [139, 150, 131, 26, 132, 29, 50], ⟨areaIndex (2, 6, 7), true, ((mkRat (115483) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [105, 143, 25, 8, 15, 141, 68], ⟨areaIndex (0, 1, 9), true, ((mkRat (132301) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [109, 104, 22, 127, 19, 143, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (225429) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [16, 41, 140, 23, 19, 143, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (160799) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [109, 43, 22, 117, 19, 40, 66], ⟨areaIndex (1, 7, 9), true, ((mkRat (161259) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 43, 139, 15, 132, 41, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (13987) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [25, 152, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (225301) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [151, 150, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (79779) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [143, 8, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (254539) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [29, 18, 148], ⟨areaIndex (1, 2, 4), true, ((mkRat (2639) 6250))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [151, 18, 149], ⟨areaIndex (1, 2, 7), true, ((mkRat (24051) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [156, 153, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (458299) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [155, 25, 43], ⟨areaIndex (1, 7, 8), true, ((mkRat (347259) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [154, 146, 41], ⟨areaIndex (2, 4, 8), true, ((mkRat (6211) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [143, 156, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (373243) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [160], ⟨areaIndex (2, 3, 4), false, ((mkRat (3611) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 7, false⟩, [45, 25, 15, 152, 158, 161, 145], ⟨areaIndex (2, 7, 9), true, ((mkRat (89567) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [48, 151, 14, 150, 157, 19, 163], ⟨areaIndex (1, 6, 8), true, ((mkRat (428023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 9, true⟩, [48, 151, 14, 150, 152, 129, 155], ⟨areaIndex (1, 6, 9), true, ((mkRat (11287) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 8, 9, false⟩, [48, 151, 14, 150, 15, 146, 43], ⟨areaIndex (6, 8, 9), true, ((mkRat (5081) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [49, 136, 147, 150, 132, 27, 37], ⟨areaIndex (3, 6, 7), true, ((mkRat (132359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [51, 171, 14, 9, 46, 138], ⟨areaIndex (2, 3, 6), false, ((mkRat (237531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [57, 29, 148, 18, 19, 164], ⟨areaIndex (2, 6, 8), true, ((mkRat (40993) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 0, 1, true⟩, [59, 173, 168, 18, 0, 157], ⟨areaIndex (0, 1, 6), true, ((mkRat (129863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 2, 8, false⟩, [124, 170, 25, 169, 19, 173], ⟨areaIndex (2, 8, 9), true, ((mkRat (29141) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 43, 41, 40, 160, 161, 19], ⟨areaIndex (1, 2, 9), true, ((mkRat (111837) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [69, 43, 41, 40, 141, 137, 162], ⟨areaIndex (1, 3, 9), true, ((mkRat (60673) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [171, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (318359) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [156, 177, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (237781) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [154, 175, 41], ⟨areaIndex (2, 4, 8), true, ((mkRat (24969) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 8, 9⟩), [160, 25, 176, 22, 59], ⟨areaIndex (1, 4, 9), true, ((mkRat (46937) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [180, 18, 29, 19, 57], ⟨areaIndex (2, 6, 8), true, ((mkRat (10267) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [37, 1, 179, 178, 52], ⟨areaIndex (1, 3, 7), true, ((mkRat (199683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [166, 51, 139, 5, 8], ⟨areaIndex (2, 3, 7), false, ((mkRat (76099) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [165, 178, 37, 8, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (4359) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [27, 179, 37, 16, 61], ⟨areaIndex (2, 3, 8), true, ((mkRat (137881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [160, 8, 166, 44, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (76629) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [185, 159, 40, 8, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (29521) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 131, 39, 178, 67], ⟨areaIndex (0, 7, 8), true, ((mkRat (164739) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 7⟩), [186, 163, 37, 19, 62], ⟨areaIndex (2, 7, 8), true, ((mkRat (133853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 6, 9⟩), [182, 25, 19, 170, 124], ⟨areaIndex (2, 8, 9), true, ((mkRat (18219) 125000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [39, 9, 37, 135, 165, 14, 67], ⟨areaIndex (0, 6, 8), true, ((mkRat (94581) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [160, 14, 29, 3, 18, 131, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (6017) 25000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [178, 168, 37, 174, 189, 21, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (188537) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 155, 185, 152, 178, 181, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (12353) 50000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 29, 8, 18, 44, 172, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (112699) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [185, 196, 131, 26, 178, 29, 50], ⟨areaIndex (2, 6, 7), true, ((mkRat (118091) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [157, 188, 25, 8, 15, 187, 68], ⟨areaIndex (0, 1, 9), true, ((mkRat (11337) 40000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [16, 41, 186, 181, 19, 188, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (168269) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [160, 43, 22, 167, 19, 40, 66], ⟨areaIndex (1, 7, 9), true, ((mkRat (83527) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 43, 185, 15, 178, 41, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (141847) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [187, 50, 44], ⟨areaIndex (0, 1, 3), false, ((mkRat (225571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [25, 198, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (18777) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [197, 196, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (32379) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [188, 8, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (261771) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [29, 18, 193], ⟨areaIndex (1, 2, 4), true, ((mkRat (10667) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [197, 18, 194], ⟨areaIndex (1, 2, 7), true, ((mkRat (99907) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [201, 195, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (481907) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [200, 25, 43], ⟨areaIndex (1, 7, 8), true, ((mkRat (176527) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [199, 191, 41], ⟨areaIndex (2, 4, 8), true, ((mkRat (407021) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [188, 201, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (95613) 250000))⟩⟩,
    ⟨.relation (.anchorQuad true), [206], ⟨areaIndex (2, 3, 4), false, ((mkRat (14333) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 7, false⟩, [45, 25, 15, 198, 204, 207, 190], ⟨areaIndex (2, 7, 9), true, ((mkRat (46887) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [48, 197, 14, 196, 203, 19, 209], ⟨areaIndex (1, 6, 8), true, ((mkRat (218069) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 9, true⟩, [48, 197, 14, 196, 198, 176, 200], ⟨areaIndex (1, 6, 9), true, ((mkRat (239827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 8, 9, false⟩, [48, 197, 14, 196, 15, 191, 43], ⟨areaIndex (6, 8, 9), true, ((mkRat (6373) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [49, 182, 192, 196, 178, 27, 37], ⟨areaIndex (3, 6, 7), true, ((mkRat (134491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [51, 217, 14, 9, 46, 184], ⟨areaIndex (2, 3, 6), false, ((mkRat (22691) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 9, true⟩, [51, 217, 14, 9, 205, 188, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (72597) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [57, 29, 193, 18, 19, 210], ⟨areaIndex (2, 6, 8), true, ((mkRat (165401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 7, 8, false⟩, [57, 29, 193, 18, 209, 190, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (188587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [59, 191, 25, 176, 202, 5, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (207211) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 2, 8, false⟩, [124, 216, 25, 215, 19, 220], ⟨areaIndex (2, 8, 9), true, ((mkRat (146341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 43, 41, 40, 206, 207, 19], ⟨areaIndex (1, 2, 9), true, ((mkRat (28601) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [69, 43, 41, 40, 187, 183, 208], ⟨areaIndex (1, 3, 9), true, ((mkRat (269873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [69, 43, 41, 40, 193, 194, 214], ⟨areaIndex (1, 6, 9), true, ((mkRat (121307) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [217, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (320491) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [223, 224, 25], ⟨areaIndex (1, 2, 8), true, ((mkRat (696957) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [201, 225, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (6309) 12500))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [25, 226, 216], ⟨areaIndex (1, 6, 8), true, ((mkRat (218791) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 219, 216], ⟨areaIndex (4, 6, 8), true, ((mkRat (170081) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [37, 1, 229, 227, 52], ⟨areaIndex (1, 3, 7), true, ((mkRat (105297) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [212, 51, 185, 5, 8], ⟨areaIndex (2, 3, 7), false, ((mkRat (150371) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [211, 227, 37, 8, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (110949) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [206, 8, 212, 44, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (156159) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [234, 205, 40, 8, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (150289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 8⟩), [29, 230, 231, 18, 73], ⟨areaIndex (2, 6, 8), true, ((mkRat (83509) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 3, 8⟩), [27, 209, 37, 207, 61], ⟨areaIndex (2, 7, 8), true, ((mkRat (68769) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 6, 9⟩), [237, 25, 228, 216, 124], ⟨areaIndex (2, 8, 9), true, ((mkRat (147109) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [39, 9, 37, 135, 211, 14, 67], ⟨areaIndex (0, 6, 8), true, ((mkRat (11939) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [206, 14, 29, 3, 18, 131, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (48287) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 29, 8, 18, 44, 218, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (58113) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [234, 242, 131, 26, 227, 29, 50], ⟨areaIndex (2, 6, 7), true, ((mkRat (119531) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [203, 236, 25, 8, 15, 235, 68], ⟨areaIndex (0, 1, 9), true, ((mkRat (290511) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 221, 229, 14, 203, 217, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (19747) 100000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [206, 43, 22, 213, 228, 40, 66], ⟨areaIndex (1, 7, 9), true, ((mkRat (169093) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 43, 234, 15, 227, 41, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (142429) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [235, 50, 44], ⟨areaIndex (0, 1, 3), false, ((mkRat (448241) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [25, 244, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (476511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [243, 242, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (328757) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [236, 8, 222], ⟨areaIndex (0, 4, 9), true, ((mkRat (268553) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [29, 18, 241], ⟨areaIndex (1, 2, 4), true, ((mkRat (85487) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [243, 18, 245], ⟨areaIndex (1, 2, 7), true, ((mkRat (410001) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [239, 224, 25], ⟨areaIndex (1, 2, 8), true, ((mkRat (27909) 40000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [247, 225, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (252651) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [246, 25, 43], ⟨areaIndex (1, 7, 8), true, ((mkRat (355093) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [236, 247, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (192859) 500000))⟩⟩,
    ⟨.relation (.anchorQuad true), [252], ⟨areaIndex (2, 3, 4), false, ((mkRat (114513) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 7, false⟩, [45, 25, 15, 244, 250, 253, 238], ⟨areaIndex (2, 7, 9), true, ((mkRat (48043) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [48, 243, 14, 242, 249, 254, 256], ⟨areaIndex (1, 6, 8), true, ((mkRat (439873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 9, true⟩, [48, 243, 14, 242, 244, 224, 246], ⟨areaIndex (1, 6, 9), true, ((mkRat (122337) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 8, 9, false⟩, [48, 243, 14, 242, 15, 239, 43], ⟨areaIndex (6, 8, 9), true, ((mkRat (51099) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [49, 237, 240, 242, 227, 27, 37], ⟨areaIndex (3, 6, 7), true, ((mkRat (4237) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [51, 263, 14, 9, 46, 233], ⟨areaIndex (2, 3, 6), false, ((mkRat (56157) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 9, true⟩, [51, 263, 14, 9, 251, 236, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (73869) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 7, 8, false⟩, [57, 29, 241, 18, 256, 238, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (191471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [59, 239, 25, 224, 248, 5, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (41389) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 1, 3, true⟩, [124, 262, 25, 261, 21, 62], ⟨areaIndex (1, 3, 9), false, ((mkRat (273351) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 2, 8, false⟩, [124, 262, 25, 261, 254, 237], ⟨areaIndex (2, 8, 9), true, ((mkRat (73757) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 43, 41, 40, 252, 253, 254], ⟨areaIndex (1, 2, 9), true, ((mkRat (93011) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [69, 43, 41, 40, 235, 232, 255], ⟨areaIndex (1, 3, 9), true, ((mkRat (56423) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [69, 43, 41, 40, 241, 245, 260], ⟨areaIndex (1, 6, 9), true, ((mkRat (124567) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [263, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (20099) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [269, 270, 25], ⟨areaIndex (1, 2, 8), true, ((mkRat (705569) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [247, 271, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (64693) 125000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [25, 272, 262], ⟨areaIndex (1, 6, 8), true, ((mkRat (111083) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 265, 262], ⟨areaIndex (4, 6, 8), true, ((mkRat (42867) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [37, 1, 275, 273, 52], ⟨areaIndex (1, 3, 7), true, ((mkRat (1347) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [258, 51, 234, 5, 8], ⟨areaIndex (2, 3, 7), false, ((mkRat (29993) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [257, 273, 37, 8, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (55861) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [27, 275, 37, 16, 61], ⟨areaIndex (2, 3, 8), true, ((mkRat (145553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [252, 8, 258, 44, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (39163) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [280, 251, 40, 8, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (152263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 8⟩), [29, 276, 277, 18, 73], ⟨areaIndex (2, 6, 8), true, ((mkRat (169063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 6, 9⟩), [284, 25, 274, 262, 124], ⟨areaIndex (2, 8, 9), true, ((mkRat (149199) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [39, 9, 37, 135, 257, 14, 67], ⟨areaIndex (0, 6, 8), true, ((mkRat (38337) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [252, 14, 29, 3, 18, 131, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (241563) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 7 8), [27, 25, 37, 270, 281, 246, 268], ⟨areaIndex (2, 7, 8), true, ((mkRat (2799) 20000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 29, 8, 18, 44, 264, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (116983) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [280, 289, 131, 26, 273, 29, 50], ⟨areaIndex (2, 6, 7), true, ((mkRat (59993) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [249, 283, 25, 8, 15, 282, 68], ⟨areaIndex (0, 1, 9), true, ((mkRat (293757) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 266, 275, 14, 249, 263, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (8061) 40000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [252, 43, 22, 259, 274, 40, 66], ⟨areaIndex (1, 7, 9), true, ((mkRat (85449) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 43, 280, 15, 273, 41, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (142681) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [282, 50, 44], ⟨areaIndex (0, 1, 3), false, ((mkRat (111937) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [25, 291, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (479757) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [290, 289, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (329969) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [283, 8, 267], ⟨areaIndex (0, 4, 9), true, ((mkRat (271591) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [29, 18, 287], ⟨areaIndex (1, 2, 4), true, ((mkRat (427563) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [290, 18, 292], ⟨areaIndex (1, 2, 7), true, ((mkRat (414511) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [285, 270, 25], ⟨areaIndex (1, 2, 8), true, ((mkRat (353627) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [294, 271, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (129449) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [293, 25, 43], ⟨areaIndex (1, 7, 8), true, ((mkRat (178449) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [283, 294, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (48493) 125000))⟩⟩,
    ⟨.relation (.anchorQuad true), [299], ⟨areaIndex (2, 3, 4), false, ((mkRat (572437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 7, false⟩, [45, 25, 15, 291, 297, 300, 288], ⟨areaIndex (2, 7, 9), true, ((mkRat (19469) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 8, 9, false⟩, [48, 290, 14, 289, 15, 285, 43], ⟨areaIndex (6, 8, 9), true, ((mkRat (51277) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [49, 284, 286, 289, 273, 27, 37], ⟨areaIndex (3, 6, 7), true, ((mkRat (17039) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [51, 308, 14, 9, 46, 279], ⟨areaIndex (2, 3, 6), false, ((mkRat (224039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 9, true⟩, [51, 308, 14, 9, 298, 283, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (149101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 7, 8, false⟩, [57, 29, 287, 18, 303, 288, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (19343) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [59, 285, 25, 270, 295, 5, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (827481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 1, 3, true⟩, [124, 307, 25, 272, 21, 62], ⟨areaIndex (1, 3, 9), false, ((mkRat (109239) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 2, 8, false⟩, [124, 307, 25, 272, 301, 284], ⟨areaIndex (2, 8, 9), true, ((mkRat (149919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 43, 41, 40, 299, 300, 301], ⟨areaIndex (1, 2, 9), true, ((mkRat (5871) 12500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [69, 43, 41, 40, 282, 278, 302], ⟨areaIndex (1, 3, 9), true, ((mkRat (57539) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [69, 43, 41, 40, 287, 292, 276], ⟨areaIndex (1, 6, 9), true, ((mkRat (252553) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [308, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (40289) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [314, 315, 25], ⟨areaIndex (1, 2, 8), true, ((mkRat (712599) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [294, 316, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (32711) 62500))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [25, 317, 307], ⟨areaIndex (1, 6, 8), true, ((mkRat (448107) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 310, 307], ⟨areaIndex (4, 6, 8), true, ((mkRat (68931) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 8, 9⟩), [299, 25, 315, 22, 59], ⟨areaIndex (1, 4, 9), true, ((mkRat (4843) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [37, 1, 320, 318, 52], ⟨areaIndex (1, 3, 7), true, ((mkRat (27237) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [305, 51, 280, 5, 8], ⟨areaIndex (2, 3, 7), false, ((mkRat (299707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [304, 318, 37, 8, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (14031) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [27, 320, 37, 16, 61], ⟨areaIndex (2, 3, 8), true, ((mkRat (73309) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [299, 8, 305, 44, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (4898) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [326, 298, 40, 8, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (30651) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 8⟩), [29, 321, 322, 18, 73], ⟨areaIndex (2, 6, 8), true, ((mkRat (170243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 6, 9⟩), [330, 25, 319, 307, 124], ⟨areaIndex (2, 8, 9), true, ((mkRat (151037) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [39, 9, 37, 135, 304, 14, 67], ⟨areaIndex (0, 6, 8), true, ((mkRat (38427) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [299, 14, 29, 3, 18, 131, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (48317) 200000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 7 8), [27, 25, 37, 315, 327, 293, 313], ⟨areaIndex (2, 7, 8), true, ((mkRat (141681) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 29, 8, 18, 44, 309, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (117179) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [326, 335, 131, 26, 318, 29, 50], ⟨areaIndex (2, 6, 7), true, ((mkRat (120223) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [296, 329, 25, 8, 15, 328, 68], ⟨areaIndex (0, 1, 9), true, ((mkRat (295283) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [16, 41, 327, 323, 319, 329, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (17783) 100000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 311, 320, 14, 296, 308, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (8151) 40000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [299, 43, 22, 306, 319, 40, 66], ⟨areaIndex (1, 7, 9), true, ((mkRat (86073) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 43, 326, 15, 318, 41, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (142851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [328, 50, 44], ⟨areaIndex (0, 1, 3), false, ((mkRat (27979) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [25, 337, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (481283) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [336, 335, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (165201) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [329, 8, 312], ⟨areaIndex (0, 4, 9), true, ((mkRat (136441) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [29, 18, 333], ⟨areaIndex (1, 2, 4), true, ((mkRat (85517) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [336, 18, 339], ⟨areaIndex (1, 2, 7), true, ((mkRat (208499) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [331, 315, 25], ⟨areaIndex (1, 2, 8), true, ((mkRat (713717) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [341, 316, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (261773) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [340, 25, 43], ⟨areaIndex (1, 7, 8), true, ((mkRat (179073) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [338, 331, 41], ⟨areaIndex (2, 4, 8), true, ((mkRat (421867) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [329, 341, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (194553) 500000))⟩⟩,
    ⟨.relation (.anchorQuad true), [346], ⟨areaIndex (2, 3, 4), false, ((mkRat (114483) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 7, false⟩, [45, 25, 15, 337, 344, 347, 334], ⟨areaIndex (2, 7, 9), true, ((mkRat (196357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 8, 9, false⟩, [48, 336, 14, 335, 15, 331, 43], ⟨areaIndex (6, 8, 9), true, ((mkRat (51433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [49, 330, 332, 335, 318, 27, 37], ⟨areaIndex (3, 6, 7), true, ((mkRat (68377) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [51, 356, 14, 9, 46, 325], ⟨areaIndex (2, 3, 6), false, ((mkRat (55959) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [57, 29, 333, 18, 348, 351], ⟨areaIndex (2, 6, 8), true, ((mkRat (85297) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 7, 8, false⟩, [57, 29, 333, 18, 350, 334, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (48707) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [59, 331, 25, 315, 342, 5, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (103417) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 1, 3, true⟩, [124, 355, 25, 317, 21, 62], ⟨areaIndex (1, 3, 9), false, ((mkRat (545749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 2, 8, false⟩, [124, 355, 25, 317, 348, 358], ⟨areaIndex (2, 8, 9), true, ((mkRat (30333) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 7, 8, false⟩, [124, 355, 25, 317, 350, 359], ⟨areaIndex (7, 8, 9), true, ((mkRat (93361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 363, 41, 40, 346, 347, 348], ⟨areaIndex (1, 2, 9), true, ((mkRat (472447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [69, 363, 41, 40, 328, 324, 349], ⟨areaIndex (1, 3, 9), true, ((mkRat (290349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [69, 363, 41, 40, 333, 339, 321], ⟨areaIndex (1, 6, 9), true, ((mkRat (254703) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [356, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (161377) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [362, 364, 25], ⟨areaIndex (1, 2, 8), true, ((mkRat (89639) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [341, 365, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (2631) 5000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [25, 366, 355], ⟨areaIndex (1, 6, 8), true, ((mkRat (450569) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [340, 25, 363], ⟨areaIndex (1, 7, 8), true, ((mkRat (358507) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [338, 362, 41], ⟨areaIndex (2, 4, 8), true, ((mkRat (84499) 200000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [40, 41, 363], ⟨areaIndex (4, 7, 8), true, ((mkRat (279361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 8, 9⟩), [346, 25, 364, 22, 59], ⟨areaIndex (1, 4, 9), true, ((mkRat (97161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [372, 18, 29, 368, 57], ⟨areaIndex (2, 6, 8), true, ((mkRat (85599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [37, 1, 369, 367, 52], ⟨areaIndex (1, 3, 7), true, ((mkRat (2191) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [353, 51, 326, 5, 8], ⟨areaIndex (2, 3, 7), false, ((mkRat (299591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [352, 367, 37, 8, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (14067) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [27, 369, 37, 16, 61], ⟨areaIndex (2, 3, 8), true, ((mkRat (73567) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [346, 8, 353, 44, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (627) 2000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [378, 345, 40, 8, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (76857) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 6, 9⟩), [375, 25, 368, 355, 124], ⟨areaIndex (2, 8, 9), true, ((mkRat (76177) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 6, 7, 9⟩), [371, 355, 25, 359, 124], ⟨areaIndex (7, 8, 9), true, ((mkRat (5839) 62500))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [373, 9, 37, 135, 352, 14, 67], ⟨areaIndex (0, 6, 8), true, ((mkRat (96221) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [346, 14, 29, 3, 18, 131, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (241589) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 7 8), [27, 25, 37, 364, 379, 340, 361], ⟨areaIndex (2, 7, 8), true, ((mkRat (142767) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 29, 8, 18, 44, 357, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (58623) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [378, 387, 131, 26, 367, 29, 50], ⟨areaIndex (2, 6, 7), true, ((mkRat (30087) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [343, 381, 25, 8, 15, 380, 68], ⟨areaIndex (0, 1, 9), true, ((mkRat (295991) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [16, 41, 379, 374, 368, 381, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (179157) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 359, 369, 14, 343, 356, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (205099) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [346, 383, 22, 354, 368, 40, 66], ⟨areaIndex (1, 7, 9), true, ((mkRat (173197) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 383, 378, 15, 367, 41, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (71681) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [380, 50, 44], ⟨areaIndex (0, 1, 3), false, ((mkRat (8953) 10000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [25, 389, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (481991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [388, 387, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (165297) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [381, 8, 360], ⟨areaIndex (0, 4, 9), true, ((mkRat (136743) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [29, 18, 385], ⟨areaIndex (1, 2, 4), true, ((mkRat (427589) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [388, 18, 391], ⟨areaIndex (1, 2, 7), true, ((mkRat (418447) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [382, 364, 25], ⟨areaIndex (1, 2, 8), true, ((mkRat (717801) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [393, 365, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (526711) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [392, 25, 383], ⟨areaIndex (1, 7, 8), true, ((mkRat (359621) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [390, 382, 41], ⟨areaIndex (2, 4, 8), true, ((mkRat (424511) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [381, 393, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (97519) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [40, 41, 383], ⟨areaIndex (4, 7, 8), true, ((mkRat (4366) 15625))⟩⟩,
    ⟨.relation (.anchorQuad true), [398], ⟨areaIndex (2, 3, 4), false, ((mkRat (572411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 7, false⟩, [45, 25, 15, 389, 396, 399, 386], ⟨areaIndex (2, 7, 9), true, ((mkRat (197381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 8, 9, false⟩, [48, 388, 14, 387, 15, 382, 383], ⟨areaIndex (6, 8, 9), true, ((mkRat (103181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [49, 375, 384, 387, 367, 27, 37], ⟨areaIndex (3, 6, 7), true, ((mkRat (34271) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [51, 409, 14, 9, 46, 377], ⟨areaIndex (2, 3, 6), false, ((mkRat (111857) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [57, 29, 385, 18, 400, 403], ⟨areaIndex (2, 6, 8), true, ((mkRat (42901) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 7, 8, false⟩, [57, 29, 385, 18, 402, 386, 405], ⟨areaIndex (6, 7, 8), true, ((mkRat (195873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [59, 382, 25, 364, 394, 5, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (827249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 1, 3, true⟩, [124, 408, 25, 366, 21, 62], ⟨areaIndex (1, 3, 9), false, ((mkRat (5453) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 2, 8, false⟩, [124, 408, 25, 366, 400, 411], ⟨areaIndex (2, 8, 9), true, ((mkRat (152923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 7, 8, false⟩, [124, 408, 25, 366, 402, 412], ⟨areaIndex (7, 8, 9), true, ((mkRat (11747) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 416, 41, 40, 398, 399, 400], ⟨areaIndex (1, 2, 9), true, ((mkRat (11853) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [69, 416, 41, 40, 380, 376, 401], ⟨areaIndex (1, 3, 9), true, ((mkRat (145903) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [69, 416, 41, 40, 385, 391, 370], ⟨areaIndex (1, 6, 9), true, ((mkRat (256037) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [409, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (80771) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [415, 417, 25], ⟨areaIndex (1, 2, 8), true, ((mkRat (720043) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [393, 418, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (66021) 125000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [25, 419, 408], ⟨areaIndex (1, 6, 8), true, ((mkRat (226109) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [392, 25, 416], ⟨areaIndex (1, 7, 8), true, ((mkRat (360173) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [390, 415, 41], ⟨areaIndex (2, 4, 8), true, ((mkRat (10627) 25000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [40, 41, 416], ⟨areaIndex (4, 7, 8), true, ((mkRat (34997) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 8, 9⟩), [398, 25, 417, 22, 59], ⟨areaIndex (1, 4, 9), true, ((mkRat (48671) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [425, 18, 29, 421, 57], ⟨areaIndex (2, 6, 8), true, ((mkRat (172027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [37, 1, 422, 420, 52], ⟨areaIndex (1, 3, 7), true, ((mkRat (219953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [406, 51, 378, 5, 8], ⟨areaIndex (2, 3, 7), false, ((mkRat (74883) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [404, 420, 37, 8, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (225537) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [27, 422, 37, 16, 61], ⟨areaIndex (2, 3, 8), true, ((mkRat (73747) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [398, 8, 406, 44, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (156753) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [431, 397, 40, 8, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (30797) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 6, 9⟩), [428, 25, 421, 408, 124], ⟨areaIndex (2, 8, 9), true, ((mkRat (76691) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 6, 7, 9⟩), [424, 408, 25, 412, 124], ⟨areaIndex (7, 8, 9), true, ((mkRat (94073) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [426, 9, 37, 135, 404, 14, 67], ⟨areaIndex (0, 6, 8), true, ((mkRat (192763) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 7 8), [27, 25, 37, 417, 432, 392, 414], ⟨areaIndex (2, 7, 8), true, ((mkRat (8973) 62500))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 29, 8, 18, 44, 410, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (117287) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [431, 439, 131, 26, 420, 29, 50], ⟨areaIndex (2, 6, 7), true, ((mkRat (30111) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [395, 434, 25, 8, 15, 433, 68], ⟨areaIndex (0, 1, 9), true, ((mkRat (296363) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [16, 41, 432, 427, 421, 434, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (179999) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 412, 422, 14, 395, 409, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (206013) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [398, 436, 22, 407, 421, 40, 66], ⟨areaIndex (1, 7, 9), true, ((mkRat (43523) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 436, 431, 15, 420, 41, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (14407) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [433, 50, 44], ⟨areaIndex (0, 1, 3), false, ((mkRat (447647) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [25, 441, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (482363) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [440, 439, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (330731) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [434, 8, 413], ⟨areaIndex (0, 4, 9), true, ((mkRat (68461) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [440, 18, 443], ⟨areaIndex (1, 2, 7), true, ((mkRat (419457) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [435, 417, 25], ⟨areaIndex (1, 2, 8), true, ((mkRat (360251) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [445, 418, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (132219) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [444, 25, 436], ⟨areaIndex (1, 7, 8), true, ((mkRat (72233) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [442, 435, 41], ⟨areaIndex (2, 4, 8), true, ((mkRat (426381) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [434, 445, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (78211) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [40, 41, 436], ⟨areaIndex (4, 7, 8), true, ((mkRat (280073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 7, false⟩, [45, 25, 15, 441, 448, 450, 438], ⟨areaIndex (2, 7, 9), true, ((mkRat (12383) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 8, 9, false⟩, [48, 440, 14, 439, 15, 435, 436], ⟨areaIndex (6, 8, 9), true, ((mkRat (20699) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [49, 428, 437, 439, 420, 27, 37], ⟨areaIndex (3, 6, 7), true, ((mkRat (137361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [51, 459, 14, 9, 46, 430], ⟨areaIndex (2, 3, 6), false, ((mkRat (223633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [57, 29, 385, 18, 451, 454], ⟨areaIndex (2, 6, 8), true, ((mkRat (172291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 7, 8, false⟩, [57, 29, 385, 18, 453, 438, 456], ⟨areaIndex (6, 7, 8), true, ((mkRat (196763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [59, 435, 25, 417, 446, 5, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (827183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 1, 3, true⟩, [124, 458, 25, 419, 21, 62], ⟨areaIndex (1, 3, 9), false, ((mkRat (136213) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 2, 8, false⟩, [124, 458, 25, 419, 451, 461], ⟨areaIndex (2, 8, 9), true, ((mkRat (153889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 7, 8, false⟩, [124, 458, 25, 419, 453, 462], ⟨areaIndex (7, 8, 9), true, ((mkRat (4729) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 466, 41, 40, 398, 450, 451], ⟨areaIndex (1, 2, 9), true, ((mkRat (475261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [69, 466, 41, 40, 433, 429, 452], ⟨areaIndex (1, 3, 9), true, ((mkRat (292851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [69, 466, 41, 40, 385, 443, 423], ⟨areaIndex (1, 6, 9), true, ((mkRat (128479) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [459, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (323361) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [465, 467, 25], ⟨areaIndex (1, 2, 8), true, ((mkRat (14443) 20000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [445, 468, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (529921) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [25, 469, 458], ⟨areaIndex (1, 6, 8), true, ((mkRat (453453) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [444, 25, 466], ⟨areaIndex (1, 7, 8), true, ((mkRat (45209) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [442, 465, 41], ⟨areaIndex (2, 4, 8), true, ((mkRat (53361) 125000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [40, 41, 466], ⟨areaIndex (4, 7, 8), true, ((mkRat (14029) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 8, 9⟩), [398, 25, 467, 22, 59], ⟨areaIndex (1, 4, 9), true, ((mkRat (19493) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [475, 18, 29, 471, 57], ⟨areaIndex (2, 6, 8), true, ((mkRat (34523) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [37, 1, 472, 470, 52], ⟨areaIndex (1, 3, 7), true, ((mkRat (6897) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [406, 51, 431, 5, 8], ⟨areaIndex (2, 3, 7), false, ((mkRat (299487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [455, 470, 37, 8, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (3531) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [27, 472, 37, 16, 61], ⟨areaIndex (2, 3, 8), true, ((mkRat (73907) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [481, 449, 40, 8, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (77097) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 6, 9⟩), [478, 25, 471, 458, 124], ⟨areaIndex (2, 8, 9), true, ((mkRat (15423) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 6, 7, 9⟩), [474, 458, 25, 462, 124], ⟨areaIndex (7, 8, 9), true, ((mkRat (94669) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [476, 9, 37, 135, 455, 14, 67], ⟨areaIndex (0, 6, 8), true, ((mkRat (193083) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 7 8), [27, 25, 37, 467, 482, 444, 464], ⟨areaIndex (2, 7, 8), true, ((mkRat (5769) 40000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 29, 8, 18, 44, 460, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (58657) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [481, 488, 131, 26, 470, 29, 50], ⟨areaIndex (2, 6, 7), true, ((mkRat (120529) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [447, 483, 25, 8, 15, 433, 68], ⟨areaIndex (0, 1, 9), true, ((mkRat (9269) 31250))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [16, 41, 482, 477, 471, 483, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (11289) 62500))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 462, 472, 14, 447, 459, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (51691) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [398, 485, 22, 457, 471, 40, 66], ⟨areaIndex (1, 7, 9), true, ((mkRat (87407) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 485, 481, 15, 470, 41, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (144719) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [25, 490, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (30163) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [489, 488, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (330843) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [483, 8, 463], ⟨areaIndex (0, 4, 9), true, ((mkRat (274119) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [489, 18, 492], ⟨areaIndex (1, 2, 7), true, ((mkRat (420293) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [484, 467, 25], ⟨areaIndex (1, 2, 8), true, ((mkRat (722491) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [494, 468, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (53057) 100000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [493, 25, 485], ⟨areaIndex (1, 7, 8), true, ((mkRat (362483) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [491, 484, 41], ⟨areaIndex (2, 4, 8), true, ((mkRat (213927) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [483, 494, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (391913) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [40, 41, 485], ⟨areaIndex (4, 7, 8), true, ((mkRat (280669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 7, false⟩, [45, 25, 15, 490, 496, 498, 487], ⟨areaIndex (2, 7, 9), true, ((mkRat (99371) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 8, 9, false⟩, [48, 489, 14, 488, 15, 484, 485], ⟨areaIndex (6, 8, 9), true, ((mkRat (103767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [49, 478, 486, 488, 470, 27, 37], ⟨areaIndex (3, 6, 7), true, ((mkRat (68783) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [51, 507, 14, 9, 46, 480], ⟨areaIndex (2, 3, 6), false, ((mkRat (55893) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 9, true⟩, [51, 507, 14, 9, 497, 483, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (150513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [57, 29, 385, 18, 499, 502], ⟨areaIndex (2, 6, 8), true, ((mkRat (172811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 7, 8, false⟩, [57, 29, 385, 18, 501, 487, 504], ⟨areaIndex (6, 7, 8), true, ((mkRat (19751) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [59, 484, 25, 467, 446, 5, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (82713) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 1, 3, true⟩, [124, 506, 25, 469, 21, 62], ⟨areaIndex (1, 3, 9), false, ((mkRat (34029) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 2, 8, false⟩, [124, 506, 25, 469, 499, 510], ⟨areaIndex (2, 8, 9), true, ((mkRat (77327) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 7, 8, false⟩, [124, 506, 25, 469, 501, 511], ⟨areaIndex (7, 8, 9), true, ((mkRat (47549) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 515, 41, 40, 398, 498, 499], ⟨areaIndex (1, 2, 9), true, ((mkRat (476159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [69, 515, 41, 40, 433, 479, 500], ⟨areaIndex (1, 3, 9), true, ((mkRat (293727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [69, 515, 41, 40, 385, 492, 473], ⟨areaIndex (1, 6, 9), true, ((mkRat (128847) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [507, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (161783) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [514, 516, 25], ⟨areaIndex (1, 2, 8), true, ((mkRat (723813) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [494, 517, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (265723) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [25, 518, 506], ⟨areaIndex (1, 6, 8), true, ((mkRat (454461) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [493, 25, 515], ⟨areaIndex (1, 7, 8), true, ((mkRat (11341) 31250))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [491, 514, 41], ⟨areaIndex (2, 4, 8), true, ((mkRat (214139) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 509, 506], ⟨areaIndex (4, 6, 8), true, ((mkRat (4341) 12500))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [40, 41, 515], ⟨areaIndex (4, 7, 8), true, ((mkRat (140549) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 8, 9⟩), [398, 25, 516, 22, 59], ⟨areaIndex (1, 4, 9), true, ((mkRat (48781) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [524, 18, 29, 520, 57], ⟨areaIndex (2, 6, 8), true, ((mkRat (173073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [503, 519, 37, 8, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (226361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [27, 521, 37, 16, 61], ⟨areaIndex (2, 3, 8), true, ((mkRat (148093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [529, 497, 40, 8, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (38591) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 6, 9⟩), [528, 25, 520, 506, 124], ⟨areaIndex (2, 8, 9), true, ((mkRat (154929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 6, 7, 9⟩), [523, 506, 25, 511, 124], ⟨areaIndex (7, 8, 9), true, ((mkRat (95173) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [526, 9, 37, 135, 503, 14, 67], ⟨areaIndex (0, 6, 8), true, ((mkRat (193361) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 7 8), [27, 25, 37, 516, 530, 493, 513], ⟨areaIndex (2, 7, 8), true, ((mkRat (144767) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 29, 8, 18, 44, 508, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (58667) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [529, 536, 131, 26, 519, 29, 50], ⟨areaIndex (2, 6, 7), true, ((mkRat (120597) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [495, 531, 25, 8, 15, 433, 68], ⟨areaIndex (0, 1, 9), true, ((mkRat (296793) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 3 8), [16, 525, 530, 385, 521, 29, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (211371) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [16, 41, 530, 527, 520, 531, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (1449) 8000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 511, 521, 14, 495, 507, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (12961) 62500))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [398, 533, 22, 505, 520, 40, 66], ⟨areaIndex (1, 7, 9), true, ((mkRat (87703) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [25, 538, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (482793) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [537, 48, 14], ⟨areaIndex (0, 2, 6), false, ((mkRat (166721) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [537, 536, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (330931) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [531, 8, 512], ⟨areaIndex (0, 4, 9), true, ((mkRat (137171) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [41, 546, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (230171) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [537, 18, 541], ⟨areaIndex (1, 2, 7), true, ((mkRat (420973) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [532, 516, 25], ⟨areaIndex (1, 2, 8), true, ((mkRat (90511) 125000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [542, 25, 533], ⟨areaIndex (1, 7, 8), true, ((mkRat (363579) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [540, 532, 41], ⟨areaIndex (2, 4, 8), true, ((mkRat (214527) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [40, 41, 533], ⟨areaIndex (4, 7, 8), true, ((mkRat (281173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 8, 9, false⟩, [48, 537, 14, 536, 15, 532, 533], ⟨areaIndex (6, 8, 9), true, ((mkRat (51997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [49, 528, 534, 536, 519, 27, 37], ⟨areaIndex (3, 6, 7), true, ((mkRat (34431) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [55, 41, 15, 546, 519, 529, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (138007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 8, false⟩, [57, 29, 385, 18, 543, 49, 547], ⟨areaIndex (0, 6, 8), false, ((mkRat (120619) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [57, 29, 385, 18, 549, 551], ⟨areaIndex (2, 6, 8), true, ((mkRat (173231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 7, 8, false⟩, [57, 29, 385, 18, 550, 535, 552], ⟨areaIndex (6, 7, 8), true, ((mkRat (198129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [59, 532, 25, 516, 446, 5, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (413543) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 2, 8, false⟩, [124, 553, 25, 518, 549, 557], ⟨areaIndex (2, 8, 9), true, ((mkRat (77641) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 3, 4, false⟩, [124, 553, 25, 518, 433, 539, 68], ⟨areaIndex (3, 4, 9), false, ((mkRat (170531) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 7, 8, false⟩, [124, 553, 25, 518, 550, 558], ⟨areaIndex (7, 8, 9), true, ((mkRat (95529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 562, 41, 40, 398, 548, 549], ⟨areaIndex (1, 2, 9), true, ((mkRat (119221) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 545 (0, 2, 7) true, [((mkRat (-330931) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 519 (0, 3, 7) true, [((mkRat (-161783) 500000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 446 (0, 1, 3) false, [((mkRat (447647) 500000), []), (-1, [0])]⟩,
    ⟨.endpoint 547 (0, 4, 8) false, [((mkRat (-230171) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 543 (0, 1, 8) false, [((mkRat (-482793) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 27 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 549 (1, 2, 8) true, [((mkRat (-90511) 125000), []), (-1, [0, 1]), (1, [0, 10]), (1, [1, 11])]⟩,
    ⟨.endpoint 398 (1, 2, 4) true, [((mkRat (-427589) 1000000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 37 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 552 (4, 7, 8) true, [((mkRat (-281173) 1000000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 539 (3, 4, 6) true, [((mkRat (788629) 1000000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 385 (1, 4, 6) false, [((mkRat (-241589) 1000000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 536 (0, 2, 6) true, [((mkRat (-58667) 500000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 544 (0, 2, 6) true, [((mkRat (166721) 500000), []), (-1, [1, 7])]⟩,
    ⟨.endpoint 554 (3, 6, 7) false, [((mkRat (-34431) 250000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 555 (3, 7, 9) true, [((mkRat (-138007) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 41 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 531 (3, 4, 9) false, [((mkRat (-288591) 250000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 538 (0, 1, 9) false, [((mkRat (-296793) 1000000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 40 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 14 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 15 (0, 8, 9) true, [((mkRat (-93) 1000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 29 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 560 (2, 8, 9) true, [((mkRat (-77641) 500000), []), (1, [1, 11]), (-1, [1, 13]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 542 (1, 7, 9) true, [((mkRat (-87703) 500000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 563 (1, 2, 9) true, [((mkRat (-119221) 250000), []), (-1, [0, 1]), (1, [0, 12]), (1, [1, 13])]⟩,
    ⟨.endpoint 123 (0, 4, 6) false, [((mkRat (152547) 250000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 522 (1, 6, 8) true, [((mkRat (-454461) 1000000), []), (-1, [0, 6]), (1, [0, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 553 (6, 8, 9) true, [((mkRat (-51997) 500000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 7, 9, 4), true, ((mkRat (711) 1250), (mkRat (1857) 5000), (mkRat (3049) 10000)), ⟨.record 519, (mkRat (161783) 500000)⟩, ⟨.record 555, (mkRat (138007) 1000000)⟩, ⟨.record 40, (mkRat (93) 1000)⟩, ⟨.record 8, (mkRat (189421607373) 200000000000)⟩, ⟨.record 559, (mkRat (413543) 500000)⟩, ⟨.record 546, (mkRat (137171) 500000)⟩, ⟨.record 561, (mkRat (170531) 500000)⟩⟩, true, ⟨.record 50, (mkRat (15468474559) 15625000000)⟩⟩, [((mkRat (-334059209373) 200000000000), []), ((mkRat (334059209373) 200000000000), [2, 3]), ((mkRat (-334059209373) 200000000000), [2, 12]), ((mkRat (-15468474559) 15625000000), [3, 13]), ((mkRat (15468474559) 15625000000), [12]), ((mkRat (334059209373) 200000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(0, 6, 7, 8, 4), true, ((mkRat (3049) 10000), (mkRat (4451) 10000), (mkRat (2651) 5000)), ⟨.record 14, (mkRat (93) 1000)⟩, ⟨.record 558, (mkRat (198129) 1000000)⟩, ⟨.record 552, (mkRat (281173) 1000000)⟩, ⟨.record 135, (mkRat (283403) 1000000)⟩, ⟨.record 556, (mkRat (120619) 250000)⟩, ⟨.record 547, (mkRat (230171) 500000)⟩, ⟨.record 126, (mkRat (71623) 125000)⟩⟩, true, ⟨.record 123, (mkRat (152547) 250000)⟩⟩, [((mkRat (40972801) 25000000), [3, 7]), ((mkRat (-152547) 250000), [3, 11]), ((mkRat (-40972801) 25000000), [6]), ((mkRat (40972801) 25000000), [6, 11]), ((mkRat (-40972801) 25000000), [7, 10]), ((mkRat (152547) 250000), [10])]⟩,
    ⟨.endpoint 16 (1, 2, 3) true, [((mkRat (-279) 1000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 18 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 25 (1, 8, 9) false, [((mkRat (-93) 1000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩],
    [⟨0, 1, true, ((mkRat (99601) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104233) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (107951) 200000))⟩,
    ⟨1, 9, true, ((mkRat (185451) 500000))⟩,
    ⟨2, 9, true, ((mkRat (202279) 500000))⟩,
    ⟨3, 0, false, ((mkRat (447647) 500000))⟩,
    ⟨4, 10, true, ((mkRat (525653) 1000000))⟩,
    ⟨5, 0, true, ((mkRat (590711) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (67407) 125000))⟩,
    ⟨6, 3, true, ((mkRat (25969) 250000))⟩,
    ⟨7, 1, false, ((mkRat (892141) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (18989) 31250))⟩,
    ⟨8, 11, true, ((mkRat (861179) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (697991) 1000000))⟩,
    ⟨9, 1, true, ((mkRat (71769) 100000))⟩,
    ⟨9, 3, true, ((mkRat (6607) 62500))⟩,
    ⟨10, 8, true, ((mkRat (859091) 1000000))⟩,
    ⟨10, 10, false, ((mkRat (408623) 500000))⟩,
    ⟨11, 9, false, ((mkRat (151209) 250000))⟩,
    ⟨12, 7, false, ((mkRat (434907) 500000))⟩,
    ⟨13, 6, true, ((mkRat (320947) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (131519) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (92921) 200000))⟩,
    ⟨16, 6, false, ((mkRat (181221) 250000))⟩,
    ⟨17, 12, false, ((mkRat (724319) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (869297) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (16341) 40000))⟩,
    ⟨19, 13, true, ((mkRat (27649) 50000))⟩,
    ⟨20, 12, true, ((mkRat (42521) 100000))⟩,
    ⟨21, 12, true, ((mkRat (427269) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (15863) 25000))⟩,
    ⟨22, 6, true, ((mkRat (170283) 500000))⟩,
    ⟨22, 7, false, ((mkRat (80419) 200000))⟩,
    ⟨23, 12, false, ((mkRat (716959) 1000000))⟩,
    ⟨24, 6, false, ((mkRat (88951) 125000))⟩,
    ⟨25, 12, false, ((mkRat (689337) 1000000))⟩,
    ⟨26, 13, true, ((mkRat (318897) 500000))⟩,
    ⟨27, 13, true, ((mkRat (33441) 50000))⟩,
    ⟨28, 6, false, ((mkRat (701297) 1000000))⟩,
    ⟨29, 7, false, ((mkRat (50133) 125000))⟩,
    ⟨30, 12, false, ((mkRat (340027) 500000))⟩,
    ⟨31, 2, false, ((mkRat (901) 4000))⟩,
    ⟨31, 3, false, ((mkRat (226529) 1000000))⟩,
    ⟨32, 9, true, ((mkRat (88311) 200000))⟩,
    ⟨33, 13, true, ((mkRat (7007) 10000))⟩,
    ⟨34, 7, false, ((mkRat (372313) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (104243) 1000000))⟩,
    ⟨5, 0, true, ((mkRat (147689) 250000))⟩,
    ⟨5, 10, true, ((mkRat (691689) 1000000))⟩,
    ⟨6, 3, true, ((mkRat (133239) 1000000))⟩,
    ⟨7, 1, false, ((mkRat (210891) 250000))⟩,
    ⟨35, 2, true, ((mkRat (57093) 500000))⟩,
    ⟨8, 11, true, ((mkRat (438399) 500000))⟩,
    ⟨9, 0, false, ((mkRat (84269) 125000))⟩,
    ⟨9, 1, true, ((mkRat (28713) 40000))⟩,
    ⟨9, 3, true, ((mkRat (139423) 1000000))⟩,
    ⟨10, 8, true, ((mkRat (923587) 1000000))⟩,
    ⟨10, 10, false, ((mkRat (101307) 125000))⟩,
    ⟨11, 9, false, ((mkRat (116197) 200000))⟩,
    ⟨11, 11, true, ((mkRat (176137) 200000))⟩,
    ⟨36, 6, true, ((mkRat (211427) 500000))⟩,
    ⟨36, 7, true, ((mkRat (3579) 25000))⟩,
    ⟨18, 13, false, ((mkRat (26919) 31250))⟩,
    ⟨19, 12, true, ((mkRat (56041) 125000))⟩,
    ⟨21, 12, true, ((mkRat (250283) 500000))⟩,
    ⟨21, 13, true, ((mkRat (146717) 200000))⟩,
    ⟨22, 7, false, ((mkRat (340459) 1000000))⟩,
    ⟨37, 13, false, ((mkRat (430033) 500000))⟩,
    ⟨24, 6, false, ((mkRat (66223) 100000))⟩,
    ⟨25, 12, false, ((mkRat (132799) 200000))⟩,
    ⟨31, 2, false, ((mkRat (194901) 1000000))⟩,
    ⟨31, 3, false, ((mkRat (217839) 1000000))⟩,
    ⟨32, 9, true, ((mkRat (458137) 1000000))⟩,
    ⟨5, 0, true, ((mkRat (119141) 200000))⟩,
    ⟨5, 10, true, ((mkRat (179037) 250000))⟩,
    ⟨7, 1, false, ((mkRat (819463) 1000000))⟩,
    ⟨35, 2, true, ((mkRat (61833) 500000))⟩,
    ⟨8, 11, true, ((mkRat (11127) 12500))⟩,
    ⟨9, 0, false, ((mkRat (651361) 1000000))⟩,
    ⟨9, 1, true, ((mkRat (736643) 1000000))⟩,
    ⟨9, 3, true, ((mkRat (16163) 100000))⟩,
    ⟨10, 8, true, ((mkRat (475987) 500000))⟩,
    ⟨10, 10, false, ((mkRat (796641) 1000000))⟩,
    ⟨11, 9, false, ((mkRat (17413) 31250))⟩,
    ⟨11, 11, true, ((mkRat (460197) 500000))⟩,
    ⟨36, 6, true, ((mkRat (58969) 125000))⟩,
    ⟨36, 7, true, ((mkRat (23303) 125000))⟩,
    ⟨18, 13, false, ((mkRat (426773) 500000))⟩,
    ⟨21, 12, true, ((mkRat (546873) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (386623) 500000))⟩,
    ⟨22, 6, true, ((mkRat (121349) 250000))⟩,
    ⟨22, 7, false, ((mkRat (28993) 100000))⟩,
    ⟨23, 12, false, ((mkRat (318869) 500000))⟩,
    ⟨37, 11, true, ((mkRat (934059) 1000000))⟩,
    ⟨37, 13, false, ((mkRat (831967) 1000000))⟩,
    ⟨24, 6, false, ((mkRat (307153) 500000))⟩,
    ⟨30, 12, false, ((mkRat (316323) 500000))⟩,
    ⟨31, 2, false, ((mkRat (6943) 40000))⟩,
    ⟨31, 3, false, ((mkRat (209377) 1000000))⟩,
    ⟨32, 9, true, ((mkRat (465387) 1000000))⟩],
    [((mkRat (119141) 200000), (mkRat (651361) 1000000)), ((mkRat (736643) 1000000), (mkRat (819463) 1000000)), ((mkRat (61833) 500000), (mkRat (6943) 40000)), ((mkRat (16163) 100000), (mkRat (209377) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (121349) 250000), (mkRat (307153) 500000)), ((mkRat (23303) 125000), (mkRat (28993) 100000)), ((mkRat (475987) 500000), 1), ((mkRat (465387) 1000000), (mkRat (17413) 31250)), ((mkRat (179037) 250000), (mkRat (796641) 1000000)), ((mkRat (934059) 1000000), 1), ((mkRat (546873) 1000000), (mkRat (316323) 500000)), ((mkRat (386623) 500000), (mkRat (831967) 1000000))]⟩⟩

def ppmp_node_rppmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1595916721) 20000000000)),
    .box (0, 3, 9) true ((mkRat (-13268689411) 20000000000)),
    .box (0, 4, 6) false ((mkRat (-42469132639) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-372678245441) 1000000000000)),
    .box (0, 6, 8) true ((mkRat (-111209188617) 500000000000)),
    .box (0, 6, 9) true ((mkRat (-47976865159) 250000000000)),
    .box (0, 7, 9) true ((mkRat (-95897403517) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-27874842263) 62500000000)),
    .box (1, 3, 9) true ((mkRat (-191586631589) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-105517360271) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-95803958221) 250000000000)),
    .box (1, 6, 9) true ((mkRat (-253397782811) 1000000000000)),
    .box (1, 7, 9) true ((mkRat (-6700668383) 40000000000)),
    .box (2, 4, 9) false ((mkRat (-49789139789) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-97076915763) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-108327860533) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (-19788289901) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-37881160777) 200000000000)),
    .box (2, 8, 9) true ((mkRat (-40044085079) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-65071629109) 250000000000)),
    .box (3, 6, 9) false ((mkRat (-5475012531) 31250000000)),
    .box (4, 6, 7) true ((mkRat (-310815544313) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (-73913257127) 500000000000)),
    .box (6, 7, 9) true ((mkRat (-19787290231) 125000000000)),
    .box (6, 8, 9) true ((mkRat (-1742081533) 250000000000))],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (87764383663) 200000000000))),
    (.floor (0, 1, 9) false, ((mkRat (65154996093) 200000000000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 9) true, ((mkRat (27874842263) 62500000000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 8) false .box, ((mkRat (518900878401) 1000000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (80586782049) 100000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [4, 1, 2], ⟨areaIndex (0, 1, 8), true, ((mkRat (255887) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [5, 4, 2], ⟨areaIndex (0, 1, 9), false, ((mkRat (332901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 8, 9⟩), [3, 7, 4, 0, 8], ⟨areaIndex (1, 2, 8), true, ((mkRat (808229) 1000000))⟩⟩]⟩, .interval 9 6⟩

def ppmp_node_rppmmpStage0Input : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rppmmpStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rppmmpStage0SignData1 : List SignStep := (ppmp_node_rppmmpStage0.signs.drop 0).take 8
def ppmp_node_rppmmpStage0Facts1 : List SFact := ppmp_node_rppmmpStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmpStage0Facts0
theorem ppmp_node_rppmmpStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts0 ppmp_node_rppmmpStage0SignData1 = some ppmp_node_rppmmpStage0Facts1 := by
  decide +kernel

def ppmp_node_rppmmpStage0SignData2 : List SignStep := (ppmp_node_rppmmpStage0.signs.drop 8).take 8
def ppmp_node_rppmmpStage0Facts2 : List SFact := ppmp_node_rppmmpStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmpStage0Facts1
theorem ppmp_node_rppmmpStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts1 ppmp_node_rppmmpStage0SignData2 = some ppmp_node_rppmmpStage0Facts2 := by
  decide +kernel

def ppmp_node_rppmmpStage0SignData3 : List SignStep := (ppmp_node_rppmmpStage0.signs.drop 16).take 8
def ppmp_node_rppmmpStage0Facts3 : List SFact := ppmp_node_rppmmpStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmpStage0Facts2
theorem ppmp_node_rppmmpStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts2 ppmp_node_rppmmpStage0SignData3 = some ppmp_node_rppmmpStage0Facts3 := by
  decide +kernel

def ppmp_node_rppmmpStage0SignData4 : List SignStep := (ppmp_node_rppmmpStage0.signs.drop 24).take 1
def ppmp_node_rppmmpStage0Facts4 : List SFact := ppmp_node_rppmmpStage0SignData4.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmpStage0Facts3
theorem ppmp_node_rppmmpStage0Signs4_checked :
    replaySigns .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts3 ppmp_node_rppmmpStage0SignData4 = some ppmp_node_rppmmpStage0Facts4 := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts0 ppmp_node_rppmmpStage0.signs = some ppmp_node_rppmmpStage0Facts4 := by
  let chunks := ppmp_node_rppmmpStage0SignData1 ++ (ppmp_node_rppmmpStage0SignData2 ++ (ppmp_node_rppmmpStage0SignData3 ++ (ppmp_node_rppmmpStage0SignData4)))
  have hSteps : chunks = ppmp_node_rppmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts0 steps = some ppmp_node_rppmmpStage0Facts4)
    hSteps (replaySigns_compose ppmp_node_rppmmpStage0Signs1_checked (replaySigns_compose ppmp_node_rppmmpStage0Signs2_checked (replaySigns_compose ppmp_node_rppmmpStage0Signs3_checked (ppmp_node_rppmmpStage0Signs4_checked))))

theorem ppmp_node_rppmmpStage0Seeds0_checked :
    (listSlice ppmp_node_rppmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Seeds1_checked :
    (listSlice ppmp_node_rppmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Seeds2_checked :
    (listSlice ppmp_node_rppmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Seeds3_checked :
    (listSlice ppmp_node_rppmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Seeds4_checked :
    (listSlice ppmp_node_rppmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Seeds5_checked :
    (listSlice ppmp_node_rppmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Seeds6_checked :
    (listSlice ppmp_node_rppmmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Seeds7_checked :
    (listSlice ppmp_node_rppmmpStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Seeds8_checked :
    (listSlice ppmp_node_rppmmpStage0.area.seeds (64,6)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Seeds_checked : ppmp_node_rppmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmmpStage0Seeds0_checked, ppmp_node_rppmmpStage0Seeds1_checked, ppmp_node_rppmmpStage0Seeds2_checked, ppmp_node_rppmmpStage0Seeds3_checked, ppmp_node_rppmmpStage0Seeds4_checked, ppmp_node_rppmmpStage0Seeds5_checked, ppmp_node_rppmmpStage0Seeds6_checked, ppmp_node_rppmmpStage0Seeds7_checked, ppmp_node_rppmmpStage0Seeds8_checked]

def ppmp_node_rppmmpStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40867815951) 250000000000))⟩,
    ⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (318872542563) 1000000000000))⟩,
    ⟨19, true, ((mkRat (150080382441) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (99587) 250000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (488358209683) 1000000000000))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨49, true, ((mkRat (16835285477) 100000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (10940837993) 50000000000))⟩,
    ⟨18, false, ((mkRat (197321611703) 250000000000))⟩,
    ⟨23, false, ((mkRat (208274374561) 1000000000000))⟩,
    ⟨24, false, ((mkRat (892231) 1000000))⟩,
    ⟨27, false, ((mkRat (547038425103) 1000000000000))⟩,
    ⟨28, false, ((mkRat (892231) 1000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨39, false, ((mkRat (104117748943) 125000000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨78, false, ((mkRat (215317079407) 250000000000))⟩,
    ⟨124, false, ((mkRat (309533927021) 500000000000))⟩,
    ⟨127, false, ((mkRat (206314325039) 250000000000))⟩,
    ⟨128, false, ((mkRat (215371053337) 250000000000))⟩,
    ⟨134, false, ((mkRat (26360338397) 40000000000))⟩,
    ⟨137, false, ((mkRat (101789) 200000))⟩,
    ⟨138, false, ((mkRat (167978097987) 200000000000))⟩,
    ⟨148, false, ((mkRat (456059201129) 1000000000000))⟩,
    ⟨178, false, ((mkRat (138389949973) 200000000000))⟩,
    ⟨237, false, ((mkRat (82358502983) 250000000000))⟩,
    ⟨248, false, ((mkRat (721139) 1000000))⟩,
    ⟨347, false, ((mkRat (11500019431) 25000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨478, false, ((mkRat (257743011129) 500000000000))⟩,
    ⟨18, true, ((mkRat (4201) 12500))⟩,
    ⟨48, true, ((mkRat (22147) 62500))⟩,
    ⟨49, false, ((mkRat (141499) 250000))⟩,
    ⟨146, false, ((mkRat (108267) 250000))⟩,
    ⟨168, false, ((mkRat (135097) 200000))⟩,
    ⟨16, true, ((mkRat (127439) 1000000))⟩,
    ⟨46, true, ((mkRat (11081) 40000))⟩,
    ⟨238, true, ((mkRat (109649) 1000000))⟩,
    ⟨268, true, ((mkRat (146169) 1000000))⟩,
    ⟨234, true, ((mkRat (45441) 250000))⟩,
    ⟨347, true, ((mkRat (87389) 500000))⟩,
    ⟨134, true, ((mkRat (85451) 500000))⟩,
    ⟨247, true, ((mkRat (37497) 200000))⟩,
    ⟨348, true, ((mkRat (335373) 1000000))⟩,
    ⟨349, true, ((mkRat (60409) 500000))⟩,
    ⟨147, true, ((mkRat (3303) 25000))⟩,
    ⟨137, true, ((mkRat (124811) 1000000))⟩,
    ⟨78, true, ((mkRat (74557) 250000))⟩,
    ⟨79, true, ((mkRat (37083) 200000))⟩,
    ⟨389, true, ((mkRat (101871) 1000000))⟩,
    ⟨278, true, ((mkRat (113269) 1000000))⟩,
    ⟨289, true, ((mkRat (115673) 1000000))⟩,
    ⟨68, true, ((mkRat (180217) 1000000))⟩,
    ⟨146, true, ((mkRat (52531) 250000))⟩,
    ⟨169, true, ((mkRat (133163) 1000000))⟩,
    ⟨127, true, ((mkRat (307623) 1000000))⟩,
    ⟨167, true, ((mkRat (141661) 1000000))⟩,
    ⟨267, true, ((mkRat (102573) 1000000))⟩,
    ⟨179, true, ((mkRat (1253) 10000))⟩,
    ⟨19, true, ((mkRat (1119) 5000))⟩,
    ⟨139, true, ((mkRat (167677) 1000000))⟩,
    ⟨249, true, ((mkRat (37461) 250000))⟩,
    ⟨279, true, ((mkRat (124097) 1000000))⟩,
    ⟨179, true, ((mkRat (35371) 250000))⟩,
    ⟨389, true, ((mkRat (33489) 250000))⟩,
    ⟨18, true, ((mkRat (2049) 5000))⟩,
    ⟨27, true, ((mkRat (288573) 1000000))⟩,
    ⟨49, true, ((mkRat (29373) 125000))⟩,
    ⟨48, true, ((mkRat (52623) 125000))⟩,
    ⟨124, true, ((mkRat (99031) 250000))⟩,
    ⟨127, true, ((mkRat (168617) 500000))⟩,
    ⟨129, true, ((mkRat (319163) 1000000))⟩,
    ⟨138, true, ((mkRat (394633) 1000000))⟩,
    ⟨178, true, ((mkRat (81871) 250000))⟩,
    ⟨248, true, ((mkRat (358517) 1000000))⟩,
    ⟨348, true, ((mkRat (173887) 500000))⟩,
    ⟨234, false, ((mkRat (150969) 250000))⟩,
    ⟨279, true, ((mkRat (80157) 500000))⟩,
    ⟨168, true, ((mkRat (101307) 250000))⟩,
    ⟨169, true, ((mkRat (1497) 8000))⟩,
    ⟨367, true, ((mkRat (123471) 1000000))⟩,
    ⟨236, false, ((mkRat (243753) 1000000))⟩,
    ⟨689, true, ((mkRat (100157) 1000000))⟩,
    ⟨46, false, ((mkRat (152547) 250000))⟩,
    ⟨168, false, ((mkRat (588679) 1000000))⟩,
    ⟨268, true, ((mkRat (31623) 200000))⟩,
    ⟨468, false, ((mkRat (71623) 125000))⟩,
    ⟨239, true, ((mkRat (64969) 500000))⟩,
    ⟨289, true, ((mkRat (28611) 200000))⟩,
    ⟨129, true, ((mkRat (412223) 1000000))⟩,
    ⟨139, true, ((mkRat (36361) 200000))⟩,
    ⟨47, true, ((mkRat (674603) 1000000))⟩,
    ⟨37, true, ((mkRat (309471) 1000000))⟩,
    ⟨138, true, ((mkRat (408761) 1000000))⟩,
    ⟨248, true, ((mkRat (385899) 1000000))⟩,
    ⟨46, true, ((mkRat (283403) 1000000))⟩,
    ⟨268, true, ((mkRat (40557) 250000))⟩,
    ⟨137, true, ((mkRat (86727) 500000))⟩,
    ⟨237, false, ((mkRat (322151) 1000000))⟩,
    ⟨347, true, ((mkRat (206153) 1000000))⟩,
    ⟨238, true, ((mkRat (5027) 40000))⟩,
    ⟨134, true, ((mkRat (272389) 1000000))⟩,
    ⟨348, true, ((mkRat (11279) 31250))⟩,
    ⟨349, true, ((mkRat (140373) 1000000))⟩,
    ⟨78, true, ((mkRat (324087) 1000000))⟩,
    ⟨278, true, ((mkRat (15731) 125000))⟩,
    ⟨289, true, ((mkRat (28741) 200000))⟩,
    ⟨68, true, ((mkRat (186673) 1000000))⟩,
    ⟨146, true, ((mkRat (2953) 12500))⟩,
    ⟨167, true, ((mkRat (176333) 1000000))⟩,
    ⟨26, true, ((mkRat (110633) 1000000))⟩,
    ⟨267, true, ((mkRat (115483) 1000000))⟩,
    ⟨19, true, ((mkRat (132301) 500000))⟩,
    ⟨139, true, ((mkRat (225429) 1000000))⟩,
    ⟨249, true, ((mkRat (160799) 1000000))⟩,
    ⟨179, true, ((mkRat (161259) 1000000))⟩,
    ⟨389, true, ((mkRat (13987) 100000))⟩,
    ⟨18, true, ((mkRat (225301) 500000))⟩,
    ⟨27, true, ((mkRat (79779) 250000))⟩,
    ⟨49, true, ((mkRat (254539) 1000000))⟩,
    ⟨124, true, ((mkRat (2639) 6250))⟩,
    ⟨127, true, ((mkRat (24051) 62500))⟩,
    ⟨138, true, ((mkRat (458299) 1000000))⟩,
    ⟨178, true, ((mkRat (347259) 1000000))⟩,
    ⟨248, true, ((mkRat (6211) 15625))⟩,
    ⟨348, true, ((mkRat (373243) 1000000))⟩,
    ⟨234, false, ((mkRat (3611) 6250))⟩,
    ⟨279, true, ((mkRat (89567) 500000))⟩,
    ⟨168, true, ((mkRat (428023) 1000000))⟩,
    ⟨169, true, ((mkRat (11287) 50000))⟩,
    ⟨689, true, ((mkRat (5081) 50000))⟩,
    ⟨367, true, ((mkRat (132359) 1000000))⟩,
    ⟨236, false, ((mkRat (237531) 1000000))⟩,
    ⟨268, true, ((mkRat (40993) 250000))⟩,
    ⟨16, true, ((mkRat (129863) 1000000))⟩,
    ⟨289, true, ((mkRat (29141) 200000))⟩,
    ⟨129, true, ((mkRat (111837) 250000))⟩,
    ⟨139, true, ((mkRat (60673) 250000))⟩,
    ⟨37, true, ((mkRat (318359) 1000000))⟩,
    ⟨138, true, ((mkRat (237781) 500000))⟩,
    ⟨248, true, ((mkRat (24969) 62500))⟩,
    ⟨149, true, ((mkRat (46937) 500000))⟩,
    ⟨268, true, ((mkRat (10267) 62500))⟩,
    ⟨137, true, ((mkRat (199683) 1000000))⟩,
    ⟨237, false, ((mkRat (76099) 250000))⟩,
    ⟨347, true, ((mkRat (4359) 20000))⟩,
    ⟨238, true, ((mkRat (137881) 1000000))⟩,
    ⟨134, true, ((mkRat (76629) 250000))⟩,
    ⟨349, true, ((mkRat (29521) 200000))⟩,
    ⟨78, true, ((mkRat (164739) 500000))⟩,
    ⟨278, true, ((mkRat (133853) 1000000))⟩,
    ⟨289, true, ((mkRat (18219) 125000))⟩,
    ⟨68, true, ((mkRat (94581) 500000))⟩,
    ⟨146, true, ((mkRat (6017) 25000))⟩,
    ⟨167, true, ((mkRat (188537) 1000000))⟩,
    ⟨139, true, ((mkRat (12353) 50000))⟩,
    ⟨26, true, ((mkRat (112699) 1000000))⟩,
    ⟨267, true, ((mkRat (118091) 1000000))⟩,
    ⟨19, true, ((mkRat (11337) 40000))⟩,
    ⟨249, true, ((mkRat (168269) 1000000))⟩,
    ⟨179, true, ((mkRat (83527) 500000))⟩,
    ⟨389, true, ((mkRat (141847) 1000000))⟩,
    ⟨13, false, ((mkRat (225571) 250000))⟩,
    ⟨18, true, ((mkRat (18777) 40000))⟩,
    ⟨27, true, ((mkRat (32379) 100000))⟩,
    ⟨49, true, ((mkRat (261771) 1000000))⟩,
    ⟨124, true, ((mkRat (10667) 25000))⟩,
    ⟨127, true, ((mkRat (99907) 250000))⟩,
    ⟨138, true, ((mkRat (481907) 1000000))⟩,
    ⟨178, true, ((mkRat (176527) 500000))⟩,
    ⟨248, true, ((mkRat (407021) 1000000))⟩,
    ⟨348, true, ((mkRat (95613) 250000))⟩,
    ⟨234, false, ((mkRat (14333) 25000))⟩,
    ⟨279, true, ((mkRat (46887) 250000))⟩,
    ⟨168, true, ((mkRat (218069) 500000))⟩,
    ⟨169, true, ((mkRat (239827) 1000000))⟩,
    ⟨689, true, ((mkRat (6373) 62500))⟩,
    ⟨367, true, ((mkRat (134491) 1000000))⟩,
    ⟨236, false, ((mkRat (22691) 100000))⟩,
    ⟨469, true, ((mkRat (72597) 500000))⟩,
    ⟨268, true, ((mkRat (165401) 1000000))⟩,
    ⟨678, true, ((mkRat (188587) 1000000))⟩,
    ⟨39, false, ((mkRat (207211) 250000))⟩,
    ⟨289, true, ((mkRat (146341) 1000000))⟩,
    ⟨129, true, ((mkRat (28601) 62500))⟩,
    ⟨139, true, ((mkRat (269873) 1000000))⟩,
    ⟨169, true, ((mkRat (121307) 500000))⟩,
    ⟨37, true, ((mkRat (320491) 1000000))⟩,
    ⟨128, true, ((mkRat (696957) 1000000))⟩,
    ⟨138, true, ((mkRat (6309) 12500))⟩,
    ⟨168, true, ((mkRat (218791) 500000))⟩,
    ⟨468, true, ((mkRat (170081) 500000))⟩,
    ⟨137, true, ((mkRat (105297) 500000))⟩,
    ⟨237, false, ((mkRat (150371) 500000))⟩,
    ⟨347, true, ((mkRat (110949) 500000))⟩,
    ⟨134, true, ((mkRat (156159) 500000))⟩,
    ⟨349, true, ((mkRat (150289) 1000000))⟩,
    ⟨268, true, ((mkRat (83509) 500000))⟩,
    ⟨278, true, ((mkRat (68769) 500000))⟩,
    ⟨289, true, ((mkRat (147109) 1000000))⟩,
    ⟨68, true, ((mkRat (11939) 62500))⟩,
    ⟨146, true, ((mkRat (48287) 200000))⟩,
    ⟨26, true, ((mkRat (58113) 500000))⟩,
    ⟨267, true, ((mkRat (119531) 1000000))⟩,
    ⟨19, true, ((mkRat (290511) 1000000))⟩,
    ⟨167, true, ((mkRat (19747) 100000))⟩,
    ⟨179, true, ((mkRat (169093) 1000000))⟩,
    ⟨389, true, ((mkRat (142429) 1000000))⟩,
    ⟨13, false, ((mkRat (448241) 500000))⟩,
    ⟨18, true, ((mkRat (476511) 1000000))⟩,
    ⟨27, true, ((mkRat (328757) 1000000))⟩,
    ⟨49, true, ((mkRat (268553) 1000000))⟩,
    ⟨124, true, ((mkRat (85487) 200000))⟩,
    ⟨127, true, ((mkRat (410001) 1000000))⟩,
    ⟨128, true, ((mkRat (27909) 40000))⟩,
    ⟨138, true, ((mkRat (252651) 500000))⟩,
    ⟨178, true, ((mkRat (355093) 1000000))⟩,
    ⟨348, true, ((mkRat (192859) 500000))⟩,
    ⟨234, false, ((mkRat (114513) 200000))⟩,
    ⟨279, true, ((mkRat (48043) 250000))⟩,
    ⟨168, true, ((mkRat (439873) 1000000))⟩,
    ⟨169, true, ((mkRat (122337) 500000))⟩,
    ⟨689, true, ((mkRat (51099) 500000))⟩,
    ⟨367, true, ((mkRat (4237) 31250))⟩,
    ⟨236, false, ((mkRat (56157) 250000))⟩,
    ⟨469, true, ((mkRat (73869) 500000))⟩,
    ⟨678, true, ((mkRat (191471) 1000000))⟩,
    ⟨39, false, ((mkRat (41389) 50000))⟩,
    ⟨139, false, ((mkRat (273351) 500000))⟩,
    ⟨289, true, ((mkRat (73757) 500000))⟩,
    ⟨129, true, ((mkRat (93011) 200000))⟩,
    ⟨139, true, ((mkRat (56423) 200000))⟩,
    ⟨169, true, ((mkRat (124567) 500000))⟩,
    ⟨37, true, ((mkRat (20099) 62500))⟩,
    ⟨128, true, ((mkRat (705569) 1000000))⟩,
    ⟨138, true, ((mkRat (64693) 125000))⟩,
    ⟨168, true, ((mkRat (111083) 250000))⟩,
    ⟨468, true, ((mkRat (42867) 125000))⟩,
    ⟨137, true, ((mkRat (1347) 6250))⟩,
    ⟨237, false, ((mkRat (29993) 100000))⟩,
    ⟨347, true, ((mkRat (55861) 250000))⟩,
    ⟨238, true, ((mkRat (145553) 1000000))⟩,
    ⟨134, true, ((mkRat (39163) 125000))⟩,
    ⟨349, true, ((mkRat (152263) 1000000))⟩,
    ⟨268, true, ((mkRat (169063) 1000000))⟩,
    ⟨289, true, ((mkRat (149199) 1000000))⟩,
    ⟨68, true, ((mkRat (38337) 200000))⟩,
    ⟨146, true, ((mkRat (241563) 1000000))⟩,
    ⟨278, true, ((mkRat (2799) 20000))⟩,
    ⟨26, true, ((mkRat (116983) 1000000))⟩,
    ⟨267, true, ((mkRat (59993) 500000))⟩,
    ⟨19, true, ((mkRat (293757) 1000000))⟩,
    ⟨167, true, ((mkRat (8061) 40000))⟩,
    ⟨179, true, ((mkRat (85449) 500000))⟩,
    ⟨389, true, ((mkRat (142681) 1000000))⟩,
    ⟨13, false, ((mkRat (111937) 125000))⟩,
    ⟨18, true, ((mkRat (479757) 1000000))⟩,
    ⟨27, true, ((mkRat (329969) 1000000))⟩,
    ⟨49, true, ((mkRat (271591) 1000000))⟩,
    ⟨124, true, ((mkRat (427563) 1000000))⟩,
    ⟨127, true, ((mkRat (414511) 1000000))⟩,
    ⟨128, true, ((mkRat (353627) 500000))⟩,
    ⟨138, true, ((mkRat (129449) 250000))⟩,
    ⟨178, true, ((mkRat (178449) 500000))⟩,
    ⟨348, true, ((mkRat (48493) 125000))⟩,
    ⟨234, false, ((mkRat (572437) 1000000))⟩,
    ⟨279, true, ((mkRat (19469) 100000))⟩,
    ⟨689, true, ((mkRat (51277) 500000))⟩,
    ⟨367, true, ((mkRat (17039) 125000))⟩,
    ⟨236, false, ((mkRat (224039) 1000000))⟩,
    ⟨469, true, ((mkRat (149101) 1000000))⟩,
    ⟨678, true, ((mkRat (19343) 100000))⟩,
    ⟨39, false, ((mkRat (827481) 1000000))⟩,
    ⟨139, false, ((mkRat (109239) 200000))⟩,
    ⟨289, true, ((mkRat (149919) 1000000))⟩,
    ⟨129, true, ((mkRat (5871) 12500))⟩,
    ⟨139, true, ((mkRat (57539) 200000))⟩,
    ⟨169, true, ((mkRat (252553) 1000000))⟩,
    ⟨37, true, ((mkRat (40289) 125000))⟩,
    ⟨128, true, ((mkRat (712599) 1000000))⟩,
    ⟨138, true, ((mkRat (32711) 62500))⟩,
    ⟨168, true, ((mkRat (448107) 1000000))⟩,
    ⟨468, true, ((mkRat (68931) 200000))⟩,
    ⟨149, true, ((mkRat (4843) 50000))⟩,
    ⟨137, true, ((mkRat (27237) 125000))⟩,
    ⟨237, false, ((mkRat (299707) 1000000))⟩,
    ⟨347, true, ((mkRat (14031) 62500))⟩,
    ⟨238, true, ((mkRat (73309) 500000))⟩,
    ⟨134, true, ((mkRat (4898) 15625))⟩,
    ⟨349, true, ((mkRat (30651) 200000))⟩,
    ⟨268, true, ((mkRat (170243) 1000000))⟩,
    ⟨289, true, ((mkRat (151037) 1000000))⟩,
    ⟨68, true, ((mkRat (38427) 200000))⟩,
    ⟨146, true, ((mkRat (48317) 200000))⟩,
    ⟨278, true, ((mkRat (141681) 1000000))⟩,
    ⟨26, true, ((mkRat (117179) 1000000))⟩,
    ⟨267, true, ((mkRat (120223) 1000000))⟩,
    ⟨19, true, ((mkRat (295283) 1000000))⟩,
    ⟨249, true, ((mkRat (17783) 100000))⟩,
    ⟨167, true, ((mkRat (8151) 40000))⟩,
    ⟨179, true, ((mkRat (86073) 500000))⟩,
    ⟨389, true, ((mkRat (142851) 1000000))⟩,
    ⟨13, false, ((mkRat (27979) 31250))⟩,
    ⟨18, true, ((mkRat (481283) 1000000))⟩,
    ⟨27, true, ((mkRat (165201) 500000))⟩,
    ⟨49, true, ((mkRat (136441) 500000))⟩,
    ⟨124, true, ((mkRat (85517) 200000))⟩,
    ⟨127, true, ((mkRat (208499) 500000))⟩,
    ⟨128, true, ((mkRat (713717) 1000000))⟩,
    ⟨138, true, ((mkRat (261773) 500000))⟩,
    ⟨178, true, ((mkRat (179073) 500000))⟩,
    ⟨248, true, ((mkRat (421867) 1000000))⟩,
    ⟨348, true, ((mkRat (194553) 500000))⟩,
    ⟨234, false, ((mkRat (114483) 200000))⟩,
    ⟨279, true, ((mkRat (196357) 1000000))⟩,
    ⟨689, true, ((mkRat (51433) 500000))⟩,
    ⟨367, true, ((mkRat (68377) 500000))⟩,
    ⟨236, false, ((mkRat (55959) 250000))⟩,
    ⟨268, true, ((mkRat (85297) 500000))⟩,
    ⟨678, true, ((mkRat (48707) 250000))⟩,
    ⟨39, false, ((mkRat (103417) 125000))⟩,
    ⟨139, false, ((mkRat (545749) 1000000))⟩,
    ⟨289, true, ((mkRat (30333) 200000))⟩,
    ⟨789, true, ((mkRat (93361) 1000000))⟩,
    ⟨129, true, ((mkRat (472447) 1000000))⟩,
    ⟨139, true, ((mkRat (290349) 1000000))⟩,
    ⟨169, true, ((mkRat (254703) 1000000))⟩,
    ⟨37, true, ((mkRat (161377) 500000))⟩,
    ⟨128, true, ((mkRat (89639) 125000))⟩,
    ⟨138, true, ((mkRat (2631) 5000))⟩,
    ⟨168, true, ((mkRat (450569) 1000000))⟩,
    ⟨178, true, ((mkRat (358507) 1000000))⟩,
    ⟨248, true, ((mkRat (84499) 200000))⟩,
    ⟨478, true, ((mkRat (279361) 1000000))⟩,
    ⟨149, true, ((mkRat (97161) 1000000))⟩,
    ⟨268, true, ((mkRat (85599) 500000))⟩,
    ⟨137, true, ((mkRat (2191) 10000))⟩,
    ⟨237, false, ((mkRat (299591) 1000000))⟩,
    ⟨347, true, ((mkRat (14067) 62500))⟩,
    ⟨238, true, ((mkRat (73567) 500000))⟩,
    ⟨134, true, ((mkRat (627) 2000))⟩,
    ⟨349, true, ((mkRat (76857) 500000))⟩,
    ⟨289, true, ((mkRat (76177) 500000))⟩,
    ⟨789, true, ((mkRat (5839) 62500))⟩,
    ⟨68, true, ((mkRat (96221) 500000))⟩,
    ⟨146, true, ((mkRat (241589) 1000000))⟩,
    ⟨278, true, ((mkRat (142767) 1000000))⟩,
    ⟨26, true, ((mkRat (58623) 500000))⟩,
    ⟨267, true, ((mkRat (30087) 250000))⟩,
    ⟨19, true, ((mkRat (295991) 1000000))⟩,
    ⟨249, true, ((mkRat (179157) 1000000))⟩,
    ⟨167, true, ((mkRat (205099) 1000000))⟩,
    ⟨179, true, ((mkRat (173197) 1000000))⟩,
    ⟨389, true, ((mkRat (71681) 500000))⟩,
    ⟨13, false, ((mkRat (8953) 10000))⟩,
    ⟨18, true, ((mkRat (481991) 1000000))⟩,
    ⟨27, true, ((mkRat (165297) 500000))⟩,
    ⟨49, true, ((mkRat (136743) 500000))⟩,
    ⟨124, true, ((mkRat (427589) 1000000))⟩,
    ⟨127, true, ((mkRat (418447) 1000000))⟩,
    ⟨128, true, ((mkRat (717801) 1000000))⟩,
    ⟨138, true, ((mkRat (526711) 1000000))⟩,
    ⟨178, true, ((mkRat (359621) 1000000))⟩,
    ⟨248, true, ((mkRat (424511) 1000000))⟩,
    ⟨348, true, ((mkRat (97519) 250000))⟩,
    ⟨478, true, ((mkRat (4366) 15625))⟩,
    ⟨234, false, ((mkRat (572411) 1000000))⟩,
    ⟨279, true, ((mkRat (197381) 1000000))⟩,
    ⟨689, true, ((mkRat (103181) 1000000))⟩,
    ⟨367, true, ((mkRat (34271) 250000))⟩,
    ⟨236, false, ((mkRat (111857) 500000))⟩,
    ⟨268, true, ((mkRat (42901) 250000))⟩,
    ⟨678, true, ((mkRat (195873) 1000000))⟩,
    ⟨39, false, ((mkRat (827249) 1000000))⟩,
    ⟨139, false, ((mkRat (5453) 10000))⟩,
    ⟨289, true, ((mkRat (152923) 1000000))⟩,
    ⟨789, true, ((mkRat (11747) 125000))⟩,
    ⟨129, true, ((mkRat (11853) 25000))⟩,
    ⟨139, true, ((mkRat (145903) 500000))⟩,
    ⟨169, true, ((mkRat (256037) 1000000))⟩,
    ⟨37, true, ((mkRat (80771) 250000))⟩,
    ⟨128, true, ((mkRat (720043) 1000000))⟩,
    ⟨138, true, ((mkRat (66021) 125000))⟩,
    ⟨168, true, ((mkRat (226109) 500000))⟩,
    ⟨178, true, ((mkRat (360173) 1000000))⟩,
    ⟨248, true, ((mkRat (10627) 25000))⟩,
    ⟨478, true, ((mkRat (34997) 125000))⟩,
    ⟨149, true, ((mkRat (48671) 500000))⟩,
    ⟨268, true, ((mkRat (172027) 1000000))⟩,
    ⟨137, true, ((mkRat (219953) 1000000))⟩,
    ⟨237, false, ((mkRat (74883) 250000))⟩,
    ⟨347, true, ((mkRat (225537) 1000000))⟩,
    ⟨238, true, ((mkRat (73747) 500000))⟩,
    ⟨134, true, ((mkRat (156753) 500000))⟩,
    ⟨349, true, ((mkRat (30797) 200000))⟩,
    ⟨289, true, ((mkRat (76691) 500000))⟩,
    ⟨789, true, ((mkRat (94073) 1000000))⟩,
    ⟨68, true, ((mkRat (192763) 1000000))⟩,
    ⟨278, true, ((mkRat (8973) 62500))⟩,
    ⟨26, true, ((mkRat (117287) 1000000))⟩,
    ⟨267, true, ((mkRat (30111) 250000))⟩,
    ⟨19, true, ((mkRat (296363) 1000000))⟩,
    ⟨249, true, ((mkRat (179999) 1000000))⟩,
    ⟨167, true, ((mkRat (206013) 1000000))⟩,
    ⟨179, true, ((mkRat (43523) 250000))⟩,
    ⟨389, true, ((mkRat (14407) 100000))⟩,
    ⟨13, false, ((mkRat (447647) 500000))⟩,
    ⟨18, true, ((mkRat (482363) 1000000))⟩,
    ⟨27, true, ((mkRat (330731) 1000000))⟩,
    ⟨49, true, ((mkRat (68461) 250000))⟩,
    ⟨127, true, ((mkRat (419457) 1000000))⟩,
    ⟨128, true, ((mkRat (360251) 500000))⟩,
    ⟨138, true, ((mkRat (132219) 250000))⟩,
    ⟨178, true, ((mkRat (72233) 200000))⟩,
    ⟨248, true, ((mkRat (426381) 1000000))⟩,
    ⟨348, true, ((mkRat (78211) 200000))⟩,
    ⟨478, true, ((mkRat (280073) 1000000))⟩,
    ⟨279, true, ((mkRat (12383) 62500))⟩,
    ⟨689, true, ((mkRat (20699) 200000))⟩,
    ⟨367, true, ((mkRat (137361) 1000000))⟩,
    ⟨236, false, ((mkRat (223633) 1000000))⟩,
    ⟨268, true, ((mkRat (172291) 1000000))⟩,
    ⟨678, true, ((mkRat (196763) 1000000))⟩,
    ⟨39, false, ((mkRat (827183) 1000000))⟩,
    ⟨139, false, ((mkRat (136213) 250000))⟩,
    ⟨289, true, ((mkRat (153889) 1000000))⟩,
    ⟨789, true, ((mkRat (4729) 50000))⟩,
    ⟨129, true, ((mkRat (475261) 1000000))⟩,
    ⟨139, true, ((mkRat (292851) 1000000))⟩,
    ⟨169, true, ((mkRat (128479) 500000))⟩,
    ⟨37, true, ((mkRat (323361) 1000000))⟩,
    ⟨128, true, ((mkRat (14443) 20000))⟩,
    ⟨138, true, ((mkRat (529921) 1000000))⟩,
    ⟨168, true, ((mkRat (453453) 1000000))⟩,
    ⟨178, true, ((mkRat (45209) 125000))⟩,
    ⟨248, true, ((mkRat (53361) 125000))⟩,
    ⟨478, true, ((mkRat (14029) 50000))⟩,
    ⟨149, true, ((mkRat (19493) 200000))⟩,
    ⟨268, true, ((mkRat (34523) 200000))⟩,
    ⟨137, true, ((mkRat (6897) 31250))⟩,
    ⟨237, false, ((mkRat (299487) 1000000))⟩,
    ⟨347, true, ((mkRat (3531) 15625))⟩,
    ⟨238, true, ((mkRat (73907) 500000))⟩,
    ⟨349, true, ((mkRat (77097) 500000))⟩,
    ⟨289, true, ((mkRat (15423) 100000))⟩,
    ⟨789, true, ((mkRat (94669) 1000000))⟩,
    ⟨68, true, ((mkRat (193083) 1000000))⟩,
    ⟨278, true, ((mkRat (5769) 40000))⟩,
    ⟨26, true, ((mkRat (58657) 500000))⟩,
    ⟨267, true, ((mkRat (120529) 1000000))⟩,
    ⟨19, true, ((mkRat (9269) 31250))⟩,
    ⟨249, true, ((mkRat (11289) 62500))⟩,
    ⟨167, true, ((mkRat (51691) 250000))⟩,
    ⟨179, true, ((mkRat (87407) 500000))⟩,
    ⟨389, true, ((mkRat (144719) 1000000))⟩,
    ⟨18, true, ((mkRat (30163) 62500))⟩,
    ⟨27, true, ((mkRat (330843) 1000000))⟩,
    ⟨49, true, ((mkRat (274119) 1000000))⟩,
    ⟨127, true, ((mkRat (420293) 1000000))⟩,
    ⟨128, true, ((mkRat (722491) 1000000))⟩,
    ⟨138, true, ((mkRat (53057) 100000))⟩,
    ⟨178, true, ((mkRat (362483) 1000000))⟩,
    ⟨248, true, ((mkRat (213927) 500000))⟩,
    ⟨348, true, ((mkRat (391913) 1000000))⟩,
    ⟨478, true, ((mkRat (280669) 1000000))⟩,
    ⟨279, true, ((mkRat (99371) 500000))⟩,
    ⟨689, true, ((mkRat (103767) 1000000))⟩,
    ⟨367, true, ((mkRat (68783) 500000))⟩,
    ⟨236, false, ((mkRat (55893) 250000))⟩,
    ⟨469, true, ((mkRat (150513) 1000000))⟩,
    ⟨268, true, ((mkRat (172811) 1000000))⟩,
    ⟨678, true, ((mkRat (19751) 100000))⟩,
    ⟨39, false, ((mkRat (82713) 100000))⟩,
    ⟨139, false, ((mkRat (34029) 62500))⟩,
    ⟨289, true, ((mkRat (77327) 500000))⟩,
    ⟨789, true, ((mkRat (47549) 500000))⟩,
    ⟨129, true, ((mkRat (476159) 1000000))⟩,
    ⟨139, true, ((mkRat (293727) 1000000))⟩,
    ⟨169, true, ((mkRat (128847) 500000))⟩,
    ⟨37, true, ((mkRat (161783) 500000))⟩,
    ⟨128, true, ((mkRat (723813) 1000000))⟩,
    ⟨138, true, ((mkRat (265723) 500000))⟩,
    ⟨168, true, ((mkRat (454461) 1000000))⟩,
    ⟨178, true, ((mkRat (11341) 31250))⟩,
    ⟨248, true, ((mkRat (214139) 500000))⟩,
    ⟨468, true, ((mkRat (4341) 12500))⟩,
    ⟨478, true, ((mkRat (140549) 500000))⟩,
    ⟨149, true, ((mkRat (48781) 500000))⟩,
    ⟨268, true, ((mkRat (173073) 1000000))⟩,
    ⟨347, true, ((mkRat (226361) 1000000))⟩,
    ⟨238, true, ((mkRat (148093) 1000000))⟩,
    ⟨349, true, ((mkRat (38591) 250000))⟩,
    ⟨289, true, ((mkRat (154929) 1000000))⟩,
    ⟨789, true, ((mkRat (95173) 1000000))⟩,
    ⟨68, true, ((mkRat (193361) 1000000))⟩,
    ⟨278, true, ((mkRat (144767) 1000000))⟩,
    ⟨26, true, ((mkRat (58667) 500000))⟩,
    ⟨267, true, ((mkRat (120597) 1000000))⟩,
    ⟨19, true, ((mkRat (296793) 1000000))⟩,
    ⟨346, true, ((mkRat (211371) 1000000))⟩,
    ⟨249, true, ((mkRat (1449) 8000))⟩,
    ⟨167, true, ((mkRat (12961) 62500))⟩,
    ⟨179, true, ((mkRat (87703) 500000))⟩,
    ⟨18, true, ((mkRat (482793) 1000000))⟩,
    ⟨26, false, ((mkRat (166721) 500000))⟩,
    ⟨27, true, ((mkRat (330931) 1000000))⟩,
    ⟨49, true, ((mkRat (137171) 500000))⟩,
    ⟨48, true, ((mkRat (230171) 500000))⟩,
    ⟨127, true, ((mkRat (420973) 1000000))⟩,
    ⟨128, true, ((mkRat (90511) 125000))⟩,
    ⟨178, true, ((mkRat (363579) 1000000))⟩,
    ⟨248, true, ((mkRat (214527) 500000))⟩,
    ⟨478, true, ((mkRat (281173) 1000000))⟩,
    ⟨689, true, ((mkRat (51997) 500000))⟩,
    ⟨367, true, ((mkRat (34431) 250000))⟩,
    ⟨379, true, ((mkRat (138007) 1000000))⟩,
    ⟨68, false, ((mkRat (120619) 250000))⟩,
    ⟨268, true, ((mkRat (173231) 1000000))⟩,
    ⟨678, true, ((mkRat (198129) 1000000))⟩,
    ⟨39, false, ((mkRat (413543) 500000))⟩,
    ⟨289, true, ((mkRat (77641) 500000))⟩,
    ⟨349, false, ((mkRat (170531) 500000))⟩,
    ⟨789, true, ((mkRat (95529) 1000000))⟩,
    ⟨129, true, ((mkRat (119221) 250000))⟩]
theorem ppmp_node_rppmmpStage0Records_eq : ppmp_node_rppmmpStage0Records = ppmp_node_rppmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rppmmpStage0Area0_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area1_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area2_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area3_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area4_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area5_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area6_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area7_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area8_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area9_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area10_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area11_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area12_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area13_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area14_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area15_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area16_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area17_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area18_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area19_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area20_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area21_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area22_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (264,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area23_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (276,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area24_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (288,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area25_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (300,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area26_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (312,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area27_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (324,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area28_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (336,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area29_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (348,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area30_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (360,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area31_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (372,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area32_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (384,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area33_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (396,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area34_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (408,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area35_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (420,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area36_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (432,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area37_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (444,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area38_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (456,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area39_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (468,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area40_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (480,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area41_checked :
    ppmp_node_rppmmpStage0.area.checkSlice .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records (492,2) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Area_checked :
    ppmp_node_rppmmpStage0.area.check .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 = true := by
  apply AreaStage.check_of_slices ppmp_node_rppmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 2)] ppmp_node_rppmmpStage0Records_eq (by decide +kernel) ppmp_node_rppmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmmpStage0Area0_checked, ppmp_node_rppmmpStage0Area1_checked, ppmp_node_rppmmpStage0Area2_checked, ppmp_node_rppmmpStage0Area3_checked, ppmp_node_rppmmpStage0Area4_checked, ppmp_node_rppmmpStage0Area5_checked, ppmp_node_rppmmpStage0Area6_checked, ppmp_node_rppmmpStage0Area7_checked, ppmp_node_rppmmpStage0Area8_checked, ppmp_node_rppmmpStage0Area9_checked, ppmp_node_rppmmpStage0Area10_checked, ppmp_node_rppmmpStage0Area11_checked, ppmp_node_rppmmpStage0Area12_checked, ppmp_node_rppmmpStage0Area13_checked, ppmp_node_rppmmpStage0Area14_checked, ppmp_node_rppmmpStage0Area15_checked, ppmp_node_rppmmpStage0Area16_checked, ppmp_node_rppmmpStage0Area17_checked, ppmp_node_rppmmpStage0Area18_checked, ppmp_node_rppmmpStage0Area19_checked, ppmp_node_rppmmpStage0Area20_checked, ppmp_node_rppmmpStage0Area21_checked, ppmp_node_rppmmpStage0Area22_checked, ppmp_node_rppmmpStage0Area23_checked, ppmp_node_rppmmpStage0Area24_checked, ppmp_node_rppmmpStage0Area25_checked, ppmp_node_rppmmpStage0Area26_checked, ppmp_node_rppmmpStage0Area27_checked, ppmp_node_rppmmpStage0Area28_checked, ppmp_node_rppmmpStage0Area29_checked, ppmp_node_rppmmpStage0Area30_checked, ppmp_node_rppmmpStage0Area31_checked, ppmp_node_rppmmpStage0Area32_checked, ppmp_node_rppmmpStage0Area33_checked, ppmp_node_rppmmpStage0Area34_checked, ppmp_node_rppmmpStage0Area35_checked, ppmp_node_rppmmpStage0Area36_checked, ppmp_node_rppmmpStage0Area37_checked, ppmp_node_rppmmpStage0Area38_checked, ppmp_node_rppmmpStage0Area39_checked, ppmp_node_rppmmpStage0Area40_checked, ppmp_node_rppmmpStage0Area41_checked]

theorem ppmp_node_rppmmpStage0Factors0_checked :
    (listSlice ppmp_node_rppmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Factors1_checked :
    (listSlice ppmp_node_rppmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Factors2_checked :
    (listSlice ppmp_node_rppmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Factors3_checked :
    (listSlice ppmp_node_rppmmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Factors4_checked :
    (listSlice ppmp_node_rppmmpStage0.coordinate.factors (32,6)).all (CoordinateFactor.check .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Factors_checked : ppmp_node_rppmmpStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmmpStage0Factors0_checked, ppmp_node_rppmmpStage0Factors1_checked, ppmp_node_rppmmpStage0Factors2_checked, ppmp_node_rppmmpStage0Factors3_checked, ppmp_node_rppmmpStage0Factors4_checked]

def ppmp_node_rppmmpStage0CutData1 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rppmmpStage0CutBox1 : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (107951) 200000), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (202279) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmmpStage0Cut1_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0CutData1 = some ppmp_node_rppmmpStage0CutBox1 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData2 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rppmmpStage0CutBox2 : Box := [((mkRat (590711) 1000000), (mkRat (447647) 500000)), ((mkRat (107951) 200000), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (25969) 250000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (202279) 500000), (mkRat (613113) 1000000)), ((mkRat (67407) 125000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmmpStage0Cut2_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox1 ppmp_node_rppmmpStage0CutData2 = some ppmp_node_rppmmpStage0CutBox2 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData3 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rppmmpStage0CutBox3 : Box := [((mkRat (590711) 1000000), (mkRat (697991) 1000000)), ((mkRat (71769) 100000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (25969) 250000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (202279) 500000), (mkRat (613113) 1000000)), ((mkRat (18989) 31250), (mkRat (817307) 1000000)), ((mkRat (861179) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmmpStage0Cut3_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox2 ppmp_node_rppmmpStage0CutData3 = some ppmp_node_rppmmpStage0CutBox3 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData4 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rppmmpStage0CutBox4 : Box := [((mkRat (590711) 1000000), (mkRat (697991) 1000000)), ((mkRat (71769) 100000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (6607) 62500), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (434907) 500000)), ((mkRat (859091) 1000000), 1), ((mkRat (202279) 500000), (mkRat (151209) 250000)), ((mkRat (18989) 31250), (mkRat (408623) 500000)), ((mkRat (861179) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmmpStage0Cut4_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox3 ppmp_node_rppmmpStage0CutData4 = some ppmp_node_rppmmpStage0CutBox4 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData5 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rppmmpStage0CutBox5 : Box := [((mkRat (590711) 1000000), (mkRat (697991) 1000000)), ((mkRat (71769) 100000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (6607) 62500), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (320947) 1000000), (mkRat (181221) 250000)), ((mkRat (131519) 1000000), (mkRat (92921) 200000)), ((mkRat (859091) 1000000), 1), ((mkRat (202279) 500000), (mkRat (151209) 250000)), ((mkRat (18989) 31250), (mkRat (408623) 500000)), ((mkRat (861179) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (724319) 1000000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmmpStage0Cut5_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox4 ppmp_node_rppmmpStage0CutData5 = some ppmp_node_rppmmpStage0CutBox5 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData6 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rppmmpStage0CutBox6 : Box := [((mkRat (590711) 1000000), (mkRat (697991) 1000000)), ((mkRat (71769) 100000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (6607) 62500), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (320947) 1000000), (mkRat (181221) 250000)), ((mkRat (131519) 1000000), (mkRat (92921) 200000)), ((mkRat (859091) 1000000), 1), ((mkRat (202279) 500000), (mkRat (151209) 250000)), ((mkRat (18989) 31250), (mkRat (408623) 500000)), ((mkRat (861179) 1000000), 1), ((mkRat (427269) 1000000), (mkRat (724319) 1000000)), ((mkRat (27649) 50000), (mkRat (869297) 1000000))]
theorem ppmp_node_rppmmpStage0Cut6_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox5 ppmp_node_rppmmpStage0CutData6 = some ppmp_node_rppmmpStage0CutBox6 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData7 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rppmmpStage0CutBox7 : Box := [((mkRat (590711) 1000000), (mkRat (697991) 1000000)), ((mkRat (71769) 100000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (6607) 62500), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (170283) 500000), (mkRat (88951) 125000)), ((mkRat (131519) 1000000), (mkRat (80419) 200000)), ((mkRat (859091) 1000000), 1), ((mkRat (202279) 500000), (mkRat (151209) 250000)), ((mkRat (18989) 31250), (mkRat (408623) 500000)), ((mkRat (861179) 1000000), 1), ((mkRat (427269) 1000000), (mkRat (716959) 1000000)), ((mkRat (15863) 25000), (mkRat (869297) 1000000))]
theorem ppmp_node_rppmmpStage0Cut7_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox6 ppmp_node_rppmmpStage0CutData7 = some ppmp_node_rppmmpStage0CutBox7 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData8 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rppmmpStage0CutBox8 : Box := [((mkRat (590711) 1000000), (mkRat (697991) 1000000)), ((mkRat (71769) 100000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (6607) 62500), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (170283) 500000), (mkRat (701297) 1000000)), ((mkRat (131519) 1000000), (mkRat (50133) 125000)), ((mkRat (859091) 1000000), 1), ((mkRat (202279) 500000), (mkRat (151209) 250000)), ((mkRat (18989) 31250), (mkRat (408623) 500000)), ((mkRat (861179) 1000000), 1), ((mkRat (427269) 1000000), (mkRat (689337) 1000000)), ((mkRat (33441) 50000), (mkRat (869297) 1000000))]
theorem ppmp_node_rppmmpStage0Cut8_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox7 ppmp_node_rppmmpStage0CutData8 = some ppmp_node_rppmmpStage0CutBox8 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData9 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rppmmpStage0CutBox9 : Box := [((mkRat (590711) 1000000), (mkRat (697991) 1000000)), ((mkRat (71769) 100000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (901) 4000)), ((mkRat (6607) 62500), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (170283) 500000), (mkRat (701297) 1000000)), ((mkRat (131519) 1000000), (mkRat (50133) 125000)), ((mkRat (859091) 1000000), 1), ((mkRat (88311) 200000), (mkRat (151209) 250000)), ((mkRat (18989) 31250), (mkRat (408623) 500000)), ((mkRat (861179) 1000000), 1), ((mkRat (427269) 1000000), (mkRat (340027) 500000)), ((mkRat (7007) 10000), (mkRat (869297) 1000000))]
theorem ppmp_node_rppmmpStage0Cut9_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox8 ppmp_node_rppmmpStage0CutData9 = some ppmp_node_rppmmpStage0CutBox9 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData10 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rppmmpStage0CutBox10 : Box := [((mkRat (147689) 250000), (mkRat (697991) 1000000)), ((mkRat (71769) 100000), (mkRat (892141) 1000000)), ((mkRat (104243) 1000000), (mkRat (901) 4000)), ((mkRat (133239) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (170283) 500000), (mkRat (701297) 1000000)), ((mkRat (131519) 1000000), (mkRat (372313) 1000000)), ((mkRat (859091) 1000000), 1), ((mkRat (88311) 200000), (mkRat (151209) 250000)), ((mkRat (691689) 1000000), (mkRat (408623) 500000)), ((mkRat (861179) 1000000), 1), ((mkRat (427269) 1000000), (mkRat (340027) 500000)), ((mkRat (7007) 10000), (mkRat (869297) 1000000))]
theorem ppmp_node_rppmmpStage0Cut10_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox9 ppmp_node_rppmmpStage0CutData10 = some ppmp_node_rppmmpStage0CutBox10 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData11 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rppmmpStage0CutBox11 : Box := [((mkRat (147689) 250000), (mkRat (84269) 125000)), ((mkRat (28713) 40000), (mkRat (210891) 250000)), ((mkRat (57093) 500000), (mkRat (901) 4000)), ((mkRat (133239) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (170283) 500000), (mkRat (701297) 1000000)), ((mkRat (131519) 1000000), (mkRat (372313) 1000000)), ((mkRat (859091) 1000000), 1), ((mkRat (88311) 200000), (mkRat (151209) 250000)), ((mkRat (691689) 1000000), (mkRat (408623) 500000)), ((mkRat (438399) 500000), 1), ((mkRat (427269) 1000000), (mkRat (340027) 500000)), ((mkRat (7007) 10000), (mkRat (869297) 1000000))]
theorem ppmp_node_rppmmpStage0Cut11_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox10 ppmp_node_rppmmpStage0CutData11 = some ppmp_node_rppmmpStage0CutBox11 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData12 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rppmmpStage0CutBox12 : Box := [((mkRat (147689) 250000), (mkRat (84269) 125000)), ((mkRat (28713) 40000), (mkRat (210891) 250000)), ((mkRat (57093) 500000), (mkRat (901) 4000)), ((mkRat (139423) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (170283) 500000), (mkRat (701297) 1000000)), ((mkRat (131519) 1000000), (mkRat (372313) 1000000)), ((mkRat (923587) 1000000), 1), ((mkRat (88311) 200000), (mkRat (116197) 200000)), ((mkRat (691689) 1000000), (mkRat (101307) 125000)), ((mkRat (176137) 200000), 1), ((mkRat (427269) 1000000), (mkRat (340027) 500000)), ((mkRat (7007) 10000), (mkRat (869297) 1000000))]
theorem ppmp_node_rppmmpStage0Cut12_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox11 ppmp_node_rppmmpStage0CutData12 = some ppmp_node_rppmmpStage0CutBox12 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData13 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 60).take 5
def ppmp_node_rppmmpStage0CutBox13 : Box := [((mkRat (147689) 250000), (mkRat (84269) 125000)), ((mkRat (28713) 40000), (mkRat (210891) 250000)), ((mkRat (57093) 500000), (mkRat (901) 4000)), ((mkRat (139423) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (211427) 500000), (mkRat (701297) 1000000)), ((mkRat (3579) 25000), (mkRat (372313) 1000000)), ((mkRat (923587) 1000000), 1), ((mkRat (88311) 200000), (mkRat (116197) 200000)), ((mkRat (691689) 1000000), (mkRat (101307) 125000)), ((mkRat (176137) 200000), 1), ((mkRat (250283) 500000), (mkRat (340027) 500000)), ((mkRat (7007) 10000), (mkRat (26919) 31250))]
theorem ppmp_node_rppmmpStage0Cut13_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox12 ppmp_node_rppmmpStage0CutData13 = some ppmp_node_rppmmpStage0CutBox13 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData14 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 65).take 5
def ppmp_node_rppmmpStage0CutBox14 : Box := [((mkRat (147689) 250000), (mkRat (84269) 125000)), ((mkRat (28713) 40000), (mkRat (210891) 250000)), ((mkRat (57093) 500000), (mkRat (901) 4000)), ((mkRat (139423) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (211427) 500000), (mkRat (66223) 100000)), ((mkRat (3579) 25000), (mkRat (340459) 1000000)), ((mkRat (923587) 1000000), 1), ((mkRat (88311) 200000), (mkRat (116197) 200000)), ((mkRat (691689) 1000000), (mkRat (101307) 125000)), ((mkRat (176137) 200000), 1), ((mkRat (250283) 500000), (mkRat (132799) 200000)), ((mkRat (146717) 200000), (mkRat (430033) 500000))]
theorem ppmp_node_rppmmpStage0Cut14_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox13 ppmp_node_rppmmpStage0CutData14 = some ppmp_node_rppmmpStage0CutBox14 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData15 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 70).take 5
def ppmp_node_rppmmpStage0CutBox15 : Box := [((mkRat (119141) 200000), (mkRat (84269) 125000)), ((mkRat (28713) 40000), (mkRat (210891) 250000)), ((mkRat (57093) 500000), (mkRat (194901) 1000000)), ((mkRat (139423) 1000000), (mkRat (217839) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (211427) 500000), (mkRat (66223) 100000)), ((mkRat (3579) 25000), (mkRat (340459) 1000000)), ((mkRat (923587) 1000000), 1), ((mkRat (458137) 1000000), (mkRat (116197) 200000)), ((mkRat (179037) 250000), (mkRat (101307) 125000)), ((mkRat (176137) 200000), 1), ((mkRat (250283) 500000), (mkRat (132799) 200000)), ((mkRat (146717) 200000), (mkRat (430033) 500000))]
theorem ppmp_node_rppmmpStage0Cut15_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox14 ppmp_node_rppmmpStage0CutData15 = some ppmp_node_rppmmpStage0CutBox15 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData16 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 75).take 5
def ppmp_node_rppmmpStage0CutBox16 : Box := [((mkRat (119141) 200000), (mkRat (651361) 1000000)), ((mkRat (736643) 1000000), (mkRat (819463) 1000000)), ((mkRat (61833) 500000), (mkRat (194901) 1000000)), ((mkRat (139423) 1000000), (mkRat (217839) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (211427) 500000), (mkRat (66223) 100000)), ((mkRat (3579) 25000), (mkRat (340459) 1000000)), ((mkRat (923587) 1000000), 1), ((mkRat (458137) 1000000), (mkRat (116197) 200000)), ((mkRat (179037) 250000), (mkRat (101307) 125000)), ((mkRat (11127) 12500), 1), ((mkRat (250283) 500000), (mkRat (132799) 200000)), ((mkRat (146717) 200000), (mkRat (430033) 500000))]
theorem ppmp_node_rppmmpStage0Cut16_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox15 ppmp_node_rppmmpStage0CutData16 = some ppmp_node_rppmmpStage0CutBox16 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData17 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 80).take 5
def ppmp_node_rppmmpStage0CutBox17 : Box := [((mkRat (119141) 200000), (mkRat (651361) 1000000)), ((mkRat (736643) 1000000), (mkRat (819463) 1000000)), ((mkRat (61833) 500000), (mkRat (194901) 1000000)), ((mkRat (16163) 100000), (mkRat (217839) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (211427) 500000), (mkRat (66223) 100000)), ((mkRat (3579) 25000), (mkRat (340459) 1000000)), ((mkRat (475987) 500000), 1), ((mkRat (458137) 1000000), (mkRat (17413) 31250)), ((mkRat (179037) 250000), (mkRat (796641) 1000000)), ((mkRat (460197) 500000), 1), ((mkRat (250283) 500000), (mkRat (132799) 200000)), ((mkRat (146717) 200000), (mkRat (430033) 500000))]
theorem ppmp_node_rppmmpStage0Cut17_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox16 ppmp_node_rppmmpStage0CutData17 = some ppmp_node_rppmmpStage0CutBox17 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData18 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 85).take 5
def ppmp_node_rppmmpStage0CutBox18 : Box := [((mkRat (119141) 200000), (mkRat (651361) 1000000)), ((mkRat (736643) 1000000), (mkRat (819463) 1000000)), ((mkRat (61833) 500000), (mkRat (194901) 1000000)), ((mkRat (16163) 100000), (mkRat (217839) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58969) 125000), (mkRat (66223) 100000)), ((mkRat (23303) 125000), (mkRat (340459) 1000000)), ((mkRat (475987) 500000), 1), ((mkRat (458137) 1000000), (mkRat (17413) 31250)), ((mkRat (179037) 250000), (mkRat (796641) 1000000)), ((mkRat (460197) 500000), 1), ((mkRat (546873) 1000000), (mkRat (132799) 200000)), ((mkRat (386623) 500000), (mkRat (426773) 500000))]
theorem ppmp_node_rppmmpStage0Cut18_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox17 ppmp_node_rppmmpStage0CutData18 = some ppmp_node_rppmmpStage0CutBox18 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData19 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 90).take 5
def ppmp_node_rppmmpStage0CutBox19 : Box := [((mkRat (119141) 200000), (mkRat (651361) 1000000)), ((mkRat (736643) 1000000), (mkRat (819463) 1000000)), ((mkRat (61833) 500000), (mkRat (194901) 1000000)), ((mkRat (16163) 100000), (mkRat (217839) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (121349) 250000), (mkRat (66223) 100000)), ((mkRat (23303) 125000), (mkRat (28993) 100000)), ((mkRat (475987) 500000), 1), ((mkRat (458137) 1000000), (mkRat (17413) 31250)), ((mkRat (179037) 250000), (mkRat (796641) 1000000)), ((mkRat (934059) 1000000), 1), ((mkRat (546873) 1000000), (mkRat (318869) 500000)), ((mkRat (386623) 500000), (mkRat (831967) 1000000))]
theorem ppmp_node_rppmmpStage0Cut19_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox18 ppmp_node_rppmmpStage0CutData19 = some ppmp_node_rppmmpStage0CutBox19 := by
  decide +kernel

def ppmp_node_rppmmpStage0CutData20 : List Cut := (ppmp_node_rppmmpStage0.coordinate.updates.drop 95).take 5
def ppmp_node_rppmmpStage0CutBox20 : Box := [((mkRat (119141) 200000), (mkRat (651361) 1000000)), ((mkRat (736643) 1000000), (mkRat (819463) 1000000)), ((mkRat (61833) 500000), (mkRat (6943) 40000)), ((mkRat (16163) 100000), (mkRat (209377) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (121349) 250000), (mkRat (307153) 500000)), ((mkRat (23303) 125000), (mkRat (28993) 100000)), ((mkRat (475987) 500000), 1), ((mkRat (465387) 1000000), (mkRat (17413) 31250)), ((mkRat (179037) 250000), (mkRat (796641) 1000000)), ((mkRat (934059) 1000000), 1), ((mkRat (546873) 1000000), (mkRat (316323) 500000)), ((mkRat (386623) 500000), (mkRat (831967) 1000000))]
theorem ppmp_node_rppmmpStage0Cut20_checked : fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0CutBox19 ppmp_node_rppmmpStage0CutData20 = some ppmp_node_rppmmpStage0CutBox20 := by
  decide +kernel

theorem ppmp_node_rppmmpStage0Cuts_checked :
    fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0.coordinate.updates = some ppmp_node_rppmmpStage0.coordinate.final := by
  let chunks := ppmp_node_rppmmpStage0CutData1 ++ (ppmp_node_rppmmpStage0CutData2 ++ (ppmp_node_rppmmpStage0CutData3 ++ (ppmp_node_rppmmpStage0CutData4 ++ (ppmp_node_rppmmpStage0CutData5 ++ (ppmp_node_rppmmpStage0CutData6 ++ (ppmp_node_rppmmpStage0CutData7 ++ (ppmp_node_rppmmpStage0CutData8 ++ (ppmp_node_rppmmpStage0CutData9 ++ (ppmp_node_rppmmpStage0CutData10 ++ (ppmp_node_rppmmpStage0CutData11 ++ (ppmp_node_rppmmpStage0CutData12 ++ (ppmp_node_rppmmpStage0CutData13 ++ (ppmp_node_rppmmpStage0CutData14 ++ (ppmp_node_rppmmpStage0CutData15 ++ (ppmp_node_rppmmpStage0CutData16 ++ (ppmp_node_rppmmpStage0CutData17 ++ (ppmp_node_rppmmpStage0CutData18 ++ (ppmp_node_rppmmpStage0CutData19 ++ (ppmp_node_rppmmpStage0CutData20)))))))))))))))))))
  have hUpdates : chunks = ppmp_node_rppmmpStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rppmmpStage0CutBox20 = ppmp_node_rppmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0Input updates = some ppmp_node_rppmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rppmmpStage0Cut1_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut2_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut3_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut4_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut5_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut6_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut7_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut8_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut9_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut10_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut11_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut12_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut13_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut14_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut15_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut16_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut17_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut18_checked (fastRefineBox_compose ppmp_node_rppmmpStage0Cut19_checked (ppmp_node_rppmmpStage0Cut20_checked)))))))))))))))))))))

theorem ppmp_node_rppmmpStage0Coordinate_checked :
    ppmp_node_rppmmpStage0.coordinate.check .ppmp ppmp_node_rppmmpStage0Input ppmp_node_rppmmpStage0Facts4 ppmp_node_rppmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rppmmpStage0Factors_checked ppmp_node_rppmmpStage0Cuts_checked

theorem ppmp_node_rppmmpStage0_checked : ppmp_node_rppmmpStage0.check .ppmp ppmp_node_rppmmpStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rppmmpStage0Signs_checked ppmp_node_rppmmpStage0Area_checked (ppmp_node_rppmmpStage0Records_eq ▸ ppmp_node_rppmmpStage0Coordinate_checked)

def ppmp_node_rppmmpEndInput : Box := [((mkRat (119141) 200000), (mkRat (651361) 1000000)), ((mkRat (736643) 1000000), (mkRat (819463) 1000000)), ((mkRat (61833) 500000), (mkRat (6943) 40000)), ((mkRat (16163) 100000), (mkRat (209377) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (121349) 250000), (mkRat (307153) 500000)), ((mkRat (23303) 125000), (mkRat (28993) 100000)), ((mkRat (475987) 500000), 1), ((mkRat (465387) 1000000), (mkRat (17413) 31250)), ((mkRat (179037) 250000), (mkRat (796641) 1000000)), ((mkRat (934059) 1000000), 1), ((mkRat (546873) 1000000), (mkRat (316323) 500000)), ((mkRat (386623) 500000), (mkRat (831967) 1000000))]

def ppmp_node_rppmmpEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rppmmpEndSignData1 : List SignStep := (ppmp_node_rppmmpEnd.signs.drop 0).take 8
def ppmp_node_rppmmpEndFacts1 : List SFact := ppmp_node_rppmmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmpEndFacts0
theorem ppmp_node_rppmmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rppmmpEndInput ppmp_node_rppmmpEndFacts0 ppmp_node_rppmmpEndSignData1 = some ppmp_node_rppmmpEndFacts1 := by
  decide +kernel

def ppmp_node_rppmmpEndSignData2 : List SignStep := (ppmp_node_rppmmpEnd.signs.drop 8).take 8
def ppmp_node_rppmmpEndFacts2 : List SFact := ppmp_node_rppmmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmpEndFacts1
theorem ppmp_node_rppmmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rppmmpEndInput ppmp_node_rppmmpEndFacts1 ppmp_node_rppmmpEndSignData2 = some ppmp_node_rppmmpEndFacts2 := by
  decide +kernel

def ppmp_node_rppmmpEndSignData3 : List SignStep := (ppmp_node_rppmmpEnd.signs.drop 16).take 8
def ppmp_node_rppmmpEndFacts3 : List SFact := ppmp_node_rppmmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmpEndFacts2
theorem ppmp_node_rppmmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rppmmpEndInput ppmp_node_rppmmpEndFacts2 ppmp_node_rppmmpEndSignData3 = some ppmp_node_rppmmpEndFacts3 := by
  decide +kernel

def ppmp_node_rppmmpEndSignData4 : List SignStep := (ppmp_node_rppmmpEnd.signs.drop 24).take 1
def ppmp_node_rppmmpEndFacts4 : List SFact := ppmp_node_rppmmpEndSignData4.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmpEndFacts3
theorem ppmp_node_rppmmpEndSigns4_checked :
    replaySigns .ppmp ppmp_node_rppmmpEndInput ppmp_node_rppmmpEndFacts3 ppmp_node_rppmmpEndSignData4 = some ppmp_node_rppmmpEndFacts4 := by
  decide +kernel

theorem ppmp_node_rppmmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rppmmpEndInput ppmp_node_rppmmpEndFacts0 ppmp_node_rppmmpEnd.signs = some ppmp_node_rppmmpEndFacts4 := by
  let chunks := ppmp_node_rppmmpEndSignData1 ++ (ppmp_node_rppmmpEndSignData2 ++ (ppmp_node_rppmmpEndSignData3 ++ (ppmp_node_rppmmpEndSignData4)))
  have hSteps : chunks = ppmp_node_rppmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rppmmpEndInput ppmp_node_rppmmpEndFacts0 steps = some ppmp_node_rppmmpEndFacts4)
    hSteps (replaySigns_compose ppmp_node_rppmmpEndSigns1_checked (replaySigns_compose ppmp_node_rppmmpEndSigns2_checked (replaySigns_compose ppmp_node_rppmmpEndSigns3_checked (ppmp_node_rppmmpEndSigns4_checked))))

theorem ppmp_node_rppmmpEndSeeds0_checked :
    (listSlice ppmp_node_rppmmpEnd.area.seeds (0,7)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmpEndInput ppmp_node_rppmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmpEndSeeds_checked : ppmp_node_rppmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmpEndInput ppmp_node_rppmmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmmpEndSeeds0_checked]

def ppmp_node_rppmmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (87764383663) 200000000000))⟩,
    ⟨19, true, ((mkRat (65154996093) 200000000000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨129, true, ((mkRat (27874842263) 62500000000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨18, false, ((mkRat (518900878401) 1000000000000))⟩,
    ⟨128, false, ((mkRat (80586782049) 100000000000))⟩,
    ⟨18, true, ((mkRat (255887) 500000))⟩,
    ⟨19, false, ((mkRat (332901) 1000000))⟩,
    ⟨128, true, ((mkRat (808229) 1000000))⟩]
theorem ppmp_node_rppmmpEndRecords_eq : ppmp_node_rppmmpEndRecords = ppmp_node_rppmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rppmmpEndArea0_checked :
    ppmp_node_rppmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmpEndInput ppmp_node_rppmmpEndFacts4 ppmp_node_rppmmpEndRecords (0,3) = true := by
  decide +kernel

theorem ppmp_node_rppmmpEndArea_checked :
    ppmp_node_rppmmpEnd.area.check .ppmp ppmp_node_rppmmpEndInput ppmp_node_rppmmpEndFacts4 = true := by
  apply AreaStage.check_of_slices ppmp_node_rppmmpEndRecords [(0, 3)] ppmp_node_rppmmpEndRecords_eq (by decide +kernel) ppmp_node_rppmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmmpEndArea0_checked]

theorem ppmp_node_rppmmpEnd_checked : ppmp_node_rppmmpEnd.check .ppmp ppmp_node_rppmmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rppmmpEndSigns_checked ppmp_node_rppmmpEndArea_checked
  rw [← ppmp_node_rppmmpEndRecords_eq]
  decide +kernel

def ppmp_node_rppmmp : Branch :=
  .refine ppmp_node_rppmmpStage0 (.area ppmp_node_rppmmpEnd)

theorem ppmp_node_rppmmp_checked : ppmp_node_rppmmp.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  change ppmp_node_rppmmpStage0.check .ppmp ppmp_node_rppmmpStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) && (ppmp_node_rppmmpEnd.check .ppmp ppmp_node_rppmmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))) = true
  rw [ppmp_node_rppmmpStage0_checked, ppmp_node_rppmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
